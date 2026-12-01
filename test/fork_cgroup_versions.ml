(* Does [Common.ForkGuard] read a memory limit in both cgroup versions, and
 * does the fork-fit test it feeds refuse and allow accordingly?
 *
 * Each case writes a fake file tree into a fresh temporary directory
 * ([proc/self/cgroup], [proc/self/mountinfo], [proc/meminfo] and the cgroup
 * files under [sys/fs/cgroup]) and reads it with
 * [cgroup_headroom_bytes_at ~root], whose every absolute path is prefixed by
 * that directory.  Then [fits ()] is asked with the headroom read from the
 * tree and a fixed 4 GiB heap ([Common.ForkGuard.readings]):
 * - cgroup v1, the shape of a raw-cgroupfs lane ("N:memory:/cap/lane_PID",
 *   a [memory.limit_in_bytes] of 9 GiB under an unlimited parent): headroom
 *   limit less [memory.usage_in_bytes]; a fork that does not fit is refused;
 * - cgroup v1 unlimited (v1's 9223372036854771712, and a parseable limit
 *   above [MemTotal]): no limit, the fork is allowed;
 * - v1: a parent's tighter limit wins; a container mount whose root is a
 *   subtree is stripped from the path; a path outside it reads nothing;
 *   the memory controller co-mounted with another ("memory,cpu");
 * - cgroup v2 ("0::PATH", [memory.max] / [memory.current]): unchanged
 *   readings, "max" no limit, the least over the ancestors;
 * - both versions on one system: the least of the two;
 * - nothing readable (empty tree; a v1 line with no memory mount): [None],
 *   and the fork is allowed.
 * And the run's processor time [cgroup_cpu_s_at ~root]: a v2 cgroup's
 * [usage_usec], refused at the hierarchy's root (no [cgroup.type]) and read
 * at a namespace's root (which has one); v1's [cpuacct.usage], refused at "/";
 * [None] on an empty tree; never a systemd slice (a path ending in ".slice",
 * a trailing "/" ignored) in either version, a v2 slice falling through to a
 * v1 run cgroup on a hybrid system, a scope below a slice read.  And the
 * decision of [run_cpu_used_s] ([run_cpu_used_with]): the cgroup's count is
 * taken, as the larger of it and the process's own, only when its reading at
 * the program's start was at most [cgroup_start_max_s] (30 s, the boundary
 * included) and below the limit; the reading now is not even asked otherwise.
 * On the real system the shape (limit or none) of the reading without a
 * root is printed.
 *
 *   dune build test/fork_cgroup_versions.exe && ./_build/default/test/fork_cgroup_versions.exe *)

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)

let gib = 1024 * 1024 * 1024

let rec mkdir_p d =
  if not (Sys.file_exists d) then (
    mkdir_p (Filename.dirname d);
    Sys.mkdir d 0o755)

let write root rel contents =
  let p = root ^ rel in
  mkdir_p (Filename.dirname p);
  let oc = open_out p in
  output_string oc contents;
  close_out oc

let counter = ref 0

let fresh_root () =
  incr counter;
  let d =
    Filename.concat (Filename.get_temp_dir_name ())
      (Printf.sprintf "fork_cgroup_versions_%d_%d" (Unix.getpid ()) !counter)
  in
  mkdir_p d;
  d

let rec rm_rf p =
  if Sys.is_directory p then (
    Array.iter (fun f -> rm_rf (Filename.concat p f)) (Sys.readdir p);
    Sys.rmdir p)
  else Sys.remove p

let meminfo root = write root "/proc/meminfo" "MemTotal:       16000000 kB\nMemFree:        8000000 kB\n"

let v1_mount ?(mroot = "/") ?(sopts = "rw,memory") root =
  write root "/proc/self/mountinfo"
    (String.concat "\n"
       [
         "22 1 259:1 / / rw,relatime shared:1 - xfs /dev/nvme0n1p1 rw";
         "25 22 0:23 / /sys/fs/cgroup ro,nosuid shared:6 - tmpfs tmpfs ro,mode=755";
         "30 25 0:27 / /sys/fs/cgroup/cpu,cpuacct rw,nosuid shared:11 - cgroup cgroup rw,cpu,cpuacct";
         Printf.sprintf
           "35 25 0:31 %s /sys/fs/cgroup/memory rw,nosuid,nodev,noexec,relatime shared:16 - cgroup cgroup %s"
           mroot sopts;
       ]
    ^ "\n")

let v1_group root dir ~limit ~usage =
  write root ("/sys/fs/cgroup/memory" ^ dir ^ "/memory.limit_in_bytes") (limit ^ "\n");
  write root ("/sys/fs/cgroup/memory" ^ dir ^ "/memory.usage_in_bytes") (usage ^ "\n")

let v2_group root dir ~max ~current =
  write root ("/sys/fs/cgroup" ^ dir ^ "/memory.max") (max ^ "\n");
  write root ("/sys/fs/cgroup" ^ dir ^ "/memory.current") (current ^ "\n")

let v1_unlimited = "9223372036854771712"

(* the fit test as a fork asks it, with the headroom read from [root] and a
   heap of [heap] bytes *)
let fits_at root ~heap =
  let open Common.ForkGuard in
  let saved = !readings in
  readings :=
    {
      saved with
      headroom = (fun () -> cgroup_headroom_bytes_at ~root ());
      heap = (fun () -> heap);
      alive = (fun _ -> false);
    };
  let r = fits () in
  readings := saved;
  r

let case name setup ~expect ~heap ~fits =
  let root = fresh_root () in
  setup root;
  let got = Common.ForkGuard.cgroup_headroom_bytes_at ~root () in
  let show = function None -> "none" | Some h -> string_of_int h in
  check
    (Printf.sprintf "%s: headroom %s, expected %s" name (show got) (show expect))
    (got = expect);
  let f = fits_at root ~heap in
  check (Printf.sprintf "%s: fits %b, expected %b" name f fits) (f = fits);
  rm_rf root

let () =
  let lane_cgroup root =
    write root "/proc/self/cgroup"
      "11:memory:/coar_cap/b7_4242\n4:cpu,cpuacct:/\n1:name=systemd:/user.slice/user-1000.slice/session-3.scope\n"
  in
  (* v1: a lane capped at 9 GiB, 6 GiB used: 3 GiB headroom refuses a 4 GiB
     heap's copy *)
  case "v1 lane limit refuses"
    (fun root ->
      meminfo root;
      v1_mount root;
      lane_cgroup root;
      v1_group root "/coar_cap" ~limit:v1_unlimited ~usage:(string_of_int (7 * gib));
      v1_group root "/coar_cap/b7_4242" ~limit:(string_of_int (9 * gib))
        ~usage:(string_of_int (6 * gib)))
    ~expect:(Some (3 * gib)) ~heap:(4 * gib) ~fits:false;
  (* the same lane with 2 GiB used: 7 GiB headroom allows it *)
  case "v1 lane limit allows"
    (fun root ->
      meminfo root;
      v1_mount root;
      lane_cgroup root;
      v1_group root "/coar_cap" ~limit:v1_unlimited ~usage:(string_of_int (7 * gib));
      v1_group root "/coar_cap/b7_4242" ~limit:(string_of_int (9 * gib))
        ~usage:(string_of_int (2 * gib)))
    ~expect:(Some (7 * gib)) ~heap:(4 * gib) ~fits:true;
  (* v1 unlimited everywhere: no limit, the fork is allowed whatever the heap *)
  case "v1 unlimited allows"
    (fun root ->
      meminfo root;
      v1_mount root;
      lane_cgroup root;
      v1_group root "/coar_cap" ~limit:v1_unlimited ~usage:(string_of_int (7 * gib));
      v1_group root "/coar_cap/b7_4242" ~limit:v1_unlimited
        ~usage:(string_of_int (6 * gib)))
    ~expect:None ~heap:(100 * gib) ~fits:true;
  (* a parseable limit above physical memory (16 GB) is no limit *)
  case "v1 limit above MemTotal is none"
    (fun root ->
      meminfo root;
      v1_mount root;
      lane_cgroup root;
      v1_group root "/coar_cap/b7_4242" ~limit:(string_of_int (1 lsl 50))
        ~usage:(string_of_int gib))
    ~expect:None ~heap:(100 * gib) ~fits:true;
  (* without /proc/meminfo every parseable limit counts *)
  case "v1 limit without meminfo"
    (fun root ->
      v1_mount root;
      lane_cgroup root;
      v1_group root "/coar_cap/b7_4242" ~limit:(string_of_int (1 lsl 50))
        ~usage:"0")
    ~expect:(Some (1 lsl 50)) ~heap:gib ~fits:true;
  (* a parent's tighter limit wins *)
  case "v1 parent tighter"
    (fun root ->
      meminfo root;
      v1_mount root;
      lane_cgroup root;
      v1_group root "/coar_cap" ~limit:(string_of_int (5 * gib))
        ~usage:(string_of_int (4 * gib));
      v1_group root "/coar_cap/b7_4242" ~limit:(string_of_int (9 * gib))
        ~usage:(string_of_int (2 * gib)))
    ~expect:(Some gib) ~heap:(2 * gib) ~fits:false;
  (* usage above limit: headroom 0, never negative *)
  case "v1 over limit"
    (fun root ->
      meminfo root;
      v1_mount root;
      lane_cgroup root;
      v1_group root "/coar_cap/b7_4242" ~limit:(string_of_int gib)
        ~usage:(string_of_int (2 * gib)))
    ~expect:(Some 0) ~heap:1 ~fits:false;
  (* memory co-mounted with cpu: the controllers field lists both *)
  case "v1 co-mounted controllers"
    (fun root ->
      meminfo root;
      v1_mount ~sopts:"rw,cpu,memory" root;
      write root "/proc/self/cgroup" "3:cpu,memory:/lane\n";
      v1_group root "/lane" ~limit:(string_of_int (2 * gib)) ~usage:"0")
    ~expect:(Some (2 * gib)) ~heap:(3 * gib) ~fits:false;
  (* a container sees the hierarchy from /docker/abc: that root is stripped *)
  case "v1 container mount root"
    (fun root ->
      meminfo root;
      v1_mount ~mroot:"/docker/abc" root;
      write root "/proc/self/cgroup" "9:memory:/docker/abc/lane\n";
      v1_group root "/lane" ~limit:(string_of_int (2 * gib)) ~usage:"0")
    ~expect:(Some (2 * gib)) ~heap:(3 * gib) ~fits:false;
  (* a path outside the mounted subtree reads nothing (/docker/abcd is not
     below /docker/abc) *)
  case "v1 path outside mount root"
    (fun root ->
      meminfo root;
      v1_mount ~mroot:"/docker/abc" root;
      write root "/proc/self/cgroup" "9:memory:/docker/abcd/lane\n";
      v1_group root "d/lane" ~limit:(string_of_int (2 * gib)) ~usage:"0")
    ~expect:None ~heap:(3 * gib) ~fits:true;
  (* a v1 memory line but no memory mount: nothing to read *)
  case "v1 no memory mount"
    (fun root ->
      meminfo root;
      write root "/proc/self/mountinfo"
        "30 25 0:27 / /sys/fs/cgroup/cpu rw - cgroup cgroup rw,cpu\n";
      lane_cgroup root;
      v1_group root "/coar_cap/b7_4242" ~limit:(string_of_int gib) ~usage:"0")
    ~expect:None ~heap:(3 * gib) ~fits:true;
  (* v2: unchanged -- "max" is no limit, the least over the path *)
  case "v2 limit refuses"
    (fun root ->
      meminfo root;
      write root "/proc/self/cgroup" "0::/a/b\n";
      v2_group root "/a" ~max:"max" ~current:(string_of_int (3 * gib));
      v2_group root "/a/b" ~max:(string_of_int (2 * gib))
        ~current:(string_of_int (gib / 2)))
    ~expect:(Some (3 * gib / 2)) ~heap:(2 * gib) ~fits:false;
  case "v2 max allows"
    (fun root ->
      write root "/proc/self/cgroup" "0::/a/b\n";
      v2_group root "/a" ~max:"max" ~current:"0";
      v2_group root "/a/b" ~max:"max" ~current:"0")
    ~expect:None ~heap:(100 * gib) ~fits:true;
  (* v2's reading takes any numeric limit, even above physical memory, as
     before *)
  case "v2 huge numeric limit kept"
    (fun root ->
      meminfo root;
      write root "/proc/self/cgroup" "0::/a\n";
      v2_group root "/a" ~max:(string_of_int (1 lsl 50)) ~current:"0")
    ~expect:(Some (1 lsl 50)) ~heap:gib ~fits:true;
  (* hybrid: the v1 memory limit is the tighter one *)
  case "hybrid least of both"
    (fun root ->
      meminfo root;
      v1_mount root;
      write root "/proc/self/cgroup" "11:memory:/lane\n0::/u\n";
      v1_group root "/lane" ~limit:(string_of_int (2 * gib)) ~usage:"0";
      v2_group root "/u" ~max:(string_of_int (5 * gib)) ~current:"0")
    ~expect:(Some (2 * gib)) ~heap:(3 * gib) ~fits:false;
  (* nothing readable: no limit, the fork is allowed *)
  case "empty tree" (fun _ -> ()) ~expect:None ~heap:(100 * gib) ~fits:true;
  (* the run's processor time ([cgroup_cpu_s_at]) *)
  let cpu_case name setup ~expect =
    let root = fresh_root () in
    setup root;
    let got = Common.ForkGuard.cgroup_cpu_s_at ~root () in
    let show = function None -> "none" | Some s -> Printf.sprintf "%.3f" s in
    check
      (Printf.sprintf "cpu %s: %s, expected %s" name (show got) (show expect))
      (got = expect);
    rm_rf root
  in
  let v2_cpu root dir ~usec ~typed =
    write root ("/sys/fs/cgroup" ^ dir ^ "/cpu.stat")
      (Printf.sprintf "usage_usec %d\nuser_usec 1\nsystem_usec 2\n" usec);
    if typed then write root ("/sys/fs/cgroup" ^ dir ^ "/cgroup.type") "domain\n"
  in
  cpu_case "v2 run cgroup"
    (fun root ->
      write root "/proc/self/cgroup" "0::/bench/run_1\n";
      v2_cpu root "/bench/run_1" ~usec:12_500_000 ~typed:true)
    ~expect:(Some 12.5);
  (* the hierarchy's root has no cgroup.type: its count is the machine's *)
  cpu_case "v2 root refused"
    (fun root ->
      write root "/proc/self/cgroup" "0::/\n";
      v2_cpu root "" ~usec:99_000_000_000 ~typed:false)
    ~expect:None;
  (* inside a cgroup namespace the path is "/" and the mount is the run's *)
  cpu_case "v2 namespace root"
    (fun root ->
      write root "/proc/self/cgroup" "0::/\n";
      v2_cpu root "" ~usec:3_000_000 ~typed:true)
    ~expect:(Some 3.);
  cpu_case "v1 cpuacct"
    (fun root ->
      v1_mount root;
      write root "/proc/self/cgroup" "4:cpu,cpuacct:/lane\n11:memory:/lane\n";
      write root "/sys/fs/cgroup/cpu,cpuacct/lane/cpuacct.usage" "2500000000\n")
    ~expect:(Some 2.5);
  cpu_case "v1 root refused"
    (fun root ->
      v1_mount root;
      write root "/proc/self/cgroup" "4:cpu,cpuacct:/\n";
      write root "/sys/fs/cgroup/cpu,cpuacct/cpuacct.usage" "9000000000000\n")
    ~expect:None;
  cpu_case "empty tree" (fun _ -> ()) ~expect:None;
  (* a systemd slice is never read: it groups many runs *)
  cpu_case "v1 user.slice refused"
    (fun root ->
      v1_mount root;
      write root "/proc/self/cgroup" "4:cpu,cpuacct:/user.slice\n";
      write root "/sys/fs/cgroup/cpu,cpuacct/user.slice/cpuacct.usage"
        "34672000000000\n")
    ~expect:None;
  cpu_case "v1 nested slice with trailing slash refused"
    (fun root ->
      v1_mount root;
      write root "/proc/self/cgroup"
        "4:cpu,cpuacct:/user.slice/user-1000.slice/\n";
      write root
        "/sys/fs/cgroup/cpu,cpuacct/user.slice/user-1000.slice/cpuacct.usage"
        "5000000000\n")
    ~expect:None;
  cpu_case "v2 slice refused"
    (fun root ->
      write root "/proc/self/cgroup" "0::/user.slice/user-1000.slice\n";
      v2_cpu root "/user.slice/user-1000.slice" ~usec:5_000_000 ~typed:true)
    ~expect:None;
  cpu_case "v2 scope below a slice read"
    (fun root ->
      write root "/proc/self/cgroup" "0::/system.slice/run-r1.scope\n";
      v2_cpu root "/system.slice/run-r1.scope" ~usec:1_500_000 ~typed:true)
    ~expect:(Some 1.5);
  cpu_case "hybrid v2 slice falls to v1 run cgroup"
    (fun root ->
      v1_mount root;
      write root "/proc/self/cgroup" "4:cpu,cpuacct:/bench/run_2\n0::/user.slice\n";
      v2_cpu root "/user.slice" ~usec:99_000_000 ~typed:true;
      write root "/sys/fs/cgroup/cpu,cpuacct/bench/run_2/cpuacct.usage"
        "4000000000\n")
    ~expect:(Some 4.);
  (* the decision of [run_cpu_used_s] *)
  let used_case name ~own ~at_start ~now ~limit_s ~expect ~asked =
    let was_asked = ref false in
    let got =
      Common.ForkGuard.run_cpu_used_with ~own ~at_start
        ~now:(fun () -> was_asked := true; now)
        ~limit_s
    in
    check
      (Printf.sprintf "used %s: %.1f (asked %b), expected %.1f (asked %b)" name
         got !was_asked expect asked)
      (got = expect && !was_asked = asked)
  in
  check "start bound is 30 s" (Common.ForkGuard.cgroup_start_max_s = 30.);
  used_case "no cgroup" ~own:10. ~at_start:None ~now:(Some 500.)
    ~limit_s:780. ~expect:10. ~asked:false;
  used_case "fresh cgroup believed" ~own:10. ~at_start:(Some 0.2)
    ~now:(Some 100.) ~limit_s:780. ~expect:100. ~asked:true;
  used_case "boundary 30 s believed" ~own:10. ~at_start:(Some 30.)
    ~now:(Some 100.) ~limit_s:780. ~expect:100. ~asked:true;
  used_case "used cgroup below the limit refused" ~own:10.
    ~at_start:(Some 30.5) ~now:(Some 100.) ~limit_s:780. ~expect:10.
    ~asked:false;
  used_case "start above a small limit refused" ~own:1. ~at_start:(Some 20.)
    ~now:(Some 50.) ~limit_s:10. ~expect:1. ~asked:false;
  used_case "unreadable now" ~own:10. ~at_start:(Some 0.) ~now:None
    ~limit_s:780. ~expect:10. ~asked:true;
  used_case "never below own" ~own:10. ~at_start:(Some 0.) ~now:(Some 3.)
    ~limit_s:780. ~expect:10. ~asked:true;
  (* this machine, for the record *)
  (match Common.ForkGuard.cgroup_cpu_s_at ~root:"" () with
  | None -> print_endline "this system: no readable run cgroup time"
  | Some s -> Printf.printf "this system: cgroup time %.1f s\n" s);
  (match Common.ForkGuard.cgroup_headroom_bytes () with
  | None -> print_endline "this system: no readable memory limit"
  | Some h -> Printf.printf "this system: headroom %d MB\n" (h / 1_000_000));
  Printf.printf "%d checks, %d failures\n" !checks !failures;
  exit (if !failures = 0 then 0 else 1)
