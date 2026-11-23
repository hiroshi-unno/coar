/* The phase account's watcher for SIGTERM and SIGINT as a plain C thread,
   registered with the OCaml runtime only once a signal has arrived.

   Why not an OCaml thread: as soon as a process has a second OCaml system
   thread, the runtime's tick thread interrupts the main thread every 50 ms,
   and an interrupt can move a garbage collection, and with it the moment a
   finalised Z3 object is freed.  Z3's answers (which of several valid models
   it returns) depend on that history, so a watcher thread that only sleeps
   made two runs of the same input take different searches.  This thread
   blocks in [read] on a pipe and does nothing the runtime can see until a
   signal arrives.

   [coar_phase_watch_start ()]: once per process, installs a C handler for
   SIGTERM and SIGINT over the OCaml one and starts the thread; returns false
   when it cannot (the caller then keeps an OCaml watcher).  In the process
   that started it, the handler records the signal and writes one byte to
   the pipe; in a process forked from it (where the thread does not exist)
   it does what OCaml's own handler does ([caml_record_signal]), so the
   OCaml handler installed before keeps working there.  On the byte the
   thread starts a helper that requests the main thread to yield every
   10 ms (as the tick thread does), registers itself with the runtime, and
   calls the OCaml function registered as "coar_phase_time_on_signal" with
   the OCaml number of the signal; that function reports and ends the
   process.  A main thread inside a long C call (a Z3 check) has released the
   runtime, so the report does not wait for the call.  Started only when the
   OCaml side asks for it (COAR_PHASE_WATCH_C, an option off by default). */
#define CAML_INTERNALS
#include <caml/mlvalues.h>
#include <caml/callback.h>
#include <caml/signals.h>
#include <caml/threads.h>
#include <caml/domain.h>
#include <caml/domain_state.h>
#include <pthread.h>
#include <signal.h>
#include <unistd.h>
#include <errno.h>
#include <fcntl.h>
#include <stdatomic.h>

static int watch_pipe[2] = { -1, -1 };
static pid_t watch_owner = 0;
static volatile sig_atomic_t watch_caught = 0;

static void watch_on_signal(int sig)
{
  int saved = errno;
  if (getpid() == watch_owner) {
    char b = 1;
    if (watch_caught == 0) watch_caught = sig;
    if (write(watch_pipe[1], &b, 1) < 0) { /* nothing to do in a handler */ }
  } else {
    caml_record_signal(sig);
  }
  errno = saved;
}

static void *watch_nudge(void *arg)
{
  (void)arg;
  caml_init_domain_self(0);
  caml_domain_state *d = Caml_state;
  for (;;) {
    atomic_store_explicit(&d->requested_external_interrupt, 1,
                          memory_order_release);
    caml_interrupt_self();
    usleep(10000);
  }
  return NULL;
}

static void *watch_main(void *arg)
{
  (void)arg;
  sigset_t all;
  sigfillset(&all);
  pthread_sigmask(SIG_BLOCK, &all, NULL);
  for (;;) {
    char b;
    ssize_t r = read(watch_pipe[0], &b, 1);
    if (r == 1) break;
    if (r < 0 && errno == EINTR) continue;
    return NULL;
  }
  pthread_t n;
  pthread_attr_t at;
  pthread_attr_init(&at);
  pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
  pthread_create(&n, &at, watch_nudge, NULL);
  if (!caml_c_thread_register()) return NULL;
  caml_acquire_runtime_system();
  const value *f = caml_named_value("coar_phase_time_on_signal");
  if (f != NULL)
    caml_callback_exn(*f, Val_int(caml_rev_convert_signal_number(watch_caught)));
  caml_release_runtime_system();
  caml_c_thread_unregister();
  return NULL;
}

value coar_phase_watch_start(value unit)
{
  (void)unit;
  if (watch_owner != 0) return Val_true;
  if (pipe(watch_pipe) != 0) return Val_false;
  fcntl(watch_pipe[0], F_SETFD, FD_CLOEXEC);
  fcntl(watch_pipe[1], F_SETFD, FD_CLOEXEC);
  watch_owner = getpid();
  pthread_t t;
  pthread_attr_t at;
  pthread_attr_init(&at);
  pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
  if (pthread_create(&t, &at, watch_main, NULL) != 0) {
    watch_owner = 0;
    return Val_false;
  }
  struct sigaction sa;
  sa.sa_handler = watch_on_signal;
  sigemptyset(&sa.sa_mask);
  sa.sa_flags = SA_RESTART;
  sigaction(SIGTERM, &sa, NULL);
  sigaction(SIGINT, &sa, NULL);
  return Val_true;
}

