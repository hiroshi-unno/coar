#!/usr/bin/perl
# Make the Compass ("hola") conventions of a LinearArbitrary-SeaHorn play/neha-examples program explicit for SeaHorn.
#   perl script/fetch/linarb-regen-compass.pl < prog.c > prog_for_seahorn.c
# Used by script/gen_linear_arbitrary_chc.sh on the programs its COMPASS table names; dies (status 2) on any
# shape it does not know, so an input it cannot translate exactly is never fed to SeaHorn half-translated.
#
# THE PROGRAMS.  play/neha-examples/ came with SeaHorn's first public commit (2015) in the form of the benchmark
# suite of Dillig, Dillig, Li and McMillan's abduction-based invariant generator (OOPSLA 2013): the property is a
# one-argument static_assert(e) checked at run time, assume(e) restricts the inputs, main's parameters and every
# uninitialised local are unknown inputs, and eight programs (03.c-10.c) carry the older UFO form of the property,
#   if (!(P)) return 42;  UFO: goto UFO;
# Clang reads none of this the suite's way: <assert.h> makes static_assert C11's compile-time check, a second int
# parameter of main is an error, an uninitialised read is undefined, and SeaHorn finds no property in the UFO form.
#
# THE READINGS, each the one the program's own maintainers wrote down:
#   static_assert(e)  ->  ((e) ? (void)0 : __VERIFIER_error())   -- SeaHorn's sassert(e) as an expression (no
#                         dangling else); upstream's own rewrite of 13.c and 17.c replaced static_assert by sassert
#   assume            ->  __VERIFIER_assume, the definition in the repository's include/seahorn/seahorn.h
#   main(int a, ...)  ->  main(void) with int a = __VERIFIER_nondet_int(); first: upstream's rewrite of 17.c turned
#                         void main(int n) into int main(void) { ... int n = nd(); ... }, and of 13.c dropped the
#                         parameter for nd() calls; a char *argv[] parameter is dropped and must be unused
#   int x;  (a local) ->  int x = __VERIFIER_nondet_int();  an uninitialised local is an unknown value in the suite,
#                         which is what the test/c/pie/hola/ copies of the same programs write (int m = unknown1();).
#                         Globals are left alone: C zero-initialises them.
#   return; in int main  allowed (the pragma below): its value is never read by the property
#   the UFO form      ->  __VERIFIER_error() at every return location of main: each "return E;" in main becomes
#                         "{ __VERIFIER_error(); return E; }" and the call is also placed before main's closing brace
#                         (falling off the end).  The error is that main reaches its return location, which is
#                         SeaHorn's own statement of the UFO convention ("query is whether main gets to its return
#                         location (same as UFO)", lib/seahorn/HornifyModule.cc of the pinned LinearArbitrary-SeaHorn),
#                         and "UFO: goto UFO" is the loop that keeps the safe paths from doing so.  Upstream's rewrite of
#                         01.c, whose UFO form ended main, wrote sassert(P) for it, which is the same property there.
#                         Not a wrapper (main renamed and called from a new main, then the error): SeaHorn's front end
#                         turns a callee none of whose paths returns into a bare declaration, whose call then returns
#                         an arbitrary value, so the error after it became reachable in a program where main never
#                         returns.  Main must be the file's last definition, and no brace may sit in a comment, so that
#                         its body is found by matching braces; otherwise the script refuses.
# Nothing else in the text changes.
use strict;
use warnings;

local $/;
my $s = <STDIN>;
# the upstream files have CRLF line ends: read as LF, written back as they came
my $crlf = ($s =~ /\r\n/) ? 1 : 0;
$s =~ s/\r\n/\n/g;
my $ufo = ($s =~ /^\s*UFO\s*:\s*goto\s+UFO\s*;/m) ? 1 : 0;

sub fail { print STDERR "linarb-regen-compass: $_[0]\n"; exit 2; }

$s =~ /\bstatic_assert\b|\bUFO\b/ or fail "neither static_assert nor the UFO form: not a Compass-form program";
$s =~ /__VERIFIER_|\bsassert\b|#\s*include\s*"seahorn/ and fail "already uses SeaHorn's names";
$s =~ s{^[ \t]*#[ \t]*include[ \t]*<assert\.h>[ \t]*\n}{}mg;
$s =~ /^[ \t]*#[ \t]*include/m and fail "an #include other than <assert.h>";

# main's parameters
my @mains = ($s =~ /\b(?:int|void)\s+main\s*\(/g);
@mains == 1 or fail "expected one definition of main, found " . scalar(@mains);
$s =~ /\b(int|void)(\s+)main\s*\(([^)]*)\)(\s*)\{/ or fail "cannot read main's header";
my ($ty, $sp, $params, $ws) = ($1, $2, $3, $4);
my @decls;
(my $p = $params) =~ s/^\s+|\s+$//g;
unless ($p eq '' || $p eq 'void') {
  for my $q (split /,/, $p) {
    $q =~ s/^\s+|\s+$//g;
    if ($q =~ /^int\s+([A-Za-z_]\w*)$/) {
      push @decls, "int $1 = __VERIFIER_nondet_int();";
    } elsif ($q =~ /^char\s*\*\s*([A-Za-z_]\w*)\s*\[\s*\]$/ || $q =~ /^char\s*\*\s*\*\s*([A-Za-z_]\w*)$/) {
      my $n = $1;
      my $uses = () = $s =~ /\b\Q$n\E\b/g;
      $uses == 1 or fail "parameter $n of main is used";
    } else {
      fail "parameter '$q' of main is neither int nor an unused char *argv[]";
    }
  }
}
my $head = "$ty${sp}main(void)$ws\{" . (@decls ? ' ' . join(' ', @decls) : '');
$s =~ s/\b(int|void)\s+main\s*\(([^)]*)\)\s*\{/$head/;

# uninitialised locals: a declaration statement on a line of its own, indented (so inside a function body)
my $fixed = 0;
my @out;
for my $line (split /\n/, $s, -1) {
  if ($line =~ /^(\s+)int\s+([^;]*);(\s*(?:\/\/.*)?)$/) {
    my ($ind, $body, $tail) = ($1, $2, $3);
    my @d; my $cur = ''; my $depth = 0;
    for my $c (split //, $body) {
      if ($c eq ',' && $depth == 0) { push @d, $cur; $cur = ''; next; }
      $depth++ if $c eq '(';
      $depth-- if $c eq ')';
      $cur .= $c;
    }
    push @d, $cur;
    my $changed = 0;
    for (@d) {
      if (/^\s*([A-Za-z_]\w*)\s*$/) { $_ = " $1 = __VERIFIER_nondet_int()"; $changed = 1; }
      elsif (!/=/) { fail "cannot read the declarator '$_'"; }
    }
    if ($changed) {
      (my $j = join(',', @d)) =~ s/^\s+//;
      $line = "${ind}int $j;$tail";
      $fixed++;
    }
  }
  push @out, $line;
}
$s = join("\n", @out);
# a declaration this did not see would still be uninitialised
for my $line (split /\n/, $s) {
  next if $line =~ /^\S/;            # globals and prototypes
  next if $line =~ /^\s*(\/\/|\/?\*)/;
  if ($line =~ /^\s*(?:int|unsigned|long|short|char|_Bool)\b[^(]*;/ && $line !~ /=/) {
    fail "a local declaration not translated: $line";
  }
}

my $prelude = join("\n",
  "/* The Compass conventions made explicit for SeaHorn by script/fetch/linarb-regen-compass.pl */",
  "extern void __VERIFIER_error(void);",
  "extern void __VERIFIER_assume(int);",
  "extern int __VERIFIER_nondet_int(void);",
  "#define assume __VERIFIER_assume",
  "#define static_assert(X) ((X) ? (void)0 : __VERIFIER_error())",
  "#pragma clang diagnostic ignored \"-Wreturn-type\"",
  "");
$s = $prelude . $s;
if ($ufo) {
  $s =~ m{//[^\n]*[{}]|/\*(?:(?!\*/).)*[{}]}s and fail "a brace inside a comment";
  $s =~ /\bmain\(void\)\s*\{/g or fail "cannot find main's body";
  my $open = pos($s) - 1;
  my ($depth, $close) = (0, -1);
  for (my $k = $open; $k < length($s); $k++) {
    my $c = substr($s, $k, 1);
    $depth++ if $c eq '{';
    if ($c eq '}') { $depth--; if ($depth == 0) { $close = $k; last; } }
  }
  $close >= 0 or fail "main's body is not closed";
  substr($s, $close + 1) =~ /^\s*$/ or fail "something follows main: main must be the last definition";
  my $body = substr($s, $open + 1, $close - $open - 1);
  $body =~ s/\breturn\b([^;]*);/{ __VERIFIER_error(); return$1; }/g;
  $s = substr($s, 0, $open + 1) . $body . "  __VERIFIER_error();\n" . substr($s, $close);
}
$s =~ s/\n/\r\n/g if $crlf;
print $s;
