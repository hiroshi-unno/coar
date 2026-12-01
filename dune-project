(lang dune 3.10)
(name CoAR)
(version 4.2.1)
(using menhir 2.1)

; CoAR.opam is generated from the package stanza below (and CoAR.opam.template, which holds
; what dune cannot express: the pinned libsvm fork, the optional dependencies with their
; reason, and the plain build command); edit these, never CoAR.opam.
(generate_opam_files true)

(maintainers "Hiroshi Unno <hiroshi.unno@acm.org>")
(authors "Hiroshi Unno <hiroshi.unno@acm.org>")
(homepage "https://github.com/hiroshi-unno/coar")
(bug_reports "https://github.com/hiroshi-unno/coar/issues")
(license Apache-2.0)

(package
 (name CoAR)
 (synopsis "Collection of Automated Reasoners")
 (description "")
 (depends
  (ocaml (>= 5.4.0))
  (dune (>= 3.10))
  core
  core_unix
  domainslib
  menhir
  ppx_deriving_yojson
  (ppxlib :build)
  ocaml-compiler-libs
  ocamlgraph
  zarith
  (z3 (>= 5.1.0))
  minisat
  (libsvm (= 0.10.0~modified))
  camlzip
  apronext))
