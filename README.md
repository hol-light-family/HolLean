# HOL-Lean (a port of HOL Light to Lean 4) v 0.02 #

HOL Light can be found here: https://hol-light.github.io/

This directory contains a port of the HOL Light theorem prover to Lean 4.  It translates everything HOL Light's `hol.ml` loads: the kernel, the core proof infrastructure, the mathematical theories, and the online help.  It also translates HOL Light's `Library/` (every file except `tactician_light.ml`) all of `EC/`, `Divstep/`, `Rqe/`, `ANT/`, `Probability/` and `Complex/`, 66 of the 68 files of `100/`, and the files of `Tutorial/`, `Examples/`, `Logic/` and `Arithmetic/` whose dependencies are translated.  From `Multivariate/` it translates `misc.ml`, `vectors.ml`, `msum.ml`, `determinants.ml`, `clifford.ml`, `metric.ml`, `topology.ml`, `homology.ml`, `specialtopologies.ml`, `convex.ml`, `complexes.ml`, `cross.ml`, `tarski.ml`, `wlog.ml`, `wlog_examples.ml`, `cvectors.ml`, `paths.ml`, `paracompact.ml`, `polytope.ml`, `degree.ml`, `derivatives.ml`, `integration.ml`, `measure.ml`, `canal.ml`, `transcendentals.ml`, `realanalysis.ml`, `geom.ml`, `lpspaces.ml`, `moretop.ml`, `cauchy.ml`, `gamma.ml`, `flyspeck.ml`, `profinite_groups.ml`, `infinite_galois.ml`, `family_sums.ml`, `zeta.ml`, `periodic_holomorphic.ml`, `qseries.ml`, `mellin.ml`, `poisson_summation.ml` and `zeta_functional_equation.ml`: every Multivariate file except the load scripts (`make.ml`, `make_complex.ml`).  The focus is on accuracy of the translation from OCaml; the later speed work keeps every result the same as before.

HOL Light is written in Objective Caml (OCaml), which is a dialect of the ML language known for high-performance.  The purpose of this port is to leverage the Lean 4 language, which is a strict pure functional language that can be viewed as a spiritual successor to ML.  Note that this port uses Lean 4 only as the meta-language for the HOL Lean prover – it does not use dependent types or the theorem proving capabilities of Lean.

The reason for this port is that there are distinct advantages of LCF-style theorem provers over dependent types.  This port blends the best of both worlds, i.e. theorem proving is done using the simple but powerful HOL Light core, while the meta-language for proofs and tactics can use the full features of the Lean 4 language.

The kernel (fusion.ml) was translated by hand to ensure high accuracy, and the remainder of the HOL Light system was translated interactively using Kiro CLI with Claude Opus 5.5.  Lean 4 has many similarities to OCaml and it was possible to faithfully translate most aspects of HOL Light. However, there are two important differences:

1. Lean 4 is a pure functional language meaning that the read-eval-print loop (REPL), mutable data, and exceptions are done via the IO Monad.  Exception handling was particularly cumbersome to translate due to the .ok/.error matching that would prevent HOL definitions from composing cleanly.  Failures keep HOL Light's own messages.
1. The parser is integrated with Lean '#eval' statements.  This required some changes to the HOL Light syntax, most notably HOL expressions must now be enclosed in '[[' and ']]', rather than backquotes.  Turning a quotation into a term runs the parser, an `IO` action, so it needs a small amount of unsafe code; it is kept to a few functions (see Layout below).

## Getting started ##

The port is designed to be used interactively within VS Code with the Lean plugin.  To get started, open the file Prove.lean and start typing, e.g:

`#eval prove ([[ p \/ p ==> p ]]) (DISCH_THEN (DISJ_CASES_THEN2 ACCEPT_TAC ACCEPT_TAC))`

The output will be shown in the Lean InfoView window, in this case:

`|- p \/ p ==> p`

Prove.lean imports `Session`, which loads the whole library in the same order as HOL Light's `hol_lib.ml`.  This takes about 12 seconds each time the file is opened, because the theorems are proved when the library loads, as in HOL Light.  Prove.lean can also be run from the command line with `make prove` or `lake lean Prove.lean`.  Use `lake lean`, not `lake env lean`: only `lake lean` (and the VS Code extension) loads the compiled native code, and without it the load takes about 5 minutes.  `make prove` also shows the messages printed while loading (they are not shown when loading in VS Code).  By default it uses level 2: HOL Light's verbose messages during the load, about 250,000 lines.  `make prove SHOW_LOAD=1` shows only HOL Light's default messages (about 5,000 lines).  With `lake lean`, set `HOLLEAN_SHOW_LOAD=1` or `2`.  These switches are off by default, as in HOL Light; set them yourself with, for example, `#eval copverb.set true`.

A few things to know:

* Parenthesise a quotation when it is not the last argument: `prove ([[...]]) tac` works, `prove [[...]] tac` does not parse.
* As in HOL Light, after loading, a variable with no type information defaults to a natural number.  Write `[[!x y:real. ...]]` for real numbers; `&n`, `abs` and `max` already make a term real.
* To keep a result under a name, as HOL Light's `let th = NUM_REDUCE_CONV `2 + 2 * 3`;;`, define it: `def th : thm := NUM_REDUCE_CONV [[2 + 2 * 3]]`.  Later commands can use `th`; a failure is reported with HOL Light's message.
* HOL Light's online help is available as `#eval help("NAME")`, e.g. `#eval help("REAL_ARITH")`; an unknown name lists the closest entries, though note that the help uses HOL Light syntax and not the new Lean syntax.
* `#eval Help.search [Help.name "ADD"]` searches the theorem database, like HOL Light's `search [name "ADD"]`.  It needs `import Database` (Prove.lean imports only `Help`, so add it there).
* Interactive proofs use HOL Light's subgoal package, and each command prints the goalstack:

```
#eval g ([[x + 1 = 1 + x /\ 1 + 1 = 2]])
#eval e CONJ_TAC
#eval e ARITH_TAC
```

`b`, `r n`, `p`, `er`, `set_goal`, `top_thm` and `flush_goalstack` are available too.

See the HolTest directory for further examples of HOL Lean code.

## Layout ##

| Path | Contents |
|---|---|
| `HolCore/` | the kernel and core proof infrastructure (fusion.ml to impconv.ml) |
| `HolMath/` | the mathematical theories (pair.ml to define.ml) |
| `SessionCore/`, `SessionMath/` | the session state: one module per HolCore file with load-time state (bool.ml to impconv.ml) and one per HolMath file (pair.ml to define.ml), each building its file's theorems when it is imported, and the names HOL Light users type |
| `Session.lean` | imports SessionCore and SessionMath, so importing it loads the whole library, in `hol_lib.ml` order |
| `HolToplevel.lean` | helpers for the translated toplevel sessions (OCaml's `let x = e;;` evaluated once, values kept between `#eval`s) |
| `HolLibrary/` | files from HOL Light's `Library/` (so far `prime.ml`, `floor.ml`, `components.ml`, `records.ml`, `bdd.ml`, `words.ml`, `analysis.ml`, `rstc.ml`, `transc.ml`, `wo.ml`, `card.ml`, `bitmatch.ml`, `products.ml`, `agm.ml`, `iter.ml`, `bitsize.ml`, `binary.ml`, `isum.ml`, `frag.ml`, `binomial.ml`, `pocklington.ml`, `ringtheory.ml`, `integer.ml`, `multiplicative.ml`, `primitive.ml`, `pratt.ml`, `poly.ml`, `matroids.ml`, `calc_real.ml`, `permutations.ml`, `jacobi.ml`, `word_automata.ml`, `q.ml`, `fieldtheory.ml`, `grouptheory.ml`, `modmul_group.ml`, `symmetric_group.ml`, `ring_det.ml`, `ring_groups.ml`, `galois.ml`, `finite_fields.ml`, `cyclotomic.ml`, `normal_basis.ml`, `szemeredi.ml`, `llist.ml`, `pythagorean.ml`, `dedekind_sums.ml` and `symmetric_sums.ml`: every Library file except `tactician_light.ml`, a tool that runs tactics given as OCaml source and so has no Lean counterpart; and also `100/bertrand.ml`, which `szemeredi.ml` needs, and `100/inclusion_exclusion.ml`, which Probability/ needs), pure like HolMath |
| `SessionLibrary/` | connects `HolLibrary` to Session and exports its theorems by name; importing a module loads its Library file |
| `HolMultiLib/` | files from HOL Light's `Multivariate/`: `misc.ml`, `vectors.ml`, `msum.ml`, `determinants.ml`, `clifford.ml`, `metric.ml`, `topology.ml`, `homology.ml`, `specialtopologies.ml`, `convex.ml`, `complexes.ml`, `cross.ml`, `tarski.ml`, `wlog.ml`, `wlog_examples.ml`, `cvectors.ml`, `paths.ml`, `paracompact.ml`, `polytope.ml`, `degree.ml`, `derivatives.ml`, `integration.ml`, `measure.ml`, `canal.ml`, `transcendentals.ml`, `realanalysis.ml`, `geom.ml`, `lpspaces.ml`, `moretop.ml`, `cauchy.ml`, `gamma.ml`, `flyspeck.ml`, `profinite_groups.ml`, `infinite_galois.ml`, `family_sums.ml`, `zeta.ml`, `periodic_holomorphic.ml`, `qseries.ml`, `mellin.ml`, `poisson_summation.ml` and `zeta_functional_equation.ml`; and also `100/fourier.ml`, which `poisson_summation.ml` and Probability/ need (pure, like HolLibrary) |
| `SessionMultiLib/` | connects `HolMultiLib` to Session and exports its theorems, conversions and tactics by name; importing a module loads its Multivariate file and the files it needs |
| `HolEC/` | all 36 files of HOL Light's `EC/` (elliptic curves): the curve forms (`weierstrass.ml`, `montgomery.ml`, `edwards.ml`), their coordinate systems (`projective.ml`, `jacobian.ml`, `xzprojective.ml`, `exprojective.ml`) and formularies, the maps between forms (`edmont.ml`, `edmont4.ml`, `montwe.ml`), `quadext.ml` and the generic Montgomery ladder `xladder.ml`, `excluderoots.ml` and `computegroup.ml`, and the standard curves (NIST P-192 to P-521, secp192k1/224k1/256k1, SM2, edwards25519, curve25519, wei25519, x25519, edwards448, curve448 and x448, and the 4-isogeny from edwards448 to curve448) (pure, like HolLibrary) |
| `SessionEC/` | connects `HolEC` to Session and exports its theorems, rules, tactics and conversions by name; importing a module loads its EC file and the files it needs |
| `HolDivStep/` | the 4 files of HOL Light's `Divstep/`: `divstep.ml` (the Bernstein-Yang divstep iteration), `idivstep.ml` (its integer-only version and matrices), `hull_light.ml` (Daniel J. Bernstein's machine-generated proof of the bounds, from his hull-light Sage script) and `divstep_bounds.ml` (the termination bounds) (pure, like HolLibrary) |
| `SessionDivStep/` | connects `HolDivStep` to Session and exports its theorems and `hull_light.ml`'s helper tactics by name; importing a module loads its Divstep file and the files it needs |
| `HolRQE/` | all 38 files of HOL Light's `Rqe/` (Sean McLaughlin's real quantifier elimination, `REAL_QELIM_CONV`): the libraries (`rqe_lib.ml` to `num_calc_simp.ml`), the polynomial and sign-matrix theory (`asym.ml` to `work_thms.ml`), the procedure (`testform.ml` to `rqe_main.ml`) and `examples.ml` (pure, like HolLibrary) |
| `SessionRQE/` | connects `HolRQE` to Session and SessionLibrary and exports its theorems, rules and conversions by name; importing a module loads its Rqe file and the files `Rqe/make.ml` loads before it |
| `HolANT/` | all 95 files of HOL Light's `ANT/` (algebraic number theory: Dedekind domains, number fields and rings of integers, class groups, discriminants and differents, Hilbert theory, units and the Dirichlet unit theorem, Minkowski theory, quadratic and cyclotomic fields, absolute values and places, valuations and absolute values, ray class groups, the Dedekind zeta function, the Frobenius density theorem and Frobenius congruences), and `HolANT/Prelude.lean`, the translation's helpers (pure, like HolLibrary) |
| `SessionANT/` | connects `HolANT` to Session, SessionLibrary and SessionMultiLib and exports its theorems by name; importing a module loads its ANT file and the files it needs |
| `HolProbability/` | all 10 files of HOL Light's `Probability/` (probability spaces and measure, random variables, independence, expectation, martingales and their convergence, characteristic functions, the central limit theorem, ergodic theorems and standard distributions), and `HolProbability/Prelude.lean`, the translation's helpers (pure, like HolLibrary) |
| `SessionProbability/` | connects `HolProbability` to Session, SessionLibrary and SessionMultiLib and exports its theorems by name; importing a module loads its Probability file and the files it needs |
| `HolComplex/` | all 9 files of HOL Light's `Complex/` (its own complex numbers over the reals of Library/transc.ml, complex transcendental functions, polynomials, the fundamental theorem of algebra, complex quantifier elimination and Gröbner bases with their example files as tests); Complex/ and Multivariate/ both define `complex`, so as in HOL Light they are never loaded together (pure, like HolLibrary) |
| `SessionComplex/` | connects `HolComplex` to Session and SessionLibrary and exports its theorems, conversions and rules by name; importing a module loads its Complex file and the files it needs |
| `Help.lean`, `Database.lean`, `Help/` | help.ml, database.ml and HOL Light's help files |
| `HolTest/` | the test suite (about 5,170 checks), including the examples from HOL Light's help files and its UnitTests; built only by `make test` and `make check` |
| `Hol.lean` | the `hollean` executable (`hol.ml`); it does not import the tests |
| `HolTrace/`, `HolTrace.lean` | the `holtrace` executable: a proof reconstructor for [HOLTrace](https://holtrace.cr.yp.to) files (see `HolTrace/README.md`) |
| `SessionMultiLib/ComplexDatabase.lean` | `Multivariate/complex_database.ml`: importing it loads the files `make_complex.ml` loads and makes `search` see all 21,482 of their theorems |
| `SessionMultiLib/MultivariateDatabase.lean` | `Multivariate/multivariate_database.ml`: the same for `make.ml`'s files (17,880 theorems) |
| `HolTutorial/` | translations of HOL Light's Tutorial/ files, one toplevel session each in Prove.lean style (built by `make tutorial` and `make check`); Vectors.ml (it needs Examples/sos.ml, which needs the external solver csdp) and the two files that load it are not translated yet |
| `HolExamples/` | translations of 46 files of HOL Light's Examples/ (those whose dependencies are translated, except sos.ml, which needs the external solver csdp), in the same style (built by `make examples` and `make check`; BitBlast takes about 10 minutes) |
| `Hol100/` | translations of 66 of the 68 files of HOL Light's 100/ (proofs from the "top 100 theorems" list), in the same style; not translated: ceva.ml and thales.ml (REAL_SOS, which needs csdp) (built by `make hundred` and `make check`; Transcendence takes about 13 minutes) |
| `HolLogicArith/` | translations of HOL Light's Logic/ (18 files) and Arithmetic/ (8 files; its fol.ml is `ArithFol`), in the same style; each module imports the files its make.ml loads before it (built by `make logic` and `make check`) |
| `Prove.lean` | your scratchpad |
| `VERYQUICK_REFERENCE.txt`, `QUICK_REFERENCE.txt` | HOL Light's two quick-reference sheets, converted to HolLean's syntax and names, with notes where HolLean differs |

HolCore, HolMath, HolLibrary, HolMultiLib, HolEC, HolDivStep, HolRQE, HolANT, HolProbability and HolComplex contain no `sorry` and no `unsafe` code except one audited function, `shareTyImpl` in `HolCore/Fusion.lean`; the build checks this.  It implements `shareTy`, which is logically the identity on types: a cache that makes equal types built by the kernel one object, so comparing them is quick.  Session's layers are built by `initialize` when it is imported, and everything built on it (SessionLibrary, SessionMultiLib, SessionEC, SessionDivStep, SessionRQE, SessionANT, SessionProbability, SessionComplex, the translations, your own files) is ordinary safe code.  The only `unsafe` code is a few functions that turn an `IO` action into a value, each behind a safe `implemented_by` declaration: in `SessionCore/Base.lean` (quotations and printing), `SessionMath/Sets.lean` (one rule) and `HolToplevel.lean`; and some helpers in the test suite.

To use a `Library/` file, import its `SessionLibrary` module; importing it is the equivalent of HOL Light `needs`, and loads the files it needs too:

```lean
import SessionLibrary.Prime             -- needs "Library/prime.ml"
open Session SessionLibrary.Prime
#eval PRIME_DIVPROD
#eval GCD_CONV [[gcd(12,18)]]
```

The modules are named after the files: `prime.ml` is `SessionLibrary.Prime`, `floor.ml` `Floor`, `components.ml` `Components`, `records.ml` `Records`, `bdd.ml` `BDD`, `words.ml` `Words`, `analysis.ml` `Analysis`, `rstc.ml` `RSTC`, `transc.ml` `Transc`, `wo.ml` `Wo`, `card.ml` `Card`, `bitmatch.ml` `BitMatch`, `products.ml` `Products`, `agm.ml` `Agm`, `iter.ml` `Iter`, `bitsize.ml` `Bitsize`, `binary.ml` `Binary`, `isum.ml` `Isum`, `frag.ml` `Frag`, `binomial.ml` `Binomial`, `pocklington.ml` `Pocklington`, `ringtheory.ml` `RingTheory`, `integer.ml` `Integer`, `multiplicative.ml` `Multiplicative`, `primitive.ml` `Primitive`, `pratt.ml` `Pratt`, `poly.ml` `Poly`, `matroids.ml` `Matroids`, `calc_real.ml` `CalcReal`, `permutations.ml` `Permutations`, `jacobi.ml` `Jacobi`, `word_automata.ml` `WordAutomata`, `q.ml` `Q` (module Pa: `SessionLibrary.Q.Pa`), `fieldtheory.ml` `FieldTheory`, `grouptheory.ml` `GroupTheory`, `modmul_group.ml` `ModmulGroup`, `symmetric_group.ml` `SymmetricGroup`, `ring_det.ml` `RingDet`, `ring_groups.ml` `RingGroups`, `galois.ml` `Galois`, `finite_fields.ml` `FiniteFields`, `cyclotomic.ml` `Cyclotomic`, `normal_basis.ml` `NormalBasis`, `szemeredi.ml` `Szemeredi`, `llist.ml` `Llist`, `pythagorean.ml` `Pythagorean`, `dedekind_sums.ml` `DedekindSums`, `symmetric_sums.ml` `SymmetricSums`, `100/bertrand.ml` `Bertrand` and `100/inclusion_exclusion.ml` `InclusionExclusion`.

As in HOL Light, not every combination of library files can be loaded into one session: loading `analysis.ml`, then `rstc.ml`, then `transc.ml` fails (with `EQT_ELIM`) in both.  So there is no module that imports them all; import the ones you need.

The translated `Multivariate/` files work the same way, through `SessionMultiLib`: `misc.ml` is `SessionMultiLib.Misc`, `vectors.ml` `Vectors`, `msum.ml` `MSum`, `determinants.ml` `Determinants`, `clifford.ml` `Clifford`, `metric.ml` `Metric`, `topology.ml` `Topology`, `homology.ml` `Homology`, `specialtopologies.ml` `SpecialTopologies`, `convex.ml` `Convex`, `complexes.ml` `Complexes`, `cross.ml` `Cross`, `tarski.ml` `Tarski`, `wlog.ml` `Wlog`, `wlog_examples.ml` `WlogExamples`, `cvectors.ml` `CVectors`, `paths.ml` `Paths`, `paracompact.ml` `Paracompact`, `polytope.ml` `Polytope`, `degree.ml` `Degree`, `derivatives.ml` `Derivatives`, `integration.ml` `Integration`, `measure.ml` `Measure`, `canal.ml` `Canal`, `transcendentals.ml` `Transcendentals`, `realanalysis.ml` `RealAnalysis`, `geom.ml` `Geom`, `lpspaces.ml` `LpSpaces`, `moretop.ml` `MoreTop`, `cauchy.ml` `Cauchy`, `gamma.ml` `Gamma`, `flyspeck.ml` `Flyspeck`, `profinite_groups.ml` `ProfiniteGroups`, `infinite_galois.ml` `InfiniteGalois`, `family_sums.ml` `FamilySums`, `zeta.ml` `Zeta`, `periodic_holomorphic.ml` `PeriodicHolomorphic`, `qseries.ml` `QSeries`, `mellin.ml` `Mellin`, `poisson_summation.ml` `PoissonSummation`, `zeta_functional_equation.ml` `ZetaFunctionalEquation` and `100/fourier.ml` `Fourier`.  Importing `SessionMultiLib.Determinants` loads vectors.ml and misc.ml first, and the Library files they need:

```lean
import SessionMultiLib.Determinants     -- needs "Multivariate/determinants.ml"
open Session HolLight.Syntax SessionMultiLib.Vectors SessionMultiLib.Determinants
#eval DET_MUL
#eval prove ([[ !a b:real^N. dist(a,b) = dist(b,a) ]])
    (GEOM_ORIGIN_TAC ([[ a:real^N ]]) THEN REWRITE_TAC [DIST_SYM])
```

`pratt.ml` (like HOL Light) calls PARI/GP's `gp` to factor numbers while it loads, so it needs `gp` on the `PATH`; without it, loading fails with HOL Light's message "factor: Call to GP/PARI failed".

The `EC/` files work the same way, through `SessionEC`: `misc.ml` is `SessionEC.Misc`, `weierstrass.ml` `Weierstrass`, `montgomery.ml` `Montgomery`, `edwards.ml` `Edwards`, `projective.ml` `Projective`, `jacobian.ml` `Jacobian`, `xzprojective.ml` `XZProjective`, `exprojective.ml` `EXProjective`, `formulary_projective.ml` `FormularyProjective`, `formulary_jacobian.ml` `FormularyJacobian`, `formulary_xzprojective.ml` `FormularyXZProjective`, `edmont.ml` `Edmont`, `edmont4.ml` `Edmont4`, `montwe.ml` `Montwe`, `excluderoots.ml` `ExcludeRoots`, `computegroup.ml` `ComputeGroup`, `nistp192.ml` to `nistp521.ml` `NistP192` to `NistP521`, `secp192k1.ml` `Secp192k1`, `secp224k1.ml` `Secp224k1`, `secp256k1.ml` `Secp256k1`, `ccsm2.ml` `CCSM2`, `edwards25519.ml` `Edwards25519`, `curve25519.ml` `Curve25519`, `wei25519.ml` `Wei25519`, `family25519.ml` `Family25519`, `quadext.ml` `QuadExt`, `xladder.ml` `XLadder`, `x25519.ml` `X25519`, `edwards448.ml` `Edwards448`, `curve448.ml` `Curve448`, `x448.ml` `X448` and `family448.ml` `Family448`.  Loading is slow where HOL Light's is: each curve file spends a few minutes in primality certificates and point arithmetic.  Several curve files define the same constants (`p_25519` in edwards25519.ml, curve25519.ml and wei25519.ml); as in HOL Light the later definitions are benign redefinitions, and the Lean names can be qualified (`SessionEC.Curve25519.p_25519`).

The `Divstep/` files are `SessionDivStep.Divstep`, `IDivstep`, `HullLight` and `DivstepBounds`.  As in HOL Light, `hull_light.ml` must be loaded under real-number priority: import `SessionDivStep.DivstepBounds`, which loads the files in `Divstep/make.ml`'s order (floor.ml, whose `prioritize_real` comes after integer.ml's `prioritize_int`, before hull_light.ml).  Importing `SessionDivStep.Divstep` and then `SessionDivStep.HullLight` fails, as `needs "Divstep/divstep.ml"` followed by `needs "Divstep/hull_light.ml"` does in HOL Light (REAL_ARITH sees integer terms).  hull_light.ml's `["timing",...,Sys.time()]` lines are not translated.

The `Rqe/` files are `SessionRQE.<Module>`, named after the files (`rqe_main.ml` is `SessionRQE.RqeMain`, `work_thms.ml` `WorkThms`, and so on).  Import `SessionRQE.RqeMain` for `REAL_QELIM_CONV`; importing it replays the 500 or so theorems of the files before it, which takes about 17 minutes on the author's machine.  `SessionRQE.Examples` is `examples.ml`: importing it runs its 101 timed `REAL_QELIM_CONV` examples (`Rqe/make.ml` does not load it), some of which take minutes.

The `ANT/` files are `SessionANT.<Module>`, named after the files (`numfield.ml` is `SessionANT.Numfield`, `dedekind_zeta.ml` `DedekindZeta`, and so on).  As in HOL Light, each file can be loaded on its own with the files it needs; importing all of them (with Multivariate/cauchy.ml and the other prerequisites) re-proves their theorems in about 15 minutes on the author's machine.

The `Probability/` files are `SessionProbability.<Module>`, named after the files in the same way (`measure.ml` is `SessionProbability.Measure`, `characteristic_functions.ml` `CharacteristicFunctions`, `clt.ml` `Clt`); importing one loads it and the files it needs, as HOL Light's `needs` does.

The `Complex/` files are `SessionComplex.<Module>`: `complexnumbers.ml` is `SessionComplex.ComplexNumbers`, `complex_transc.ml` `ComplexTransc`, `cpoly.ml` `CPoly`, `fundamental.ml` `Fundamental`, `quelim.ml` `Quelim`, `complex_grobner.ml` `ComplexGrobner` and `complex_real.ml` `ComplexReal`; `quelim_examples.ml` and `grobner_examples.ml` are the test modules HolTest/ComplexQuelimExamplesTest.lean and ComplexGrobnerExamplesTest.lean.  Do not import a SessionComplex module together with a SessionMultiLib one.

Each library name is exported under its HOL Light name.  Where a library rebinds a name that Session (or a library it needs) already has, qualify it: `transc.ml` rebinds `DIVISION_0`, `REAL_DIV_SQRT`, `SQRT_EVEN_POW2` and `SUM_DIFFS` from the core and `SYM_CANON_CONV` and `EXT_CONV` from `analysis.ml`, so write `SessionLibrary.Transc.SUM_DIFFS` for transc's version.  `isum.ml` rebinds `INT_OF_REAL_THM` (a stronger version of int.ml's rule); use `SessionLibrary.Isum.INT_OF_REAL_THM` for isum.ml's.  `pocklington.ml` rebinds lib.ml's `num_0`, `num_1` and `num_2` (same values; `HolCore.Lib.num_0` is the core one).

HolMath and `HolLibrary/Prime.lean` are translated by hand and read much like the OCaml: `HolMath/Base.lean` provides HOL Light's tactics, rules and conversions under their own names, with infix `THEN`, `THENL`, `ORELSE`, `THENC`, `ORELSEC` and `o`.

## Building and testing ##

You need Lean 4 (installed with `elan`; the version is fixed in `lean-toolchain`).  The main make targets:

* `make build` builds everything except the tests: the `hollean` executable and HOL Light's Library/, Multivariate/, EC/, Divstep/, Rqe/, ANT/, Probability/ and Complex/ files.  A build from scratch takes a while, mostly compiling to C.
* `make test` builds and runs the tests (the HolTest library; nothing else imports them) and prints assertion counts per module.  There is no output until the build finishes.
* `make verify` checks the build log for errors, warnings, failed tests, panics, and `unsafe` (other than `shareTyImpl`) or `sorry` in the pure libraries, and runs `HolTest/InitGate.lean`, which rejects any `initialize` of function type (Lean never runs such an initialiser in compiled code).
* `make check` does a clean build of everything, including the tests and the translations, followed by `make verify`.  From scratch it takes about three and a half hours on a 96-core cloud desktop with `THREADS=24`.  It first builds the wiring libraries (SessionLibrary, SessionMultiLib, SessionEC, SessionDivStep, SessionRQE, SessionANT, SessionProbability, SessionComplex) with `HOLLEAN_REPLAY=0`, so that compiling them does not re-prove the library files they import; the proofs run when the tests and translations are compiled.
* `make tutorial` builds the tutorial translations (HolTutorial), printing each session's output; `make examples`, `make logic` and `make hundred` do the same for HolExamples, HolLogicArith and Hol100.
* `make help` lists the other targets.

GitHub Actions runs `make core` on pushes to main and on pull requests (`.github/workflows/ci.yml`).

By default HolCore, HolMath, the session libraries (SessionCore, SessionMath, Session) and the executable are compiled to native code at `-O3`, and HolToplevel and the translated libraries (HolLibrary, HolMultiLib, HolEC, HolDivStep, HolRQE, HolANT, HolProbability, HolComplex) at `-O0`: their generated C is mostly one-off set-up code, and very large (RingTheory's is 205 MB), so at `-O0` it compiles in minutes rather than an hour.  Their wiring libraries (SessionLibrary, SessionMultiLib, ...) are not compiled to native code.  `make build-O3`, `make test-O3` and `make check-O3` compile everything at `-O3`, and `OPT=N` compiles everything at `-ON` for any target (for example `make test OPT=1`).  Each `OPT=N` build has its own directory, `.lake/build-ON`.

## Known differences from HOL Light ##

* `dest_small_numeral` does not fail on numbers too large for an OCaml `int`.
* Some long terms are broken across lines differently.
* When types are printed, a pair is printed with a space after the comma, `((a:A), (b:A))`, where HOL Light prints `((a:A),(b:A))`.
* By default, results that come from HOL Light's hash-based lookup tables (for example `atoms`) can come out in a different order.  Setting the environment variable `HOLLEAN_OCAML_HASH` makes them use OCaml's hash and match HOL Light's order.
* `ORELSE_TCL` and `REPEAT_TCL` also catch a failure of the following tactic.
* OCaml's physical equality `==` is translated as structural equality, because pointer comparison needs `unsafe` code.  Results are the same, but a test of whether two values are the same object gives `true` for equal copies: in `qmap`'s help example, `map I million == million` is `true`, not `false`.
* `SessionLibrary.Analysis` exports every name `Library/analysis.ml` defines under its HOL Light name.  About 100 of them, such as `REAL_LE_TRANS`, `SUM_LE`, `sum` and `EXPAND_TAC`, are also names in `Session`, where they refer to the core versions.  With both namespaces open, write `SessionLibrary.Analysis.SUM_LE` or `Session.SUM_LE`.  In HOL Light the later binding simply shadows the earlier one.
* Names that are not valid in Lean are changed: `omit` is written `«omit»`, and `WF_REC_CASES'` is `WF_REC_CASES_prime`.
* HOL Light redefines a few functions, each later definition replacing the earlier: `GEN_REAL_ARITH` and `REAL_ARITH` (twice in realarith.ml, then calc_rat.ml), `REAL_ARITH_TAC` (real.ml, then calc_rat.ml), and `INT_ARITH`, `INT_ARITH_TAC`, `ASM_INT_ARITH_TAC`, `INTEGER_RULE` and `INTEGER_TAC` (twice in int.ml).  Here the plain name is always the final version, the one HOL Light's users get.  The earlier versions stay available under numbered names (`REAL_ARITH1`, `REAL_ARITH2`, `REAL_ARITH_TAC1`, `INT_ARITH1`, ...), and the final versions also have numbered names (`REAL_ARITH3`, `REAL_ARITH_TAC2`, `INT_ARITH2`, ...).

Please let me know how you get on, and if you find any issues.

Chris
# HolLean
