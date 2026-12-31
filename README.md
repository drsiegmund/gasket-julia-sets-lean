# Lean project for "Rational maps with generalized Sierpiński gasket Julia sets: the general case"

Lean 4 code for the article "Rational maps with generalized Sierpiński gasket Julia sets: the general case" by Stefan Siegmund.
arXiv identifier: [arXiv:2612.48101](https://arxiv.org/abs/2612.48101). The numbers of theorems and formulas are those of the arXiv version.

* Lean 4.33.0 (`lean-toolchain`), Mathlib tag `v4.33.0`, commit `db584cd6d46c92f209a44c0f1c829460d327499d`.
* `ARTICLE-INDEX.md`: which statement of the article corresponds to which Lean theorem, and what is assumed.
* `Audit.lean`: automated check that no declaration of the project uses an axiom other than `propext`, `Classical.choice`,
  `Quot.sound`; the output is in `audit.log`.

**The article is not completely formalised**: remarks, problems, figures and numerical values are in general not covered.
How text and Lean code were compared is described under "Use of AI". All 44 numbered theorems, propositions, lemmas, corollaries and examples are proved, without a hypothesis from the
literature; `ARTICLE-INDEX.md` says for each of them in which form.

In the files `J` is defined as the boundary of the basin of `∞` (`Julia`). `julia_eq` in `Gasket/JuliaSet.lean` proves for `λ ≠ 0`, `n ≥ 2`, `m ≥ 1` that this is the Julia
set in the usual sense, the complement of the set where the iterates are normal. The `N`-gaskets of Proposition 8.12 are constructed in `Gasket/NGasketExists.lean`.

The article uses eight theorems from the literature which are missing in Mathlib. In the files on the article they are explicit hypotheses of the theorems
(`Prop`s, not axioms), so that one can read off which theorem needs which of them. **All eight hypotheses are proved in this project**, four of them only for the maps
to which they are applied and not in the generality of the literature. `Gasket/Unconditional.lean` puts the proofs in: for a theorem `foo` with such
hypotheses, `Gasket.Full.foo` is the same theorem without them.

| Hypothesis | Source (numbers to be compared with the printed books) | What is proved | Proof |
|---|---|---|---|
| `Boettcher` | Böttcher's theorem with its global form; Milnor, *Dynamics in One Complex Variable*, 3rd ed., Theorems 9.1, 9.3 | as stated in `Textbook` | `boettcher` in `BoettcherProof` |
| `Schoenflies` | the Schoenflies theorem | as stated in `Textbook` | `schoenflies` in `SchoenfliesProof`, from the library schoenflies-lean |
| `Caratheodory` | Pommerenke, *Boundary Behaviour of Conformal Maps*, Theorem 2.1, one direction | as stated in `Textbook` | `caratheodory` in `CaratheodoryProof` |
| `NoIndifferent` | Milnor, Corollary 14.5: no indifferent cycles for postcritically finite maps | as stated in `Textbook`, that is, for maps with a superattracting fixed point at `∞` | `noIndifferent` in `NoIndifferentProof` |
| `Mane` | Mañé, *On a theorem of Fatou*, 1993, Theorem II, the part on the diameters | for maps whose critical orbits are finite | `mane` in `ManeProof` |
| `ThurstonMS` | Douady and Hubbard, *A proof of Thurston's topological characterization of rational functions*, 1993, Theorem 1, the uniqueness part | for MS maps with a common critical angle: they are conjugate by a linear map | `thurstonMS` in `RigidityProof` |
| `ERSMS` | Eroğlu, Rohde and Solomyak, *Quasisymmetric conjugacy between quadratic dynamics and iterated function systems*, 2010, Theorem 3.1 | for MS maps and polygaskets | `ersMS` in `QuasiSymProof` |
| `SullivanG` | Sullivan's theorem with the classification of the periodic Fatou components; Milnor, Section 16, Section 8, Theorems 10.15 and 11.17, Lemma 15.7 | for maps with (G): the Fatou set is the basin of `∞` | `sullivanG` in `Wandering`; that there are no wandering domains is taken from the library no-wandering-domains |

The general forms of the last three are `Thurston` (`Textbook`), `ERS` (`PolyQS`) and `Sullivan` (`Structure`). They are not proved here, and no theorem of the article depends on
them; `thurstonMS_of_thurston`, `ersMS_of_ers` and `sullivanG_of_sullivan` deduce the special cases from them.

| Used for | Hypotheses |
|---|---|
| Lemma 2.1, the symmetry of `φ` for real `λ` (`lemma_8_3_a`) | `Boettcher` |
| Lemma 2.4 | `Boettcher`, `Caratheodory` |
| Theorem A under its own hypothesis (`theoremA_full`) | `Boettcher`, `Caratheodory`, `Schoenflies` |
| Lemma 6.1; Lemmas 8.3(a) and 8.4 (the ray `0`) with the coordinate given | `Schoenflies` |
| Section 4, Theorems B, D(a), (b), Corollary 7.7 and Lemma 8.3(b) for maps with (G) (`Gasket/CellsFull.lean`, `Gasket/Final.lean`) | `Boettcher`, `Caratheodory`, `Schoenflies` |
| the first part of Lemma 5.1 (`fatou_G`; `SullivanG` alone), the complete Theorem C, Theorem D(c) and Proposition 6.2 for maps with (G) (`Gasket/TheoremC.lean`, `Gasket/CutSets.lean`) | these and `SullivanG` |
| the same for MS maps; Theorem E, Examples 6.6 and 7.2, Lemmas 8.1 and 8.9, Propositions 8.5(a) and 8.12 | `Boettcher`, `Schoenflies`, `Mane`, `NoIndifferent` |
| Theorem F(a) and Corollary 7.6 for `κ ≠ 1/2`, with `κ` given | `Schoenflies` |
| Proposition 7.5(a) | `Schoenflies`, `Mane`, `NoIndifferent` |
| Proposition 7.5(b), (c), Theorem F(b) "only if", Corollary 7.6 for `κ = 1/2`, `homeo_moebius` | those for MS maps and `ThurstonMS` |
| Lemmas 2.3, 2.8, 7.3, 8.2, 8.8, 8.10, 8.11, the fixed point in Lemma 8.4, Theorem F(b) "if", Theorem 8.7(a), `isMS_lamstar` | none |
| Theorem 8.7(b) | those for MS maps |
| Theorem 8.7(c) | `ERSMS` |

`isMS_lamstar` (`Gasket/RealMS.lean`) says that `R_{λ_*,n,m}` is an MS map for every even `n ≥ 2` and `m ≥ 1`; so the theorems on MS maps are not vacuous.

## Where the proofs differ from the article

* Local connectivity of `β` for MS maps is deduced from Mañé's theorem (`Landing`).
* Proposition 7.5(b): the end of the proof uses the uniqueness of the normalised coordinate (`Rigidity`).
* Corollary 7.6: uniqueness is proved for two homeomorphisms at once, not by composition with rotations (`Symm`).
* Proposition 8.5(a): the angle of `c_0` is found from the symmetry under complex conjugation (`RealAngles`).
* Theorem F(a) is proved three times: in the blocks of the article (`Blocks`; this proof is used for the actual maps in `Classification`), by digits with
  more cases (`ClassifyShort`), and for equal exponents by itineraries (`Track`, `Classify`).

## The blocks of the proofs

The longer proofs of the article are divided into blocks. Block k in the proof of a statement is the theorem `<statement>_block<k>` in one of the files `Blocks*.lean`,
`StepsMore` or `StepsFinal`; for example, Block 3 in the proof of Lemma 6.1 is `lemma_6_1_block3`. Two pairs of blocks are proved together, in `lemma_3_2_block1_2` and
`lemma_5_1_block2_3`. Parts of a block which are separate theorems have an addition to the name (`lemma_8_8_block4_pieces`).

For Theorem F(a) also most steps of the reasons are theorems of their own. The sequences are numbered from 0 in Lean and from 1 in the article. All names in the table are in
the namespace `Gasket.Blocks`, except `exists_tree`, `theoremF_a_blocks`, `classification_G` and `BlocksMore.kappa_sign_julia`.

| Article | Lean |
|---|---|
| index, fraction, digit | `ix_eq`, `mem_ix`, `exists_onArc`, `OnArc.unique`, `digit_eq` |
| the digits along an orbit | `digits` |
| following an orbit | `derived_v`, `follow_orbit` |
| the homeomorphisms `h_w` and their signs | `induced`, `exists_tree`, `tree_unique` |
| differences of indices; the congruence for the exponents | `index_diff`; `exponent_congruence` |
| Block 1, the digit of a point | `theoremF_a_block1` |
| Block 2, the digits determine `κ` | `theoremF_a_block2` |
| Block 3, the digits of `y` and `h(y)` | `theoremF_a_block3` (more general: `theoremF_a_block3_digits`) |
| Block 4, solving the congruences | `theoremF_a_block4`, `theoremF_a_block4_unique` |
| Block 5, the sign is constant along an orbit | `theoremF_a_block5`; the middle of the proof: `theoremF_a_block5_half` |
| Block 6, equal exponents, and `κ' = ±κ` | `theoremF_a_block6`, `theoremF_a_block6_digits` |
| the theorem | `theoremF_a_blocks`; for the actual maps `classification_G` |
| the second sentence of the theorem, on the sign of `h_l` | `BlocksMore.kappa_sign_julia` |
| the two facts on signs before Corollary 7.6 | `signs_agree`, `kappa_half_of_reflection` |

`BlocksReasons` (namespace `Gasket.BlocksReasons`) contains the steps of the reasons ("Why"): `theoremF_a_block3_step2` is step 2 in the reason of Block 3. The statements of
the blocks are proved again from these steps, on the way of the text; these theorems end in `_route`. The other theorems of the project do not use this file.

## How the theorems of the literature are proved

* Böttcher: the functional equation is solved by iteration in the coordinate `log w` (`BoettcherNear`), and the solution is continued as long as it meets no critical point (`Continuation`).
* Carathéodory: Wolff's length and area estimate; the topological part (`PlaneSep`) replaces Janiszewski's theorem.
* No indifferent cycles and Mañé: over a disc which meets the critical orbits only in its centre, all inverse branches exist in a coordinate `s` with `z + ε s^N`
  (`LocalDegree`), and by normality they shrink.
* Thurston: the conjugacy of Proposition 7.5(a) is conformal outside `J`. The Julia set has area zero (`AreaZero`), and an estimate of Dirichlet integrals shows that it
  is removable for this map (`Removal`); so the conjugacy is affine. No Teichmüller space is used.
* Eroğlu, Rohde, Solomyak: both sides are compared on every scale. On the polygasket this is the self-similarity (`SelfSimilar`), on `J` a distortion theorem for injective
  inverse branches (`Koebe`, `Univalent`, `Scales`); `QuasiSymMetric` puts them together.
* Sullivan: there are no wandering domains by the library no-wandering-domains. A periodic component outside the basin is excluded for maps with (G)
  directly: its orbits would tend to a fixed point on the boundary, and no multiplier of this point is possible (`Periodic`, `PeriodicSphere`). The general classification is not proved.

## Libraries used

Besides Mathlib, `lakefile.toml` names two libraries by other authors, at fixed commits; both have the Apache License 2.0.

* [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean): the theorem of Schoenflies. It was written for Mathlib 4.32; `patches/schoenflies-lean.patch` changes
  13 lines in 3 files for the version of Mathlib used here (names of lemmas; no statement is changed).
* [no-wandering-domains](https://github.com/will1491/no-wandering-domains) by Will (Ziang) Li: Sullivan's theorem. It uses the libraries RMT4 and Carleson, both also with the Apache License 2.0.

`det_mul` and `area_eq` in `CaratheodoryProof` are adapted from [Li-Zhong-QC-formalization](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization) (Apache License 2.0).

## Build

With [elan](https://github.com/leanprover/elan) installed (it reads `lean-toolchain`):

    lake exe cache get         # the dependencies and the compiled Mathlib
    scripts/patch-dependencies.sh
    lake build
    lake env lean Audit.lean   # axiom check

These commands are run automatically after every change, see `.github/workflows/ci.yml`. The same file contains, to be started by hand, a
replay of all proofs by the kernel of Lean, `lake env leanchecker Gasket`; it takes about 15 minutes and up to 14 GB of memory.

## Use of AI

The results rest on a verification process which the author set up and directed. The longer proofs were divided into short blocks with explicit reasons, all theorems,
propositions, lemmas, corollaries and examples were proved in Lean, and each step of the proofs was compared with the formal proofs in separate runs of the AI system.
Where this revealed a gap, it was closed and checked again. The author worked through the proofs block by block, decided on their final form, and takes full
responsibility for the content.

A *block* is a short statement with a short reason; a *step* is a single sentence of that reason. For example, one block in the proof of Theorem F(a) says that a certain
number `κ`, which belongs to each map, is determined by a sequence of digits. One of its steps says: if two maps have the same digits, the difference of their numbers `κ`
is zero, because otherwise certain differences, which are always less than 1, would grow without bound. The work went back and forth between text and Lean, first for the
blocks (*block-level refinement*), then for the single steps (*step-level refinement*). Appendix A of the article follows this block through all stages.

Work on this subject began in spring 2026, with the invitation to contribute to a special issue in memory of Robert L. Devaney. It builds on joint work published in 2007.
Lean was added later, in order to check the proofs. The AI system is Claude (Anthropic), used in Claude Code. It wrote the Lean code, this README and `ARTICLE-INDEX.md`,
apart from the libraries and the code by other authors named above. Lean checks the proofs. To check that the Lean statements express those of the article, it is enough to read the statements named
in `ARTICLE-INDEX.md` and the definitions they use, which are listed there.

## Licence

Apache License 2.0, see `LICENSE`.

## Files

| File | Content |
|---|---|
| `Angles` | Section 3: Lemmas 3.1, 3.3, Theorem A(a) |
| `Basics`, `Sphere` | the map on the Riemann sphere, critical points, basin, `B`, `T`, `J`; Lemma 2.8 |
| `Fatou` | `R` is continuous and open; `R⁻¹(J) = J`; `β, τ ⊆ J`; `R⁻¹(B) = B ∪ T`; `R⁻¹(β) = β ∪ τ` |
| `Contact` | Theorem A(c), Corollary 3.4, by counting preimages |
| `Determined`, `Cliques`, `MainDetermined` | Corollary 7.7, first for equal exponents, then in general |
| `BoundaryExt` | the first part of Lemma 2.3 in topological form |
| `General` | Lemmas 2.1, 2.3, 2.4 and Theorem A with the hypotheses of the article |
| `TrapChi` | the coordinate `χ` of Lemma 2.1(b) |
| `Arcs`, `AngleData` | Lemmas 4.1, 4.3 |
| `CellsFull` | Lemma 4.1, Proposition 4.2, Lemmas 4.5, 4.6 for the actual map, with the domains `S_w`, `U_w` (`SectionFour`) |
| `Cells` | Theorems B, C, D(c), Lemmas 4.5, 4.6 for the abstract system |
| `PiecesFull`, `BlocksPieces` | Lemmas 6.4, 6.5; Theorem D(a), (b) for all maps with (G), deduced from Theorem F(a) (`theoremD_G`); the blocks of these proofs |
| `Invariants`, `TheoremDb`, `SplitWord` | Section 6: Theorem D(a); a second proof of (b), through the cut pairs |
| `Coding`, `CodingTwo`, `Itinerary` | Section 7: Lemma 7.1, Theorem E |
| `Algorithm` | Theorem E for every choice of the critical angles, with the computation of the largest consistent family |
| `ExampleAddresses` | Example 7.2 |
| `Flip`, `FlipFormulas`, `Reflect`, `ArcPieces`, `MainFlip` | Example 6.6, first for the abstract system, then for `R_{λ,n,n}` |
| `RealG` | Lemma 8.3(b) |
| `RealParam`, `Polygasket` | Section 8: computations |
| `Concrete`, `Main` | the bridge to the actual map: the structures `Input`, `PlaneInput`, `Input.Shrink` |
| `Textbook` | the statements from textbooks; the Jordan curve theorem from Schoenflies |
| `Rays`, `Gamma`, `Coord` | Lemmas 2.1(a), 2.4, 3.2 |
| `Landing` | Lemma 2.4 and local connectivity of `β` for MS maps, from Mañé's theorem |
| `Branches`, `Sectors`, `Delta` | Proposition 4.2, connectedness of `J`; they prove all fields of `Input` |
| `Separation`, `CutSets` | Lemma 6.1, Proposition 6.2 |
| `CutOne`, `CutTwo` | Proposition 6.2(b) for two points, proved inside `J`; they prove `PlaneInput` |
| `Small`, `Components` | Proposition 5.6 (`Input.Shrink`), Lemmas 2.7, 5.1 |
| `Final` | **the main theorems** under the textbook hypotheses only |
| `GasketDefs`, `Structure`, `TheoremC` | the two definitions of a generalized gasket; Lemma 5.1, **Theorem C complete** (`theoremC_full_G`, `theoremC_full_MS`), Theorem D(c) for maps with (G) |
| `RealMS` | Proposition 8.5; Example 6.6 for `λ_*` |
| `TrapCoord`, `Turn` | Theorem A(b) for `T`; uniqueness of the normalised coordinate, Lemma 7.3 |
| `Track`, `Classify`, `ClassifyShort`, `Blocks`, `BlocksReasons`, `Classification` | Theorem F(a), first for the angle data, then for `R_{λ,n,m}`; Theorem F(b) "if" |
| `SphereConj`, `Conformal`, `Rigidity` | Proposition 7.5; Theorem F(b) |
| `Symm`, `SymmMain` | Corollary 7.6 |
| `HomeoMoebius` | homeomorphisms between the Julia sets of two MS maps are restrictions of Möbius or anti-Möbius transformations (after Corollary 7.6, used in Section 9) |
| `Criterion` | Lemma 8.1; Lemma 8.3(a) for the coordinate `φ` in `B` |
| `BlocksReal` | Lemmas 8.2 to 8.4; the blocks of Proposition 8.5 |
| `BlocksPoly` | Lemmas 8.8 to 8.11, Proposition 8.12; the blocks of Lemma 8.8 and Theorem 8.7 |
| `BlocksBase`, `BlocksSectors`, `BlocksABC`, `BlocksABCMap`, `BlocksSep`, `BlocksAddr`, `BlocksFlip`, `BlocksRigid`, `BlocksHomeo`, `BlocksRest`, `BlocksMore` | the blocks of the other sections; Lemma 7.3 (`BlocksRigid`); Lemma 8.9 and the second sentence of Theorem F(a) (`BlocksMore`) |
| `StepsSetting`, `StepsJordan`, `StepsContact`, `StepsModel`, `StepsMore`, `StepsFinal` | further steps of the proofs in Sections 2 to 8 |
| `RealAngles`, `RealMap` | Proposition 8.5(a); Proposition 8.12 for the real maps |
| `Glue`, `NGasket`, `VertexMS`, `NGasketExists` | Proposition 8.12; existence of the `N`-gaskets |
| `RatMap`, `Continuation`, `InverseBranch` | rational maps with a superattracting fixed point at `∞`; continuation and normality of inverse branches |
| `BoettcherNear`, `BoettcherProof`; `SchoenfliesProof`; `PlaneSep`, `CaratheodoryProof`; `PathDisc`, `NoIndifferentProof`; `LocalDegree`, `ManeProof` | proofs of `Boettcher`, `Schoenflies`, `Caratheodory`, `NoIndifferent`, `Mane` |
| `Koebe`, `Pcf`, `AreaTools`, `AreaZero`, `Weyl`, `Removal`, `RigidityProof` | proof of `ThurstonMS` |
| `SelfSimilar`, `Univalent`, `Scales`, `QuasiSymMetric`, `QuasiSymProof` | proof of `ERSMS` |
| `Periodic`, `PeriodicSphere`, `Wandering` | proof of `SullivanG` |
| `ExampleFlip` | Example 6.6, the flip of one piece |
| `JuliaSet` | the boundary of the basin of `∞` is the Julia set (`julia_eq`) |
| `Discharge`, `Unconditional`, `BlocksMoreFull` | **the theorems without hypotheses from the literature** |
| `PolyCoding`, `PolyGlue`, `PolyMain`, `PolyTurning`, `PolyQS` | Theorem 8.7 |
