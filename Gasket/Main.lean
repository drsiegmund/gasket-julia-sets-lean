import Gasket.Concrete

/-!
# The theorems for the maps `R_{λ,n,m}`

`I : Input lam n m` is the list of assumed statements (see `Gasket/Concrete.lean`); `PlaneInput I` adds the statements needed in
Section 6. `I.sys` is the resulting system on the Julia set.
-/

namespace Gasket

open Complex Function Set Filter Topology GasketSystem
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

namespace Input

variable (I : Input lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)

/-- The combinatorial system on the actual Julia set. -/
noncomputable def sys [NeZero (n + m)] : GasketSystem (Julia lam n m) (n + m) n m :=
  (I.toAngleData hlam hn hm).toSystem

/-! The data of `sys` are the actual ones. -/

theorem sys_R [NeZero (n + m)] (x : Julia lam n m) : ((I.sys hlam hn hm).R x : Sph) = Rhat lam n m x := rfl

theorem sys_β [NeZero (n + m)] (x : Julia lam n m) : x ∈ (I.sys hlam hn hm).β ↔ (x : Sph) ∈ frontier (Bas lam n m) := by
  rw [← I.range_γ]; constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, h⟩; exact ⟨y, Subtype.ext h⟩

theorem sys_g_continuous [NeZero (n + m)] (hcont : ∀ j, ContinuousOn (I.g j) (Julia lam n m)) (j : ZMod (n + m)) :
    Continuous ((I.sys hlam hn hm).g j) :=
  Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 (hcont j)) _

theorem sys_τ [NeZero (n + m)] (x : Julia lam n m) : x ∈ (I.sys hlam hn hm).τ ↔ (x : Sph) ∈ frontier (Trap lam n m) := by
  rw [← I.range_δ]; constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, h⟩; exact ⟨y, Subtype.ext h⟩

theorem sys_crit [NeZero (n + m)] (x : Julia lam n m) :
    x ∈ range (I.sys hlam hn hm).c ↔ ∃ z ∈ Crit lam n m, (x : Sph) = (z : Sph) := by
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨_, (I.crit_eq hn).2 ⟨j, rfl⟩, rfl⟩
  · rintro ⟨z, hz, h⟩
    obtain ⟨j, rfl⟩ := (I.crit_eq hn).1 hz
    exact ⟨j, Subtype.ext h.symm⟩

/-- **Theorem B** for `R_{λ,n,m}` (given `I`). For a word `w` and a letter `l` the curve `A = ∂U_{wl}` has `n+m` corners, exactly
`m` of them lie on `τ^{|w|}`, all in the interior of the edge `G_w(e_l)` of the parent, the other `n` in the interior of the arc `G_w(a_l)`, and `A` meets
`R^{-(|w|+1)}(β)` exactly in its corners. -/
theorem theoremB [NeZero (n + m)] (w : List (ZMod (n + m))) (l : ZMod (n + m)) :
    let S := I.sys hlam hn hm
    (S.K (w ++ [l])).ncard = n + m ∧
    (S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ}).ncard = m ∧
    S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ} ⊆ S.G w '' ((S.τ ∩ range (S.g l)) \ range S.c) ∧
    (S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ}).ncard = n ∧
    S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ} ⊆ S.G w '' ((S.β ∩ range (S.g l)) \ range S.c) ∧
    S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ} ⊆ {x | x ∈ S.β ∨ ∃ i < w.length, S.R^[i] x ∈ S.τ} ∧
    S.G (w ++ [l]) '' S.τ ∩ {x | x ∈ S.β ∨ ∃ i < (w ++ [l]).length, S.R^[i] x ∈ S.τ} = S.K (w ++ [l]) := by
  intro S
  exact ⟨S.ncard_K _, (S.theoremB_b w l).1, fun x hx => S.corners_interior w l hx.1 ((S.theoremB_b w l).2 hx),
    (S.theoremB_c w l).1, fun x hx => S.corners_interior w l hx.1 ((S.theoremB_c w l).2.1 hx),
    (S.theoremB_c w l).2.2, S.theoremB_d _⟩

/-- **Theorem C(b)-(d)** for `R_{λ,n,m}` (given `I`). -/
theorem theoremC [NeZero (n + m)] :
    let S := I.sys hlam hn hm
    (∀ (E : Comp (n + m)) w, dep E ≤ w.length → S.bd E ∩ S.bd (some w) ⊆ S.K w) ∧
    (∀ E E' : Comp (n + m), E ≠ E' → dep E = dep E' → S.bd E ∩ S.bd E' = ∅) ∧
    (∀ E₁ E₂ E₃ : Comp (n + m), E₁ ≠ E₂ → E₁ ≠ E₃ → E₂ ≠ E₃ → S.bd E₁ ∩ S.bd E₂ ∩ S.bd E₃ = ∅) ∧
    (∀ x, (∃ E E' : Comp (n + m), E ≠ E' ∧ x ∈ S.bd E ∧ x ∈ S.bd E') ↔ ∃ k, S.R^[k] x ∈ range S.c) ∧
    S.cn none (some []) = n + m ∧
    (∀ w l, S.cn (some w) (some (w ++ [l])) = m) ∧
    (∀ E E' : Comp (n + m), E ≠ E' → ¬(E = none ∧ E' = some []) → ¬(E = some [] ∧ E' = none) →
      S.cn E E' ≤ max n m ∧ max n m < n + m) := by
  intro S
  refine ⟨fun E w h => S.contacts_corners h, fun E E' h h' => S.contacts_equal h h', ?_, S.double_point_iff, S.cn_B_T,
    S.cn_parent, fun E E' h h1 h2 => ⟨S.cn_le h h1 h2, S.max_lt_N⟩⟩
  intro E₁ E₂ E₃ h12 h13 h23
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨⟨h1, h2⟩, h3⟩
  exact S.no_three h12 h13 h23 h1 h2 h3

/-- The further assumed input for Section 6. -/
structure PlaneInput [NeZero (n + m)] : Prop where
  /-- Lemma 5.1: `J` is connected -/
  conn : IsPreconnected (Julia lam n m)
  /-- Proposition 4.2(b): the inverse branches are continuous -/
  cont : ∀ j, ContinuousOn (I.g j) (Julia lam n m)
  /-- Proposition 6.2(b) for two points (from the Jordan curve theorem) -/
  cut : ∀ x y : Julia lam n m, x ≠ y → (CutPair x y ↔ ∃ E E' : Comp (n + m), E ≠ E' ∧
    x ∈ (I.sys hlam hn hm).bd E ∧ y ∈ (I.sys hlam hn hm).bd E ∧
    x ∈ (I.sys hlam hn hm).bd E' ∧ y ∈ (I.sys hlam hn hm).bd E')

theorem plane [NeZero (n + m)] (P : I.PlaneInput hlam hn hm) : (I.sys hlam hn hm).Plane where
  hg := fun j => Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 (P.cont j)) _
  hR := Continuous.subtype_mk ((Rhat_continuous hlam (by omega) hm).comp continuous_subtype_val) _
  cut := P.cut

end Input

/-- The further assumed input for Theorem E: Proposition 5.6 (the pieces shrink; proved in the article for MS maps). -/
def Input.Shrink [NeZero (n + m)] (I : Input lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : Prop :=
  ∀ (x : Julia lam n m), ∀ U ∈ 𝓝 x, ∃ k, ∀ w : List (ZMod (n + m)), w.length = k →
    x ∈ range ((I.sys hlam hn hm).G w) → range ((I.sys hlam hn hm).G w) ⊆ U

instance julia_compact : CompactSpace (Julia lam n m) := isCompact_iff_compactSpace.1 isClosed_frontier.isCompact

/-- **Theorem D(a)** for the Julia sets of `R_{λ,n,m}` and `R_{μ,n',m'}` (given the inputs): a homeomorphism maps the free critical
points onto the free critical points, and `{n,m} = {n',m'}`. -/
theorem theoremD_a_main {lam mu : ℂ} {n m n' m' : ℕ} [NeZero (n + m)] [NeZero (n' + m')] (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (I : Input lam n m) (I' : Input mu n' m')
    (P : I.PlaneInput hlam hn hm) (P' : I'.PlaneInput hmu hn' hm') (h : Julia lam n m ≃ₜ Julia mu n' m') :
    (∀ x : Julia lam n m, (∃ z ∈ Crit lam n m, (x : Sph) = (z : Sph)) ↔ ∃ z ∈ Crit mu n' m', (h x : Sph) = (z : Sph)) ∧
      ((n = n' ∧ m = m') ∨ (n = m' ∧ m = n')) := by
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have : PreconnectedSpace (Julia mu n' m') := isPreconnected_iff_preconnectedSpace.1 P'.conn
  obtain ⟨h1, h2⟩ := theoremD_a' _ _ (I.plane hlam hn hm P) (I'.plane hmu hn' hm' P') h
  refine ⟨fun x => ?_, h2⟩
  rw [← I.sys_crit hlam hn hm, ← I'.sys_crit hmu hn' hm']
  change x ∈ range (I.toAngleData hlam hn hm).c ↔ h x ∈ range (I'.toAngleData hmu hn' hm').c
  rw [← h1]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, e⟩ => h.injective e ▸ hy⟩

/-- **Theorem D(b)** for the Julia sets (given the inputs): if `R_{λ,n,m}` has a finite critical orbit (MS map), homeomorphic Julia
sets have the same exponents. -/
theorem theoremD_b_main {lam mu : ℂ} {n m n' m' : ℕ} [NeZero (n + m)] [NeZero (n' + m')] (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (I : Input lam n m) (I' : Input mu n' m')
    (P : I.PlaneInput hlam hn hm) (P' : I'.PlaneInput hmu hn' hm')
    (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite)
    (h : Julia lam n m ≃ₜ Julia mu n' m') : n = n' ∧ m = m' := by
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have : PreconnectedSpace (Julia mu n' m') := isPreconnected_iff_preconnectedSpace.1 P'.conn
  refine theoremD_b' _ _ (I.plane hlam hn hm P) (I'.plane hmu hn' hm' P') ?_ h
  have hit : ∀ (k : ℕ) (x : Julia lam n m), (((I.toAngleData hlam hn hm).R^[k] x : Julia lam n m) : Sph)
      = (Rhat lam n m)^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  have hc := hfin _ ((I.crit_eq hn).2 ⟨0, rfl⟩)
  refine Set.Finite.of_finite_image (f := Subtype.val) (hc.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨k, (hit k ((I.toAngleData hlam hn hm).c 0)).symm⟩

/-- **Theorem D(c)** for `R_{λ,n,m}` and `R_{μ,n',m'}` (given the inputs): a bijection between the Fatou components which
preserves the numbers of contact points forces equal exponents, and for `n ≠ m` it maps `B` to `B'` and `T` to `T'`. -/
theorem theoremD_c_main {lam mu : ℂ} {n m n' m' : ℕ} [NeZero (n + m)] [NeZero (n' + m')] (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (I : Input lam n m) (I' : Input mu n' m')
    (Φ : Comp (n + m) ≃ Comp (n' + m'))
    (hΦ : ∀ E E', (I'.sys hmu hn' hm').cn (Φ E) (Φ E') = (I.sys hlam hn hm).cn E E') :
    (n = n' ∧ m = m') ∧ (n ≠ m → Φ none = none ∧ Φ (Option.some []) = Option.some []) :=
  theoremD_c' _ _ Φ hΦ

/-- The system with the number of letters written as `N`; for the comparison of two maps with `n + m = n' + m'`. -/
noncomputable def Input.sysN {N : ℕ} [NeZero N] (I : Input lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hN : N = n + m) : GasketSystem (Julia lam n m) N n m := by
  subst hN; exact I.sys hlam hn hm

theorem Input.sysN_props [NeZero (n + m)] {N : ℕ} [NeZero N] (I : Input lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hN : N = n + m) (P : I.PlaneInput hlam hn hm) (Z : I.Shrink hlam hn hm) :
    (I.sysN hlam hn hm hN).Plane ∧ Shrinks (I.sysN hlam hn hm hN) := by
  subst hN
  have H := I.plane hlam hn hm P
  exact ⟨H, H.hg, H.hR, Z⟩

/-- **Theorem E** for the Julia sets (given the inputs), for two maps with `N = n + m = n' + m'`. -/
theorem theoremE_main {lam mu : ℂ} {n m n' m' N : ℕ} [NeZero N] [NeZero (n + m)] [NeZero (n' + m')] (hN : N = n + m)
    (hN' : N = n' + m') (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (I : Input lam n m) (I' : Input mu n' m') (P : I.PlaneInput hlam hn hm) (P' : I'.PlaneInput hmu hn' hm')
    (Z : I.Shrink hlam hn hm) (Z' : I'.Shrink hmu hn' hm') {F : Set (Julia lam n m × Julia mu n' m')}
    (hF : F ⊆ (I.sysN hlam hn hm hN).PC ×ˢ (I'.sysN hmu hn' hm' hN').PC) :
    (∃ h : Julia lam n m ≃ₜ Julia mu n' m', ∀ p ∈ F, h p.1 = p.2) ↔
      ∃ 𝒢, Consistent (I.sysN hlam hn hm hN) (I'.sysN hmu hn' hm' hN') 𝒢 ∧ F ∈ 𝒢 := by
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have : PreconnectedSpace (Julia mu n' m') := isPreconnected_iff_preconnectedSpace.1 P'.conn
  obtain ⟨H, hs⟩ := I.sysN_props hlam hn hm hN P Z
  obtain ⟨H', hs'⟩ := I'.sysN_props hmu hn' hm' hN' P' Z'
  exact theoremE H H' hs hs' hF

end Gasket
