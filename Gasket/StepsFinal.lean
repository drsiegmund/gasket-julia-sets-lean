import Gasket.StepsMore
import Gasket.PolyTurning
import Gasket.BlocksPoly
import Gasket.Rigidity
import Gasket.StepsJordan
import Gasket.General
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
open Complex ComplexConjugate Function Set Filter Topology
open Gasket Gasket.GasketSystem
open OnePoint hiding some
/-! Further steps of the reasons in Sections 2, 4, 6, 7 and 8 of the article. -/
namespace Gasket.StepsFinal

theorem edges_inj {J : Type*} {N n m : ℕ} (hN : 3 ≤ N) (S : GasketSystem J N n m) {i j : ZMod N}
    (h : ({S.c i, S.c (i + 1)} : Set J) = {S.c j, S.c (j + 1)}) : i = j := by
  apply StepsJordan.oneedge_5 hN
  have := congrArg (fun A => S.c ⁻¹' A) h
  simpa [← image_pair, preimage_image_eq _ S.c_inj] using this

theorem edge_crit {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m) (j : ZMod N) :
    (range (A.g j) ∩ range A.δ) ∩ range A.c = {A.c j, A.c (j + 1)} := by
  rw [A.arc_τ]
  ext x; constructor
  · rintro ⟨⟨s, ⟨h0, h1⟩, rfl⟩, hc⟩
    rcases h0.eq_or_lt with rfl | h0
    · exact Or.inl (A.δ_start j)
    rcases h1.eq_or_lt with rfl | h1
    · exact Or.inr (A.δ_end j)
    exact absurd hc (A.arc_δ_not_crit ⟨h0, h1⟩)
  · have hp : (0:ℝ) ≤ 1 / N := by positivity
    rintro (rfl | rfl)
    · exact ⟨⟨0, ⟨le_rfl, hp⟩, A.δ_start j⟩, ⟨_, rfl⟩⟩
    · exact ⟨⟨1 / N, ⟨hp, le_rfl⟩, A.δ_end j⟩, ⟨_, rfl⟩⟩

section
variable {n : ℕ} {a : ℝ} {lam : ℂ}
theorem example_6_6_block7_exchange (hL : lam = lamA a n) (hlam : lam ≠ 0) (hn : 2 ≤ n) (he : Even n) (ha : 0 < a) [NeZero (n + n)] (I : Input lam n n)
    (P : I.PlaneInput hlam hn (by omega)) (Z : I.Shrink hlam hn (by omega)) (ι : Julia lam n n ≃ₜ Julia lam n n) (hι : ∀ x : Julia lam n n, ((ι x : Julia lam n n) : Sph) = inversion a ha x) (j : ZMod (n + n)) :
    ι '' (range ((I.sys hlam hn (by omega)).g j) ∩ (I.sys hlam hn (by omega)).τ) = range ((I.sys hlam hn (by omega)).g j) ∩ (I.sys hlam hn (by omega)).β ∧
    ι '' (range ((I.sys hlam hn (by omega)).g j) ∩ (I.sys hlam hn (by omega)).β) = range ((I.sys hlam hn (by omega)).g j) ∩ (I.sys hlam hn (by omega)).τ := by
  have hp : ι '' range ((I.sys hlam hn (by omega)).g j) = range ((I.sys hlam hn (by omega)).g j) := by
    obtain ⟨_, κ, _, h1, h2⟩ := StepsMore.example_6_6_block7 hL hlam hn he ha I P
    have e : κ = ι := Homeomorph.ext fun x => Subtype.ext ((h1 x).trans (hι x).symm)
    rw [← e]; exact (h2 j).1
  obtain ⟨-, -, -, -, -, ι₀, h3, h4, h5, -⟩ := BlocksFlip.data hL hlam hn he ha I P.cont Z
  obtain rfl : ι₀ = ι := funext fun x => Subtype.ext ((h3 x).trans (hι x).symm)
  have h6 : ∀ x, ι x ∈ (I.sys hlam hn (by omega)).τ ↔ x ∈ (I.sys hlam hn (by omega)).β := fun x => by rw [← h5, h4 x]
  refine ⟨?_, ?_⟩
  · rw [image_inter ι.injective, hp]; congr 1; ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (h5 y).2 hy
    · exact fun hx => ⟨ι x, (h6 x).2 hx, h4 x⟩
  · rw [image_inter ι.injective, hp]; congr 1; ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (h6 y).2 hy
    · exact fun hx => ⟨ι x, (h5 x).2 hx, h4 x⟩
end

section
variable {lam mu : ℂ} {n m : ℕ} [NeZero (n + m)] {Φ Φ' X X' : ℂ → Sph} {b b' : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ}
theorem begin_homeo' (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hlam : lam ≠ 0) (D : HolCoord lam n m Φ) (T : Sectors lam n m Φ b θ₀) (C : TCoord lam n m Φ b θ₀ X)
  (hmu : mu ≠ 0) (D' : HolCoord mu n m Φ') (T' : Sectors mu n m Φ' b' θ₀) (C' : TCoord mu n m Φ' b' θ₀ X') :
  ∃ ψ : ↥(closure (Bas lam n m) ∪ closure (Trap lam n m)) ≃ₜ ↥(closure (Bas mu n m) ∪ closure (Trap mu n m)),
   (∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ h, (ψ ⟨Φ u, h⟩ : Sph) = Φ' u) ∧ ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ h, (ψ ⟨X u, h⟩ : Sph) = X' u := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := StepsMore.begin_homeo hn hm hS hlam D T C hmu D' T' C'
  have : CompactSpace ↥(closure (Bas lam n m) ∪ closure (Trap lam n m)) := isCompact_iff_compactSpace.1 (isClosed_closure.union isClosed_closure).isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := h2.equiv ψ) ((continuousOn_iff_continuous_restrict.1 h1).subtype_mk _), fun u hu _ => h3 u hu, fun u hu _ => h4 u hu⟩

theorem sphere_cover {Φ : ℂ → Sph} (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (D : DiscCoord lam n m Φ) (T : Sectors lam n m Φ b θ₀) (k : ℕ) :
   (univ : Set Sph) = ((Rhat lam n m)^[k] ⁻¹' (closure (Bas lam n m) ∪ closure (Trap lam n m))) ∪ ⋃ w ∈ {w : List (ZMod (n + m)) | w.length = k}, cell lam n m b w := by
  refine (eq_univ_of_forall fun x => ?_).symm
  by_cases hy : ∃ i ≤ k, (Rhat lam n m)^[i] x ∈ Bas lam n m
  · obtain ⟨i, hi, h3⟩ := hy
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have : ∀ d, (Rhat lam n m)^[i + d] x ∈ Bas lam n m := fun d => by
      induction d with
      | zero => exact h3
      | succ d ih => rw [← add_assoc, iterate_succ_apply']; exact (show _ ∈ Rhat lam n m ⁻¹' Bas lam n m by rw [preimage_Bas hlam hn hm]; exact Or.inl ih)
    exact Or.inl (Or.inl (subset_closure (this d)))
  · push Not at hy
    obtain ⟨w, hwl, h3⟩ := T.BrS_surj D hlam hn hm k (x := x) hy
    exact Or.inr (mem_iUnion₂.2 ⟨w, hwl, ⟨_, by exact hy k le_rfl, h3⟩⟩)
end

theorem gyz_rotation {n : ℕ} (hn : 2 ≤ n) {ψ : UnitAddCircle → UnitAddCircle} {φ : ℝ → ℝ} (hφ : StrictMono φ) (hc : Continuous φ)
    (hl : ∀ x : ℝ, ((φ x : ℝ) : UnitAddCircle) = ψ x) (h1 : ∀ x, φ (x + 1) = φ x + 1) (hψ : ∀ θ, ψ (n • θ) = n • ψ θ) :
    ∃ s : UnitAddCircle, (n - 1) • s = 0 ∧ ∀ θ, ψ θ = θ + s := by
  have hs : n • ψ 0 = ψ 0 := by rw [← hψ, smul_zero]
  have hs' : (n - 1) • ψ 0 = 0 := by
    have : ((n - 1) + 1) • ψ 0 = ψ 0 := by rw [Nat.sub_add_cancel (by omega)]; exact hs
    rwa [add_smul, one_smul, add_eq_right] at this
  have hz : ∀ r : ℝ, (r : UnitAddCircle) = 0 ↔ ∃ l : ℤ, r = l := fun r => by
    rw [AddCircle.coe_eq_zero_iff]; simp [eq_comm]
  have hk : ∀ (k : ℕ) θ, (n ^ k) • (ψ θ - ψ 0) = ψ ((n ^ k) • θ) - ψ 0 := fun k θ => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, smul_sub, ← hψ, hs, mul_smul]
  have hq : ∀ x, ((φ x - φ 0 : ℝ) : UnitAddCircle) = ψ x - ψ 0 := fun x => by rw [AddCircle.coe_sub, hl, hl]; simp
  have hp1 : ∀ (l : ℤ) x, φ (x + l) = φ x + l := fun l x => by
    induction l with
    | zero => simp
    | succ i ih => push_cast at ih ⊢; rw [← add_assoc, h1, ih, add_assoc]
    | pred i ih => push_cast at ih ⊢; have := h1 (x + (-i - 1)); rw [show x + (-(i:ℝ) - 1) + 1 = x + -i by ring, ih] at this; linarith
  have hφ' : StrictMono fun x => φ x - φ 0 := fun x y h => sub_lt_sub_right (hφ h) _
  have hint : ∀ (k : ℕ) (x : ℝ), (∃ l : ℤ, ((n ^ k : ℕ) : ℝ) * (φ x - φ 0) = l) ↔ ∃ l : ℤ, ((n ^ k : ℕ) : ℝ) * x = l := fun k x => by
    rw [← hz, ← nsmul_eq_mul, AddCircle.coe_nsmul, hq, hk, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← hq, hz]
    constructor
    · rintro ⟨l, h⟩
      refine ⟨l, hφ.injective ?_⟩
      have := hp1 l 0; rw [zero_add] at this; rw [this]; linarith
    · rintro ⟨l, h⟩
      exact ⟨l, by rw [h]; have := hp1 l 0; rw [zero_add] at this; rw [this]; ring⟩
  have hsurj : Surjective φ := by
    refine hc.surjective (Filter.tendsto_atTop_atTop.2 fun b => ?_) (Filter.tendsto_atBot_atBot.2 fun b => ?_)
    · refine ⟨⌈b - φ 0⌉, fun x hx => ?_⟩
      have h2 := hp1 ⌈b - φ 0⌉ 0; rw [zero_add] at h2
      have := hφ.monotone hx; have := Int.le_ceil (b - φ 0); linarith
    · refine ⟨⌊b - φ 0⌋, fun x hx => ?_⟩
      have h2 := hp1 ⌊b - φ 0⌋ 0; rw [zero_add] at h2
      have := hφ.monotone hx; have := Int.floor_le (b - φ 0); linarith
  have key : ∀ x, φ x - φ 0 = x := StepsModel.gyz_dense hn (hc.sub continuous_const) fun k l => by
    have hM : 0 < n ^ k := pow_pos (by omega) k
    have hM' : ((n ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    refine StepsModel.gyz_fix hM hφ' (sub_self _) (fun l => ?_) (fun l => ?_) l
    · obtain ⟨i, hi⟩ := (hint k (l / (n ^ k : ℕ))).2 ⟨l, by field_simp⟩
      exact ⟨i, by rw [eq_div_iff hM', mul_comm]; exact hi⟩
    · obtain ⟨x, hx⟩ := hsurj (l / (n ^ k : ℕ) + φ 0)
      obtain ⟨i, hi⟩ := (hint k x).1 ⟨l, by rw [hx]; field_simp; ring⟩
      refine ⟨i, ?_⟩
      have : x = i / (n ^ k : ℕ) := by rw [eq_div_iff hM', mul_comm]; exact hi
      beta_reduce; rw [← this, hx]; ring
  refine ⟨ψ 0, hs', fun θ => ?_⟩
  induction θ using QuotientAddGroup.induction_on with
  | H x => have := hq x; rw [key] at this; exact (eq_add_of_sub_eq this.symm)

theorem gyz_kappa {lam mu : ℂ} {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ')
    (H : Sph ≃ₜ Sph) (hH : ∀ x, H (Rhat lam n m x) = Rhat mu n m (H x)) (hC : H '' ((↑) '' Crit lam n m) = (↑) '' Crit mu n m)
    {s : UnitAddCircle} (hs : (n - 1) • s = 0) (h : ∀ θ, H (gam Φ θ : Sph) = (gam Φ' (θ + s) : Sph)) {k} (hk : ∃ θ, gam Φ θ ∈ Crit lam n m ∧ k = ((n + m) * (n - 1)) • θ) :
    IsKap mu n m k := by
  obtain ⟨θ, h1, rfl⟩ := hk
  refine ⟨Φ', θ + s, D', ?_, (StepsModel.kappa_shift (n + m) n hs).symm⟩
  have h2 : H (gam Φ θ : Sph) ∈ ((↑) '' Crit mu n m : Set Sph) := hC ▸ ⟨_, ⟨_, h1, rfl⟩, rfl⟩
  rw [h] at h2; obtain ⟨z, hz, e⟩ := h2
  rwa [← coe_injective e]

theorem frontier_ne_infty {U : Set Sph} (hU : IsOpen U) (h : ∞ ∈ U) {x} (hx : x ∈ frontier U) : x ≠ ∞ := by
  rintro rfl; rw [hU.frontier_eq] at hx; exact hx.2 h

theorem two_le_of_ne_Trap {lam : ℂ} {n m j : ℕ} {U : Set Sph} (hU : U ≠ Trap lam n m) (hj : 1 ≤ j) (h : (Rhat lam n m)^[j - 1] '' U = Trap lam n m) : 2 ≤ j := by
  by_contra hc; obtain rfl : j = 1 := by omega
  exact hU (by simpa using h)

theorem crit_not_mem_comp {lam : ℂ} {n m : ℕ} (hJ : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m) {U : Set Sph} (hU : U ∈ Comps (Julia lam n m))
    {c : ℂ} (hc : c ∈ Crit lam n m) : (c : Sph) ∉ U := by
  obtain ⟨x, -, rfl⟩ := hU
  exact fun h => connectedComponentIn_subset _ _ h (hJ c hc)

theorem PN_symm {N : ℕ} [NeZero N] (hN : 3 ≤ N) (c : ZMod N) :
    (fun z => vx c * z) '' PN N = PN N ∧ (fun z => vx c * conj z) '' PN N = PN N := by
  obtain ⟨-, -, -, h4, h5, -⟩ := Gasket.BlocksPoly.lemma_8_8_block1 (N := N) hN
  have r : (fun z => vx c * z) '' PN N = PN N := by
    ext z; constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨_, h4 c s⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨fun k => s k - c, rfl⟩, by beta_reduce; rw [← h4]; simp⟩
  have q : conj '' PN N = PN N := by
    ext z; constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨_, h5 s⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨fun k => -s k, rfl⟩, by rw [← h5]; simp⟩
  refine ⟨r, ?_⟩
  rw [← image_image (fun z => vx c * z) conj, q, r]



/-- Block "`S̄_j` meets `τ` in `e_j`": a connected set which avoids the common points of finitely many closed sets lies in one of them. -/
theorem one_piece {X ι : Type*} [TopologicalSpace X] [Finite ι] {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) {K : Set X} (hK : IsPreconnected K)
    (hne : K.Nonempty) (hKF : K ⊆ ⋃ i, F i) (hd : ∀ i j, i ≠ j → Disjoint K (F i ∩ F j)) : ∃ i, K ⊆ F i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hKF hx)
  refine ⟨i, fun y hy => ?_⟩
  by_contra hyi
  have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, F j) := (Set.toFinite _).isClosed_biUnion fun j _ => hF j
  obtain ⟨z, hzK, hz1, hz2⟩ := isPreconnected_closed_iff.1 hK (F i) (⋃ j ∈ {j | j ≠ i}, F j) (hF i) hcl
    (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hKF hz)
      by_cases h : j = i
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)) ⟨x, hx, hi⟩
    (by obtain ⟨j, hj⟩ := mem_iUnion.1 (hKF hy)
        exact ⟨y, hy, mem_iUnion₂.2 ⟨j, fun h => hyi (h ▸ hj), hj⟩⟩)
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz2
  exact disjoint_left.1 (hd i j (Ne.symm hj)) hzK ⟨hz1, hzj⟩

theorem int_const {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, ∃ l : ℤ, f x = l) (x y : ℝ) : f x = f y := by
  choose g hg using h
  have hgc : Continuous g := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    exact hf.congr hg
  rw [hg, hg, PreconnectedSpace.constant inferInstance hgc]

theorem coe_eq {x y : ℝ} (h : (x : UnitAddCircle) = y) : ∃ l : ℤ, x - y = l := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨l, hl⟩ := h
  exact ⟨l, by rw [← hl]; simp⟩

theorem lift_cont (ψ : C(UnitAddCircle, UnitAddCircle)) : ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ x : ℝ, ((φ x : ℝ) : UnitAddCircle) = ψ x := by
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (ψ ((0 : ℝ) : UnitAddCircle))
  obtain ⟨F, ⟨-, h⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    (ψ.comp ⟨((↑) : ℝ → UnitAddCircle), continuous_quotient_mk'⟩) 0 e he
  exact ⟨F, F.continuous, fun x => congrFun h x⟩

/-- A homeomorphism of the circle has a lift which is strictly increasing or strictly decreasing. -/
theorem circle_lift (ψ : UnitAddCircle ≃ₜ UnitAddCircle) : ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ x : ℝ, ((φ x : ℝ) : UnitAddCircle) = ψ x) ∧
    ((StrictMono φ ∧ ∀ x, φ (x + 1) = φ x + 1) ∨ StrictAnti φ) := by
  obtain ⟨φ, hc, hφ⟩ := lift_cont ⟨ψ, ψ.continuous⟩
  obtain ⟨χ, hc', hχ⟩ := lift_cont ⟨ψ.symm, ψ.symm.continuous⟩
  simp only [ContinuousMap.coe_mk] at hφ hχ
  have e1 : ∀ x y, χ (φ x) - x = χ (φ y) - y := int_const ((hc'.comp hc).sub continuous_id) fun x => coe_eq (by
    change ((χ (φ x) : ℝ) : UnitAddCircle) = x
    rw [hχ, hφ, ψ.symm_apply_apply])
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
  have e2 : ∀ x y, φ (x + 1) - φ x = φ (y + 1) - φ y := int_const (by fun_prop) fun x => coe_eq (by
    rw [hφ, hφ, AddCircle.coe_add, h1, add_zero])
  have e3 : ∀ x y, χ (x + 1) - χ x = χ (y + 1) - χ y := int_const (by fun_prop) fun x => coe_eq (by
    rw [hχ, hχ, AddCircle.coe_add, h1, add_zero])
  have hinj : Injective φ := fun x y h => by have := e1 x y; rw [h] at this; linarith
  refine ⟨φ, hc, hφ, (hc.strictMono_of_inj hinj).imp (fun hm => ⟨hm, fun x => ?_⟩) id⟩
  obtain ⟨d, hd⟩ : ∃ l : ℤ, φ (0 + 1) - φ 0 = l := coe_eq (by rw [hφ, hφ, AddCircle.coe_add, h1, add_zero])
  obtain ⟨d', hd'⟩ : ∃ l : ℤ, χ (0 + 1) - χ 0 = l := coe_eq (by rw [hχ, hχ, AddCircle.coe_add, h1, add_zero])
  have hs : ∀ (l : ℤ) y, χ (y + l) = χ y + l * d' := fun l y => by
    induction l with
    | zero => simp
    | succ i ih => push_cast at ih ⊢; have := e3 (y + i) 0; rw [hd', ih] at this; rw [← add_assoc]; linarith
    | pred i ih =>
      push_cast at ih ⊢; have := e3 (y + (-i - 1)) 0; rw [hd', show y + (-(i : ℝ) - 1) + 1 = y + -i by ring, ih] at this; linarith
  have h4 : ((d * d' : ℤ) : ℝ) = 1 := by
    have a := e1 (0 + 1) 0
    rw [show φ (0 + 1) = φ 0 + d by linarith, hs] at a; push_cast; linarith
  have h5 : d * d' = 1 := by exact_mod_cast h4
  have h6 : (0 : ℝ) < d := by rw [← hd]; exact sub_pos.2 (hm (by norm_num))
  have h7 : d = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h5 with h | h
    · exact h
    · rw [h] at h6; norm_num at h6
  have := e2 x 0; rw [hd, h7] at this; push_cast at this; linarith

/-- The paragraph on the theorem of Gao, Yang and Zeng: a homeomorphism of the circle which commutes with `θ ↦ nθ` and keeps the orientation
is a rotation by a multiple of `1/(n-1)`. -/
theorem gyz_circle {n : ℕ} (hn : 2 ≤ n) (ψ : UnitAddCircle ≃ₜ UnitAddCircle) (hψ : ∀ θ, ψ (n • θ) = n • ψ θ) :
    (∃ s : UnitAddCircle, (n - 1) • s = 0 ∧ ∀ θ, ψ θ = θ + s) ∨
      ∃ φ : ℝ → ℝ, StrictAnti φ ∧ ∀ x : ℝ, ((φ x : ℝ) : UnitAddCircle) = ψ x := by
  obtain ⟨φ, hc, hl, h | h⟩ := circle_lift ψ
  · exact Or.inl (gyz_rotation hn h.1 hc hl h.2 hψ)
  · exact Or.inr ⟨φ, h, hl⟩

/-- The conjugacy induces a homeomorphism of the circle which commutes with `θ ↦ nθ`. -/
theorem induced {lam mu : ℂ} {n m : ℕ} (hS : Schoenflies) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ Φ' : ℂ → Sph}
    (D : DiscCoord lam n m Φ) (D' : DiscCoord mu n m Φ') (H : Sph ≃ₜ Sph)
    (hH : ∀ x ∈ frontier (Bas lam n m), H (Rhat lam n m x) = Rhat mu n m (H x)) (hB : H '' frontier (Bas lam n m) = frontier (Bas mu n m)) :
    ∃ ψ : UnitAddCircle ≃ₜ UnitAddCircle, (∀ θ, H (gam Φ θ : Sph) = (gam Φ' (ψ θ) : Sph)) ∧ ∀ θ, ψ (n • θ) = n • ψ θ := by
  have r := D.range_gam hlam hn hm
  have r' := D'.range_gam hmu hn hm
  have c : Continuous fun θ => (gam Φ θ : Sph) := continuous_coe.comp (D.gam_cont hlam hn hm)
  have c' : Continuous fun θ => (gam Φ' θ : Sph) := continuous_coe.comp (D'.gam_cont hmu hn hm)
  have i : Injective fun θ => (gam Φ θ : Sph) := coe_injective.comp (D.gam_inj hlam hn hm hS)
  have i' : Injective fun θ => (gam Φ' θ : Sph) := coe_injective.comp (D'.gam_inj hmu hn hm hS)
  have f1 : ∀ θ, ∃ t, (gam Φ' t : Sph) = H (gam Φ θ) := fun θ => by
    have : H (gam Φ θ) ∈ frontier (Bas mu n m) := hB ▸ ⟨_, r ▸ ⟨θ, rfl⟩, rfl⟩
    rw [← r'] at this; exact this
  have f2 : ∀ t, ∃ θ, (gam Φ θ : Sph) = H.symm (gam Φ' t) := fun t => by
    have : (gam Φ' t : Sph) ∈ H '' frontier (Bas lam n m) := hB ▸ r' ▸ ⟨t, rfl⟩
    obtain ⟨x, hx, e⟩ := this
    rw [← e, H.symm_apply_apply]; rw [← r] at hx; exact hx
  choose p hp using f1
  choose q hq using f2
  have pc : Continuous p := by
    rw [(c'.isClosedEmbedding i').isInducing.continuous_iff]
    exact (H.continuous.comp c).congr fun θ => (hp θ).symm
  have qc : Continuous q := by
    rw [(c.isClosedEmbedding i).isInducing.continuous_iff]
    exact (H.symm.continuous.comp c').congr fun θ => (hq θ).symm
  refine ⟨⟨⟨p, q, fun θ => i ?_, fun t => i' ?_⟩, pc, qc⟩, fun θ => (hp θ).symm, fun θ => i' ?_⟩
  · beta_reduce; rw [hq, hp, H.symm_apply_apply]
  · beta_reduce; rw [hp, hq, H.apply_symm_apply]
  · change (gam Φ' (p (n • θ)) : Sph) = gam Φ' (n • p θ)
    rw [hp, ← D.R_gam hlam hn hm, ← D'.R_gam hmu hn hm, ← Rhat_coe (D.gam_ne hlam hn hm _), ← Rhat_coe (D'.gam_ne hmu hn hm _), hp,
      hH _ (r ▸ ⟨θ, rfl⟩)]

/-- The whole paragraph: an orientation preserving conjugacy gives the same `κ`. -/
theorem gyz_all {lam mu : ℂ} {n m : ℕ} (hS : Schoenflies) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ Φ' : ℂ → Sph}
    (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') (H : Sph ≃ₜ Sph) (hH : ∀ x, H (Rhat lam n m x) = Rhat mu n m (H x))
    (hB : H '' frontier (Bas lam n m) = frontier (Bas mu n m)) (hC : H '' ((↑) '' Crit lam n m) = (↑) '' Crit mu n m)
    {k} (hk : ∃ θ, gam Φ θ ∈ Crit lam n m ∧ k = ((n + m) * (n - 1)) • θ) :
    IsKap mu n m k ∨ ∃ (ψ : UnitAddCircle ≃ₜ UnitAddCircle) (φ : ℝ → ℝ), (∀ θ, H (gam Φ θ : Sph) = (gam Φ' (ψ θ) : Sph)) ∧ StrictAnti φ ∧
      ∀ x : ℝ, ((φ x : ℝ) : UnitAddCircle) = ψ x := by
  obtain ⟨ψ, h1, h2⟩ := induced hS hlam hmu hn hm D.toDiscCoord D'.toDiscCoord H (fun x _ => hH x) hB
  rcases gyz_circle hn ψ h2 with ⟨s, hs, h⟩ | ⟨φ, h3, h4⟩
  · exact Or.inl (gyz_kappa hn hm D D' H hH hC hs (fun θ => by rw [h1, h]) hk)
  · exact Or.inr ⟨ψ, φ, h1, h3, h4⟩

/-- Block "The coordinate of `B`", uniqueness in the way of the text: the turned coordinate is normalised too, so it is the same. In the variable `1/z`. -/
theorem coord_turn {n m : ℕ} {lam : ℂ} (hn : 2 ≤ n) {f : ℂ → ℂ} (h1 : DifferentiableOn ℂ f (Metric.ball 0 1)) (h2 : InjOn f (Metric.ball 0 1)) (h0 : f 0 = 0)
    (hlim : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1)) (himg : (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m) {ω : ℂ} (hω : ω ^ (n + m) = 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ω * f (ω⁻¹ * z) = f z := by
  have hN : n + m ≠ 0 := by omega
  have hw0 : ω ≠ 0 := by rintro rfl; rw [zero_pow hN] at hω; exact zero_ne_one hω
  have hw1 : ‖ω⁻¹‖ = 1 := by rw [norm_inv, norm_eq_one_of_pow_eq_one hω hN, inv_one]
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω⁻¹ * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, hw1, one_mul]; exact mem_ball_zero_iff.1 hz
  have hb' : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, norm_eq_one_of_pow_eq_one hω hN, one_mul]; exact mem_ball_zero_iff.1 hz
  have ht : Tendsto (fun z : ℂ => ω⁻¹ * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using mul_ne_zero (inv_ne_zero hw0) hz⟩
    have : Tendsto (fun z : ℂ => ω⁻¹ * z) (𝓝 0) (𝓝 (ω⁻¹ * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have hrot : ∀ x : ℂ, rcp ((ω * x : ℂ) : Sph) = rotH ω⁻¹ (inv_ne_zero hw0) (rcp (x : Sph)) := fun x => by
    rw [rotH_apply]
    by_cases hx : x = 0
    · subst hx; rw [mul_zero, rcp_zero]; rfl
    · rw [rcp_coe (mul_ne_zero hw0 hx), rcp_coe hx, rot_coe, mul_inv]
  have him : (fun z => ω * f (ω⁻¹ * z)) '' Metric.ball 0 1 = f '' Metric.ball 0 1 := by
    have hinv : Injective fun x : ℂ => rcp (x : Sph) := fun a b h => coe_injective (rcp.injective h)
    apply hinv.image_injective
    rw [image_image, image_image]
    have e : (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m := himg
    rw [e]
    rw [← rotH_Bas (lam := lam) (m := m) hn (inv_ne_zero hw0) (by rw [inv_pow, hω, inv_one]), ← himg, image_image]
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, hb z hz, (hrot _).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, hb' z hz, by beta_reduce; rw [hrot, inv_mul_cancel_left₀ hw0]⟩
  exact Gasket.normalised_unique (((h1.comp (by fun_prop) hb)).const_mul ω)
    (fun x hx y hy h => mul_left_cancel₀ (inv_ne_zero hw0) (h2 (hb x hx) (hb y hy) (mul_left_cancel₀ hw0 h))) (by simp [h0])
    ((hlim.comp ht).congr' (by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      simp only [Function.comp]; field_simp)) h1 h2 h0 hlim him

/-- The `2N` symmetries of the `N`-gon are different. -/
theorem PN_card {N : ℕ} [NeZero N] (hN : 3 ≤ N) (c d : ZMod N) :
    ((∀ z ∈ PN N, vx c * z = vx d * z) → c = d) ∧ ((∀ z ∈ PN N, vx c * conj z = vx d * conj z) → c = d) ∧
      ¬ ∀ z ∈ PN N, vx c * z = vx d * conj z := by
  obtain ⟨-, -, h3, -⟩ := Gasket.BlocksPoly.lemma_8_8_block1 (N := N) hN
  have hv : ∀ l : ZMod N, vx l ∈ PN N := fun l => ⟨_, h3 l⟩
  have h0 := hv 0
  rw [vx_zero] at h0
  refine ⟨fun h => vx_injective (by simpa using h 1 h0), fun h => vx_injective (by simpa using h 1 h0), fun h => ?_⟩
  obtain rfl : c = d := vx_injective (by simpa using h 1 h0)
  have h1 := h _ (hv 1)
  rw [conj_vx] at h1
  have h2 : (1 : ZMod N) = -1 := vx_injective (mul_left_cancel₀ (vx_ne_zero c) h1)
  have h4 : ((2 : ℕ) : ZMod N) = 0 := by push_cast; rw [← one_add_one_eq_two]; nth_rw 2 [h2]; exact add_neg_cancel 1
  exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h4)) (by omega)
end Gasket.StepsFinal
