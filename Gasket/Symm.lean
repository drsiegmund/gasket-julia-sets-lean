import Gasket.ClassifyShort
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Corollary 7.6, the combinatorial part

A homeomorphism `J → J'` is determined by its action `σ_∅` on the pieces of level one, if `n ≠ m` or `κ ≠ 1/2` (Blocks 1 to 4 of the proof
of Corollary 7.6).
-/

open Function Set

namespace Gasket

set_option linter.unusedSectionVars false

open GasketSystem

variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- the points `⋃ R^{-k}(Crit)` -/
def Pre {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m) : Set J := ⋃ k, {x | S.R^[k] x ∈ range S.c}

section dense

omit [CompactSpace J] [T2Space J] [PreconnectedSpace J] in
/-- The preimages of the critical points are dense, if those of `β` are. -/
theorem dense_Pre {N n m : ℕ} [NeZero N] (A : AngleData J N n m) (hγ : Continuous A.γ) (hg : ∀ j, Continuous (A.toSystem.g j))
    (hd : ∀ x, x ∈ closure (⋃ k, {y | A.toSystem.R^[k] y ∈ A.toSystem.β})) : Dense (Pre A.toSystem) := by
  have hn := A.hn
  have hstep : ∀ j, ∀ x ∈ closure (Pre A.toSystem), A.toSystem.g j x ∈ closure (Pre A.toSystem) := by
    intro j x hx
    refine closure_mono ?_ (image_closure_subset_closure_image (hg j) (mem_image_of_mem _ hx))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨k + 1, by rw [mem_ofPred_eq, iterate_succ_apply, A.toSystem.R_g]; exact hk⟩
  have hRγ : ∀ (k : ℕ) θ, A.toSystem.R^[k] (A.γ θ) = A.γ (n ^ k • θ) := by
    intro k θ
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, pow_succ', mul_nsmul']; exact A.R_γ _
  have hβ : ∀ θ : ℝ, A.γ θ ∈ closure (Pre A.toSystem) := by
    intro θ
    let y : ℕ → ℝ := fun k => (A.θ₀ + ⌊(n : ℝ) ^ k * θ⌋) / (n : ℝ) ^ k
    have hpos : ∀ k : ℕ, (0 : ℝ) < (n : ℝ) ^ k := fun k => by have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                                                              positivity
    have h1 : Filter.Tendsto y Filter.atTop (nhds θ) := by
      have hlim : Filter.Tendsto (fun k : ℕ => (|A.θ₀| + 1) * ((n : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (n : ℝ)⁻¹) (by positivity)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n)))).const_mul (|A.θ₀| + 1)
        simpa using this
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hlim
      have h2 : y k - θ = (A.θ₀ + (⌊(n : ℝ) ^ k * θ⌋ - (n : ℝ) ^ k * θ)) / (n : ℝ) ^ k := by
        simp only [y]; field_simp [(hpos k).ne']; ring
      rw [Real.dist_eq, h2, abs_div, abs_of_pos (hpos k), inv_pow, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (inv_nonneg.2 (hpos k).le)
      rw [abs_le]; constructor
      · linarith [Int.lt_floor_add_one ((n : ℝ) ^ k * θ)]
      · linarith [Int.floor_le ((n : ℝ) ^ k * θ)]
    refine mem_closure_of_tendsto ((hγ.comp continuous_quotient_mk').continuousAt.tendsto.comp h1) (Filter.Eventually.of_forall fun k => ?_)
    refine mem_iUnion.2 ⟨k, ?_⟩
    change A.toSystem.R^[k] (A.γ ((y k : ℝ) : UnitAddCircle)) ∈ range A.toSystem.c
    rw [hRγ, ← AddCircle.coe_nsmul]
    have h3 : n ^ k • y k = A.θ₀ + (⌊(n : ℝ) ^ k * θ⌋ : ℝ) := by
      simp only [y, nsmul_eq_mul, Nat.cast_pow]; field_simp [(hpos k).ne']
    have h4 : (((⌊(n : ℝ) ^ k * θ⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊(n : ℝ) ^ k * θ⌋, by simp⟩
    rw [h3, AddCircle.coe_add, h4, add_zero]
    refine ⟨0, ?_⟩
    change A.γ ((A.θ₀ : UnitAddCircle) + ang N 0) = _
    simp [ang]
  have hall : ∀ (k : ℕ) y, A.toSystem.R^[k] y ∈ A.toSystem.β → y ∈ closure (Pre A.toSystem) := by
    intro k
    induction k with
    | zero =>
      rintro y ⟨θ, rfl⟩
      induction θ using QuotientAddGroup.induction_on with
      | H θ => exact hβ θ
    | succ k ih =>
      intro y hy
      rw [iterate_succ_apply] at hy
      obtain ⟨j, hj⟩ := A.toSystem.cover y
      rw [← hj]; exact hstep j _ (ih _ hy)
  intro x
  refine closure_minimal (iUnion_subset fun k => ?_) isClosed_closure (hd x)
  exact fun y hy => hall k y hy

end dense

theorem sg_inj {N : ℕ} (hN : 3 ≤ N) {b b' : Bool} (h : sg N b = sg N b') : b = b' := by
  cases b <;> cases b' <;> simp only [sg, if_true, if_false, Bool.false_eq_true] at h ⊢
  · have := int_eq (N := N) (a := 1) (b := -1) (by push_cast; exact h.symm) (by omega) (by omega); omega
  · have := int_eq (N := N) (a := 1) (b := -1) (by push_cast; exact h) (by omega) (by omega); omega

section tree
variable {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n m} {σ : (J ≃ₜ J') → Aut N} {ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')}
  (T : Tree A.toSystem A'.toSystem σ ch)
include T

/-- The values at two adjacent critical points determine `σ`. -/
theorem Tree.sigma_eq {q q' : J ≃ₜ J'} (h0 : q (A.toSystem.c 0) = q' (A.toSystem.c 0)) (h1 : q (A.toSystem.c 1) = q' (A.toSystem.c 1)) : σ q = σ q' := by
  have hN : 3 ≤ N := by have := A.hn; have := A.hm; have := A.hN; omega
  rw [crit_image q (T.im q), crit_image q' (T.im q')] at h0 h1
  have e0 := A'.toSystem.c_inj h0
  have e1 := A'.toSystem.c_inj h1
  rw [← zero_add (1 : ZMod N), cor_succ, cor_succ, e0] at e1
  have hs := sg_inj hN (add_left_cancel e1)
  refine Prod.ext hs ?_
  rw [cor_eq, cor_eq, act_eq, act_eq, hs] at e0
  simpa using e0

/-- The homeomorphisms with the same `σ` agree on `⋃ R^{-k}(Crit)` and hence on `J`, if the signs of the restrictions agree. -/
theorem Tree.ext_of (hd : Dense (Pre A.toSystem)) (hs : ∀ q q', σ q = σ q' → ∀ l, (σ (ch q l)).1 = (σ (ch q' l)).1)
    {q q' : J ≃ₜ J'} (h : σ q = σ q') : q = q' := by
  obtain ⟨s, d, f, a, D⟩ := exists_digits A
  obtain ⟨s', d', f', a', D'⟩ := exists_digits A'
  have hch : ∀ q q', σ q = σ q' → ∀ l, σ (ch q l) = σ (ch q' l) := by
    intro q q' h l
    have e1 := T.p1 D D' q l
    rw [h, T.p1 D D' q' l, act_eq, act_eq, hs q q' h l] at e1
    exact Prod.ext (hs q q' h l) (add_left_cancel e1).symm
  have key : ∀ (k : ℕ) (q q' : J ≃ₜ J'), σ q = σ q' → ∀ x, A.toSystem.R^[k] x ∈ range A.toSystem.c → q x = q' x := by
    intro k
    induction k with
    | zero =>
      rintro q q' h x ⟨j, hj⟩
      have hj : A.toSystem.c j = x := hj
      rw [← hj, crit_image q (T.im q), crit_image q' (T.im q'), h]
    | succ k ih =>
      intro q q' h x hx
      rw [iterate_succ_apply] at hx
      obtain ⟨l, hl⟩ := A.toSystem.cover x
      have h1 := ih _ _ (hch q q' h l) _ hx
      rw [T.res, T.res, hl] at h1
      have m1 : q x ∈ range (A'.toSystem.g (act (σ q) l)) := by rw [← T.im]; exact ⟨x, ⟨_, hl⟩, rfl⟩
      have m2 : q' x ∈ range (A'.toSystem.g (act (σ q) l)) := by rw [h, ← T.im]; exact ⟨x, ⟨_, hl⟩, rfl⟩
      rw [← g_R m1, ← g_R m2, h1]
  refine Homeomorph.ext fun x => congrFun (Continuous.ext_on hd q.continuous q'.continuous fun x hx => ?_) x
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  exact key k q q' h x hk

end tree

section self
variable {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {σ : (J ≃ₜ J) → Aut N} {ch : (J ≃ₜ J) → ZMod N → (J ≃ₜ J)}
  (T : Tree A.toSystem A.toSystem σ ch)
include T

/-- `2κ ∉ ℤ` forces the sign `1` on all restrictions (Cases 1 and 2 of the proof of Theorem F, for `R' = R`). -/
theorem Tree.sign_true (h2 : ¬∃ z : ℤ, 2 * A.kap = z) (q l) : (σ (ch q l)).1 = true := by
  by_contra hc
  rw [Bool.not_eq_true] at hc
  obtain ⟨s, d, f, a, D⟩ := exists_digits A
  obtain ⟨e, he0, -, he⟩ := T.transfer D D q l
  have hn := A.hn
  have key : ∀ i, e i = false := by
    intro i
    induction i with
    | zero => exact he0.trans hc
    | succ i ih =>
      obtain ⟨r1, r2⟩ := digit_rule D D (he i).1 (he i).2
      rw [ih] at r1 r2
      simp only [if_false, Bool.false_eq_true] at r1
      by_contra h5
      have := r2 h5; omega
  obtain ⟨z, hz⟩ := D.congr_neg D fun i => by
    have := (digit_rule D D (he i).1 (he i).2).1
    rw [key i] at this; simpa using this
  exact h2 ⟨z, by linarith⟩

/-- For `n ≠ m` all signs of a homeomorphism agree. -/
theorem Tree.sign_const (hnm : n ≠ m) (q l) : (σ (ch q l)).1 = (σ q).1 := by
  obtain ⟨s, d, f, a, D⟩ := exists_digits A
  have h1 := T.sgn D D q l
  have hn := A.hn; have hm := A.hm; have hN := A.hN
  have hNz : (N : ZMod N) = 0 := ZMod.natCast_self N
  have h2 : (n : ZMod N) ≠ -n := fun h => hnm (by
    have := int_eq (N := N) (a := n) (b := m) (by
      have : ((n + m : ℕ) : ZMod N) = 0 := by rw [← hN]; exact hNz
      push_cast at this ⊢; linear_combination h - this) (by omega) (by omega)
    omega)
  cases hb : (σ (ch q l)).1 <;> cases hb' : (σ q).1 <;> simp only [hb, hb', sg, if_true, if_false, Bool.false_eq_true] at h1 ⊢
  · exact (h2 (by linear_combination -h1)).elim
  · exact (h2 (by linear_combination h1)).elim

/-- **Corollary 7.6, uniqueness**: for `n ≠ m` or `κ ≠ 1/2` a homeomorphism of `J` is determined by its values at two adjacent critical points. -/
theorem Tree.unique (hd : Dense (Pre A.toSystem)) (h : n ≠ m ∨ ¬∃ z : ℤ, 2 * A.kap = z) {q q' : J ≃ₜ J}
    (h0 : q (A.toSystem.c 0) = q' (A.toSystem.c 0)) (h1 : q (A.toSystem.c 1) = q' (A.toSystem.c 1)) : q = q' := by
  refine T.ext_of hd (fun p p' hp l => ?_) (T.sigma_eq h0 h1)
  rcases h with h | h
  · rw [T.sign_const h, T.sign_const h, hp]
  · rw [T.sign_true h, T.sign_true h]

/-- a homeomorphism of `J` maps adjacent critical points to adjacent critical points -/
theorem Tree.values (q : J ≃ₜ J) : ∃ e, q (A.toSystem.c 0) = A.toSystem.c e ∧ q (A.toSystem.c 1) = A.toSystem.c (e + sg N (σ q).1) :=
  ⟨cor (σ q) 0, crit_image q (T.im q) 0, by rw [crit_image q (T.im q), ← cor_succ, zero_add]⟩

/-- the sign `-1` needs `n = m` or `κ = 1/2` -/
theorem Tree.neg (q : J ≃ₜ J) (hq : (σ q).1 = false) : n = m ∨ ∃ z : ℤ, 2 * A.kap = z := by
  by_contra hc
  push Not at hc
  have h1 := T.sign_const hc.1 q 0
  rw [T.sign_true (by push Not; exact hc.2), hq] at h1
  exact absurd h1 (by decide)

end self

theorem kap_not_int {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m) : ¬∃ z : ℤ, A.kap = z := by
  rintro ⟨z, hz⟩
  obtain ⟨s, d, f, a, D⟩ := exists_digits A
  obtain ⟨w, -, hw⟩ := D.kap
  have h1 := D.f_pos 0; have h2 := D.f_lt 0
  have h3 : f 0 = ((z - w : ℤ) : ℝ) := by push_cast; linarith
  rw [h3] at h1 h2
  have h4 : (0 : ℤ) < z - w := by exact_mod_cast h1
  have h5 : z - w < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- **`κ` as a series**: `n/(n-1) κ = Σ d_i n^{-i}`, for the representative `f_1 ∈ (0,1)` of `κ`; the digits are numbered from `0` here, from `1` in the article. -/
theorem Digits.series {J : Type*} {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {s d f a} (D : Digits A s d f a) :
    HasSum (fun i => (d i : ℝ) * ((n : ℝ)⁻¹) ^ (i + 1)) (n / (n - 1) * f 0) := by
  have hn : (1 : ℝ) < n := by exact_mod_cast (by have := A.hn; omega : 1 < n)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range k, (d i : ℝ) * ((n : ℝ)⁻¹) ^ (i + 1) = n / (n - 1) * f 0 - (f 0 / (n - 1) + f k) * ((n : ℝ)⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simp; field_simp; ring
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show (d k : ℝ) = n * f k + f 0 - f (k + 1) by linarith [D.f_succ k], pow_succ]
      field_simp; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => mul_nonneg (by exact_mod_cast D.d_nonneg i) (by positivity)]
  have h2 : Filter.Tendsto (fun k => (f 0 / (n - 1) + f k) * ((n : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) := by
    have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (n : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hn)).const_mul (f 0 / (n - 1) + 1)
    rw [mul_zero] at h3
    have h4 : 0 ≤ f 0 / (n - 1) := div_nonneg (D.f_pos 0).le (by linarith)
    refine squeeze_zero (fun k => mul_nonneg (by linarith [D.f_pos k]) (by positivity)) (fun k => ?_) h3
    exact mul_le_mul_of_nonneg_right (by linarith [D.f_lt k]) (by positivity)
  have h5 := h2.const_sub (n / (n - 1) * f 0)
  rw [sub_zero] at h5
  exact h5.congr fun k => (h1 k).symm

end Gasket
