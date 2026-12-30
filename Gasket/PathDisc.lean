import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

/-!
# A disc which joins two points and avoids a finite set

For `z ≠ y` and a finite set `A` with `y ∉ A` there is a bounded holomorphic function `h` in the unit disc with `h(0) = z`, `h'(0) ≠ 0`,
with `y` among its values, and with no value in `A` except at `0`.
-/

namespace Gasket

open Complex Set Filter Topology Metric Polynomial

/-- the conformal map of a disc onto a neighbourhood of `[-1, 1]` in a thin strip -/
theorem exists_strip {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ (ball 0 1) ∧ σ 0 = 0 ∧ (∃ d ≠ 0, HasDerivAt σ d 0) ∧
    (∃ s₀ ∈ ball (0 : ℂ) 1, σ s₀ = 1) ∧ (∀ s ∈ ball (0 : ℂ) 1, σ s = 0 → s = 0) ∧ ∀ s ∈ ball (0 : ℂ) 1, |(σ s).re| ≤ 1 + δ / 4 ∧ |(σ s).im| ≤ δ / 2 := by
  set a := δ / 4 with ha
  have ha0 : 0 < a := by positivity
  set τ : ℝ → ℝ := fun T => (Real.exp T - 1) / (Real.exp T + 1) with hτ
  have hτ1 : ∀ T, τ T < 1 := by
    intro T; rw [hτ]; simp only; rw [div_lt_one (by positivity)]; linarith
  have hτ0 : ∀ T, 0 < T → 0 < τ T := by
    intro T hT; have := Real.one_lt_exp_iff.2 hT; exact div_pos (by linarith) (by positivity)
  have hτe : ∀ T, (1 + τ T) / (1 - τ T) = Real.exp T := by
    intro T
    have h1 : Real.exp T + 1 ≠ 0 := by positivity
    have h2 : 1 - τ T ≠ 0 := by linarith [hτ1 T]
    rw [div_eq_iff h2, hτ]; field_simp; ring
  have hτm : ∀ S T, S < T → τ S < τ T := by
    intro S T h
    have := Real.exp_lt_exp.2 h
    rw [hτ]; simp only
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.exp_pos S, Real.exp_pos T]
  set ρ := τ ((1 + δ / 4) / a) with hρ
  have hρ0 : 0 < ρ := hτ0 _ (by positivity)
  have hρ1 : ρ < 1 := hτ1 _
  set w₀ := τ (1 / a) with hw₀
  have hw0 : 0 < w₀ := hτ0 _ (by positivity)
  have hw1 : w₀ < ρ := hτm _ _ (by rw [div_lt_div_iff_of_pos_right ha0]; linarith)
  have hw : ∀ s ∈ ball (0 : ℂ) 1, ‖(ρ : ℂ) * s‖ < ρ := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]; nlinarith
  have hne : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 ∧ 1 + w ≠ 0 := by
    intro w hw'
    constructor
    · intro h; rw [← sub_eq_zero.1 h, norm_one] at hw'; exact lt_irrefl _ hw'
    · intro h; rw [show w = -1 by linear_combination h, norm_neg, norm_one] at hw'; exact lt_irrefl _ hw'
  have hre : ∀ w : ℂ, ‖w‖ < 1 → 0 < ((1 + w) / (1 - w)).re := by
    intro w hw'
    have h1 := normSq_pos.2 (hne w hw').1
    have h2 : normSq w < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    rw [div_re, ← add_div]
    refine div_pos ?_ h1
    rw [normSq_apply] at h2
    simp only [add_re, one_re, sub_re, add_im, one_im, sub_im]; nlinarith
  have hslit : ∀ w : ℂ, ‖w‖ < 1 → (1 + w) / (1 - w) ∈ slitPlane := fun w hw' => mem_slitPlane_iff.2 (Or.inl (hre w hw'))
  have hd : ∀ s ∈ ball (0 : ℂ) 1, HasDerivAt (fun s : ℂ => (a : ℂ) * log ((1 + ρ * s) / (1 - ρ * s)))
      (a * (((ρ : ℂ) * (1 - ρ * s) - (1 + ρ * s) * (-ρ)) / (1 - ρ * s) ^ 2 / ((1 + ρ * s) / (1 - ρ * s)))) s := by
    intro s hs
    have h1 := (hw s hs).trans hρ1
    have h2 : HasDerivAt (fun s : ℂ => 1 + (ρ : ℂ) * s) ρ s := by simpa using ((hasDerivAt_id s).const_mul (ρ : ℂ)).const_add 1
    have h3 : HasDerivAt (fun s : ℂ => 1 - (ρ : ℂ) * s) (-ρ) s := by simpa using ((hasDerivAt_id s).const_mul (ρ : ℂ)).const_sub 1
    exact ((h2.div h3 (hne _ h1).1).clog (hslit _ h1)).const_mul _
  refine ⟨fun s => a * log ((1 + ρ * s) / (1 - ρ * s)), fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_, ?_, ?_, ?_⟩
  · refine ⟨_, ?_, hd 0 (mem_ball_self one_pos)⟩
    have h1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have h2 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    simp only [mul_zero, sub_zero, add_zero, mul_one, one_mul, one_pow, div_one, sub_neg_eq_add]
    exact mul_ne_zero h1 (by rw [← two_mul]; exact mul_ne_zero two_ne_zero h2)
  · refine ⟨((w₀ / ρ : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity), div_lt_one hρ0]; exact hw1
    · have h1 : (ρ : ℂ) * ((w₀ / ρ : ℝ) : ℂ) = (w₀ : ℂ) := by rw [← ofReal_mul, mul_div_cancel₀ _ hρ0.ne']
      have h2 : (1 + (w₀ : ℂ)) / (1 - w₀) = ((Real.exp (1 / a) : ℝ) : ℂ) := by rw [← hτe]; push_cast; rfl
      change (a : ℂ) * log _ = 1
      rw [h1, h2, ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ← ofReal_mul, mul_one_div_cancel ha0.ne', ofReal_one]
  · intro s hs h0
    have h1 := (hw s hs).trans hρ1
    have h2 : (1 + (ρ : ℂ) * s) / (1 - ρ * s) = 1 := by
      have h3 : log ((1 + (ρ : ℂ) * s) / (1 - ρ * s)) = 0 := (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast ha0.ne')
      rw [← exp_log (slitPlane_ne_zero (hslit _ h1)), h3, exp_zero]
    rw [div_eq_one_iff_eq (hne _ h1).1] at h2
    have h3 : (ρ : ℂ) * s = 0 := by linear_combination h2 / 2
    exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hρ0.ne')
  · intro s hs
    have h1 := hw s hs
    set w := (ρ : ℂ) * s with hwdef
    have h1' := h1.trans hρ1
    change |((a : ℂ) * log ((1 + w) / (1 - w))).re| ≤ _ ∧ |((a : ℂ) * log ((1 + w) / (1 - w))).im| ≤ _
    rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul, abs_of_pos ha0, log_re, log_im]
    constructor
    · have n1 : ‖1 + w‖ ≤ 1 + ρ := by have := norm_add_le (1 : ℂ) w; rw [norm_one] at this; linarith
      have n2 : ‖1 - w‖ ≤ 1 + ρ := by have := norm_sub_le (1 : ℂ) w; rw [norm_one] at this; linarith
      have n3 : 1 - ρ ≤ ‖1 - w‖ := by have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
      have n4 : 1 - ρ ≤ ‖1 + w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-w); rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
      have n5 : 0 < 1 - ρ := by linarith
      have e1 := hτe ((1 + δ / 4) / a)
      rw [← hρ] at e1
      have b1 : ‖(1 + w) / (1 - w)‖ ≤ Real.exp ((1 + δ / 4) / a) := by
        rw [norm_div, ← e1]; exact div_le_div₀ (by linarith) n1 n5 n3
      have b2 : Real.exp (-((1 + δ / 4) / a)) ≤ ‖(1 + w) / (1 - w)‖ := by
        rw [Real.exp_neg, ← e1, inv_div, norm_div]; exact div_le_div₀ (norm_nonneg _) n4 (by linarith) n2
      have b0 : 0 < ‖(1 + w) / (1 - w)‖ := lt_of_lt_of_le (Real.exp_pos _) b2
      have c1 := (Real.log_le_iff_le_exp b0).2 b1
      have c2 := (Real.le_log_iff_exp_le b0).2 b2
      have : |Real.log ‖(1 + w) / (1 - w)‖| ≤ (1 + δ / 4) / a := abs_le.2 ⟨c2, c1⟩
      calc a * _ ≤ a * ((1 + δ / 4) / a) := by gcongr
        _ = 1 + δ / 4 := by field_simp
    · have h2 : |((1 + w) / (1 - w)).arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.2 (hre w h1').le
      calc a * _ ≤ a * (Real.pi / 2) := by gcongr
        _ ≤ δ / 2 := by rw [ha]; nlinarith [Real.pi_le_four]

theorem exists_pathDisc {A : Set ℂ} (hA : A.Finite) {z y : ℂ} (hzy : z ≠ y) (hy : y ∉ A) :
    ∃ (h : ℂ → ℂ) (M : ℝ), DifferentiableOn ℂ h (ball 0 1) ∧ (∀ s ∈ ball (0 : ℂ) 1, ‖h s‖ ≤ M) ∧ h 0 = z ∧ deriv h 0 ≠ 0 ∧
      (∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → h s ∉ A) ∧ ∃ s₀ ∈ ball (0 : ℂ) 1, h s₀ = y := by
  have hv : y - z ≠ 0 := sub_ne_zero.2 hzy.symm
  -- a curve `t ↦ z + (y - z)(t + iθt(1 - t))` which avoids `A`
  obtain ⟨θ, hθ⟩ := (hA.image fun p => ((p - z) / (y - z)).im / (((p - z) / (y - z)).re * (1 - ((p - z) / (y - z)).re))).exists_notMem
  set c : ℂ → ℂ := fun t => z + (y - z) * (t + θ * I * t * (1 - t)) with hc
  have hcA : ∀ t : ℝ, t ≠ 0 → c t ∉ A := by
    intro t ht hmem
    have h1 : (c t - z) / (y - z) = t + θ * I * t * (1 - t) := by rw [hc]; field_simp; ring
    have h2 : ((c t - z) / (y - z)).re = t := by rw [h1]; simp
    have h3 : ((c t - z) / (y - z)).im = θ * (t * (1 - t)) := by rw [h1]; simp; ring
    by_cases ht1 : t = 1
    · apply hy
      have : c t = y := by rw [hc, ht1]; simp
      rwa [this] at hmem
    · refine hθ ⟨c t, hmem, ?_⟩
      simp only [h2, h3]
      have : t * (1 - t) ≠ 0 := mul_ne_zero ht (sub_ne_zero.2 (Ne.symm ht1))
      field_simp
  -- the points outside `0` where the values are in `A` are finite in number
  set F : Set ℂ := {t | t ≠ 0 ∧ c t ∈ A} with hF
  have hFf : F.Finite := by
    refine (hA.biUnion (t := fun p => {t | c t = p}) fun p _ => ?_).subset fun t ht => mem_iUnion₂.2 ⟨c t, ht.2, rfl⟩
    set q : ℂ[X] := C (z - p) + C (y - z) * (X + C (θ * I) * X * (1 - X)) with hq
    have hq0 : q ≠ 0 := by
      intro h0
      have h1 : (derivative q).eval 0 = 0 := by rw [h0]; simp
      have h2 : (derivative q).eval 0 = (y - z) * (1 + θ * I) := by rw [hq]; simp
      rw [h2] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact hv h
      · have := congrArg re h; simp at this
    refine (q.roots.toFinset.finite_toSet).subset fun t ht => ?_
    have ht' : c t = p := ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0, IsRoot.def, hq, ← ht']
    simp [hc]
  set K : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc (-1) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hdisj : Disjoint K F := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, _, rfl⟩ ⟨h1, h2⟩
    exact hcA t (by simpa using h1) h2
  obtain ⟨δ₀, hδ₀, hsep⟩ := hdisj.exists_thickenings hKc hFf.isClosed
  set δ := min δ₀ 1 with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  obtain ⟨σ, hσ1, hσ2, ⟨d, hd0, hd⟩, ⟨s₀, hs₀, hσ3⟩, hσ5, hσ4⟩ := exists_strip hδ0 (min_le_right _ _)
  have hcd : ∀ t, HasDerivAt c ((y - z) * (1 + θ * I * (1 - 2 * t))) t := by
    intro t
    have h1 := (((hasDerivAt_id t).const_mul ((θ : ℂ) * I)).mul ((hasDerivAt_id t).const_sub 1))
    have h2 := (((hasDerivAt_id t).add h1).const_mul (y - z)).const_add z
    exact h2.congr_deriv (by simp only [id]; ring)
  refine ⟨c ∘ σ, ‖z‖ + ‖y - z‖ * (2 + |θ| * 2 * 3), ?_, ?_, ?_, ?_, ?_, s₀, hs₀, ?_⟩
  · exact fun s hs => (hcd _).differentiableAt.comp_differentiableWithinAt s (hσ1 s hs)
  · intro s hs
    obtain ⟨h1, h2⟩ := hσ4 s hs
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have h3 : ‖σ s‖ ≤ 2 := by
      have := norm_le_abs_re_add_abs_im (σ s); linarith
    have h4 : ‖1 - σ s‖ ≤ 3 := by have := norm_sub_le (1 : ℂ) (σ s); rw [norm_one] at this; linarith
    have h5 : ‖(θ : ℂ) * I * σ s * (1 - σ s)‖ ≤ |θ| * 2 * 3 := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]; gcongr
    change ‖z + (y - z) * (σ s + θ * I * σ s * (1 - σ s))‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul]
    gcongr
    exact (norm_add_le _ _).trans (add_le_add h3 h5)
  · change c (σ 0) = z
    rw [hσ2, hc]; simp
  · have h1 : HasDerivAt (c ∘ σ) ((y - z) * (1 + θ * I * (1 - 2 * σ 0)) * d) 0 := (hcd (σ 0)).comp 0 hd
    rw [h1.deriv, hσ2]
    refine mul_ne_zero (mul_ne_zero hv fun h => ?_) hd0
    have := congrArg re h; simp at this
  · intro s hs hs0 hmem
    -- `σ s` is close to `[-1, 1]`
    obtain ⟨h1, h2⟩ := hσ4 s hs
    have h3 : σ s ∈ thickening δ₀ K := by
      rw [mem_thickening_iff]
      set t := max (-1) (min 1 (σ s).re) with ht
      refine ⟨(t : ℂ), ⟨t, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩, ?_⟩
      have h4 : |(σ s).re - t| ≤ δ / 4 := by
        obtain ⟨h5, h6⟩ := abs_le.1 h1
        rw [abs_le, ht]
        rcases le_total (σ s).re 1 with h7 | h7
        · rw [min_eq_right h7]
          rcases le_total (-1) (σ s).re with h8 | h8
          · rw [max_eq_right h8]; constructor <;> linarith
          · rw [max_eq_left h8]; constructor <;> linarith
        · rw [min_eq_left h7, max_eq_right (by norm_num)]; constructor <;> linarith
      rw [dist_eq]
      have h5 := norm_le_abs_re_add_abs_im (σ s - t)
      rw [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at h5
      have : δ ≤ δ₀ := min_le_left _ _
      linarith
    exact Set.disjoint_left.1 hsep h3 (self_subset_thickening hδ₀ F ⟨fun h => hs0 (hσ5 s hs h), hmem⟩)
  · change c (σ s₀) = y
    rw [hσ3, hc]; simp

end Gasket
