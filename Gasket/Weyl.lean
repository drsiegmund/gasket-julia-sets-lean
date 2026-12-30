import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Weyl's lemma and a criterion for removability

A continuous function `f` on the plane with `∫ f ∂̄φ = 0` for all test functions `φ` is holomorphic (`weyl`). If `f` is holomorphic outside a compact
set `J` which has partitions of unity with small `∑ ∫ |f - c_w| (|φ_w| + |∇φ_w|)`, then `f` is entire (`removable`).
-/

namespace Gasket

open Complex Function Set Filter Topology MeasureTheory
open scoped ContDiff Convolution

/-- `2 ∂φ/∂z̄` -/
noncomputable def dbar (φ : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ φ z 1 + I * fderiv ℝ φ z I

theorem dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun z => f z * g z) z = f z * dbar g z + g z * dbar f z := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [dbar, dbar, dbar, show (fun z => f z * g z) = f * g from rfl, h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem dbar_holo {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  have h := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [dbar, h, ContinuousLinearMap.coe_restrictScalars']
  have h1 : fderiv ℂ f z I = I * fderiv ℂ f z 1 := by
    conv_lhs => rw [show (I : ℂ) = I • (1 : ℂ) by simp, map_smul, smul_eq_mul]
  rw [h1, ← mul_assoc, I_mul_I]; ring

theorem norm_dbar_le (φ : ℂ → ℂ) (z : ℂ) : ‖dbar φ z‖ ≤ 2 * ‖fderiv ℝ φ z‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  have h1 := (fderiv ℝ φ z).le_opNorm 1
  have h2 := (fderiv ℝ φ z).le_opNorm I
  rw [norm_one] at h1
  rw [norm_I] at h2
  linarith

theorem continuous_dbar {φ : ℂ → ℂ} (h : ContDiff ℝ 1 φ) : Continuous (dbar φ) :=
  ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).add (continuous_const.mul ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const))

theorem support_dbar {φ : ℂ → ℂ} {z : ℂ} (h : z ∉ tsupport φ) : dbar φ z = 0 := by
  have h1 : fderiv ℝ φ z = 0 := by
    have h2 : φ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
    rw [h2.fderiv_eq]; simp
  rw [dbar, h1]; simp

theorem hasCompactSupport_dbar {φ : ℂ → ℂ} (h : HasCompactSupport φ) : HasCompactSupport (dbar φ) :=
  HasCompactSupport.intro h fun _ hz => support_dbar hz

/-- `∫ ∂̄φ = 0` -/
theorem integral_dbar {φ : ℂ → ℂ} (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : ∫ z, dbar φ z = 0 := by
  have hv : ∀ v : ℂ, Integrable (fun z => fderiv ℝ φ z v) ∧ ∫ z, fderiv ℝ φ z v = 0 := by
    intro v
    have h1 : Continuous fun z => fderiv ℝ φ z v := (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : HasCompactSupport fun z => fderiv ℝ φ z v := HasCompactSupport.intro hc fun z hz => by
      have h2 : φ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz
      rw [h2.fderiv_eq]; simp
    have h3 := h1.integrable_of_hasCompactSupport (μ := volume) h2
    refine ⟨h3, ?_⟩
    have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume) (f := fun _ : ℂ => (1 : ℂ)) (g := φ) (v := v)
      (by simp) (by simpa using h3) (by simpa using h.continuous.integrable_of_hasCompactSupport hc) (fun _ _ => differentiableAt_const _) (fun z _ => h.differentiable one_ne_zero z)
    simpa using h4
  have h5 : ∫ z, dbar φ z = (∫ z, fderiv ℝ φ z 1) + ∫ z, I * fderiv ℝ φ z I := integral_add (hv 1).1 ((hv I).1.const_mul I)
  rw [h5, (hv 1).2, integral_const_mul, (hv I).2]; simp

/-- **Weyl's lemma** for continuous functions -/
theorem weyl {f : ℂ → ℂ} (hf : Continuous f) (h : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ z, f z * dbar φ z = 0) :
    Differentiable ℂ f := by
  let ρ : ℕ → ContDiffBump (0 : ℂ) := fun k => ⟨1 / (2 * (k + 1)), 1 / (k + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> [positivity; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]]⟩
  let F : ℕ → ℂ → ℂ := fun k => (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  -- the mollified functions are holomorphic
  have hF : ∀ k, Differentiable ℂ (F k) := by
    intro k x
    set r := (ρ k).normed volume with hr
    have hrc : ContDiff ℝ 1 r := (ρ k).contDiff_normed
    have hrs : HasCompactSupport r := (ρ k).hasCompactSupport_normed
    have h1 := hrs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hrc (hf.locallyIntegrable) x
    set D := (fderiv ℝ r ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL ℂ, volume] f) x with hD
    have hDv : ∀ v : ℂ, D v = ∫ t, ((fderiv ℝ r t v : ℝ) : ℂ) * f (x - t) := by
      intro v
      have hex : Integrable fun t => ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL ℂ) (fderiv ℝ r t) (f (x - t)) :=
        ((hrs.fderiv ℝ).convolutionExists_left _ (hrc.continuous_fderiv one_ne_zero) hf.locallyIntegrable x)
      rw [hD, convolution_def, ContinuousLinearMap.integral_apply hex]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [ContinuousLinearMap.precompL_apply]
    -- the test function
    let φ : ℂ → ℂ := fun y => ((r (x - y) : ℝ) : ℂ)
    have hφc : ContDiff ℝ 1 φ := ofRealCLM.contDiff.comp (hrc.comp (contDiff_const.sub contDiff_id))
    have hφs : HasCompactSupport φ := by
      have h2 : HasCompactSupport fun y => r (x - y) := hrs.comp_homeomorph (Homeomorph.subLeft x)
      exact h2.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    have hφd : ∀ y v, fderiv ℝ φ y v = -((fderiv ℝ r (x - y) v : ℝ) : ℂ) := by
      intro y v
      have h2 : HasFDerivAt (fun y => x - y) (-(ContinuousLinearMap.id ℝ ℂ)) y := (hasFDerivAt_id y).const_sub x
      have h3 := ofRealCLM.hasFDerivAt.comp y (((hrc.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y h2)
      rw [show φ = ofRealCLM ∘ (r ∘ fun y => x - y) from rfl, h3.fderiv]
      simp
    have hcov : ∀ v, D v = -∫ y, f y * fderiv ℝ φ y v := by
      intro v
      rw [hDv, ← integral_sub_left_eq_self _ volume x, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [hφd, sub_sub_cancel]; ring
    have hint : ∀ v, Integrable fun y => f y * fderiv ℝ φ y v := fun v =>
      (hf.mul ((hφc.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hφs fun z hz => by
          have h2 : φ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz
          change f z * fderiv ℝ φ z v = 0
          rw [h2.fderiv_eq]; simp)
    have hz : D 1 + I * D I = 0 := by
      have h2 := h φ hφc hφs
      have h3 : ∫ z, f z * dbar φ z = (∫ y, f y * fderiv ℝ φ y 1) + I * ∫ y, f y * fderiv ℝ φ y I := by
        rw [← integral_const_mul, ← integral_add (hint 1) ((hint I).const_mul I)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [dbar]; ring
      rw [hcov, hcov, ← neg_eq_zero, ← h2, h3]; ring
    have hI : D I = I * D 1 := by
      linear_combination (-I) * hz + D I * I_mul_I
    have hDe : D = (ContinuousLinearMap.toSpanSingleton ℂ (D 1)).restrictScalars ℝ := by
      ext v
      have h2 : D v = v.re • D 1 + v.im • D I := by
        conv_lhs => rw [← re_add_im v]
        rw [map_add, show ((v.re : ℝ) : ℂ) = v.re • (1 : ℂ) by simp, show ((v.im : ℝ) : ℂ) * I = v.im • I by simp, map_smul, map_smul]
      rw [h2, hI]
      simp only [real_smul, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      conv_rhs => rw [← re_add_im v]
      ring
    rw [hDe] at h1
    exact (hasFDerivAt_of_restrictScalars ℝ h1 rfl).differentiableAt
  -- they converge locally uniformly
  have hlim : TendstoLocallyUniformlyOn F f atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.cthickening (r := 1).uniformContinuousOn_of_continuous hf.continuousOn) (ε / 2) (by positivity)
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (lt_min hδ one_pos)
    filter_upwards [eventually_ge_atTop k₀] with k hk x hx
    have hr : (ρ k).rOut < min δ 1 := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)) hk₀
    rw [dist_comm]
    refine lt_of_le_of_lt ((ρ k).dist_normed_convolution_le hf.aestronglyMeasurable (ε := ε / 2) fun y hy => ?_) (by linarith)
    rw [Metric.mem_ball] at hy
    refine (hu y (Metric.mem_cthickening_of_dist_le y x 1 K hx (hy.le.trans (hr.le.trans (min_le_right _ _)))) x
      (Metric.self_subset_cthickening K hx) (hy.trans (hr.trans_le (min_le_left _ _)))).le
  have := hlim.differentiableOn (Eventually.of_forall fun k => (hF k).differentiableOn) isOpen_univ
  exact differentiableOn_univ.1 this

/-- **A criterion for removability.** -/
theorem removable {f : ℂ → ℂ} (hf : Continuous f) {J : Set ℂ} (hfJ : ∀ z ∉ J, AnalyticAt ℂ f z)
    (h : ∀ δ > 0, ∃ (ι : Type) (s : Finset ι) (φ : ι → ℂ → ℂ) (c : ι → ℂ), (∀ i ∈ s, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i)) ∧
      (∀ z ∈ J, ∀ᶠ y in 𝓝 z, ∑ i ∈ s, φ i y = 1) ∧ ∑ i ∈ s, ∫ z, ‖f z - c i‖ * (‖φ i z‖ + ‖fderiv ℝ (φ i) z‖) ≤ δ) :
    Differentiable ℂ f := by
  refine weyl hf fun η hη hηc => ?_
  -- a bound for the test function
  obtain ⟨A, hA⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨B, hB⟩ := (hη.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hηc.fderiv ℝ)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have key : ∀ δ > 0, ‖∫ z, f z * dbar η z‖ ≤ 2 * (A + B) * δ := by
    intro δ hδ
    obtain ⟨ι, s, φ, c, h1, h2, h3⟩ := h δ hδ
    set S : ℂ → ℂ := fun z => ∑ i ∈ s, φ i z with hS
    have hSc : ContDiff ℝ 1 S := ContDiff.sum fun i hi => (h1 i hi).1
    have hprod : ∀ i ∈ s, ContDiff ℝ 1 (fun z => η z * φ i z) ∧ HasCompactSupport (fun z => η z * φ i z) := fun i hi =>
      ⟨hη.mul (h1 i hi).1, hηc.mul_right⟩
    have hres : ContDiff ℝ 1 (fun z => η z * (1 - S z)) := hη.mul (contDiff_const.sub hSc)
    -- the part away from `J`
    have hfar : ∫ z, f z * dbar (fun z => η z * (1 - S z)) z = 0 := by
      have hz : ∀ z ∈ J, ∀ᶠ y in 𝓝 z, η y * (1 - S y) = 0 := fun z hz => by
        filter_upwards [h2 z hz] with y hy
        rw [hS]; simp [hy]
      have hC : ContDiff ℝ 1 (fun z => f z * (η z * (1 - S z))) := by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hzJ : z ∈ J
        · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [hz z hzJ] with y hy
          rw [hy, mul_zero]
        · exact ((hfJ z hzJ).contDiffAt.restrict_scalars ℝ).mul hres.contDiffAt
      rw [← integral_dbar hC (hηc.mul_right.mul_left)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      beta_reduce
      by_cases hzJ : z ∈ J
      · have h4 : (fun z => η z * (1 - S z)) =ᶠ[𝓝 z] fun _ => 0 := hz z hzJ
        have h5 : (fun z => f z * (η z * (1 - S z))) =ᶠ[𝓝 z] fun _ => 0 := h4.mono fun y hy => by beta_reduce at hy ⊢; rw [hy, mul_zero]
        rw [dbar, dbar, h4.fderiv_eq, h5.fderiv_eq]; simp
      · rw [dbar_mul (((hfJ z hzJ).differentiableAt).restrictScalars ℝ) ((hres.differentiable one_ne_zero) z), dbar_holo (hfJ z hzJ).differentiableAt]
        ring
    -- the parts near `J`
    have hint : ∀ {g : ℂ → ℂ}, ContDiff ℝ 1 g → HasCompactSupport g → Integrable fun z => f z * dbar g z := fun hg hgc =>
      (hf.mul (continuous_dbar hg)).integrable_of_hasCompactSupport (hasCompactSupport_dbar hgc).mul_left
    have hsum : ∫ z, f z * dbar η z = ∑ i ∈ s, ∫ z, f z * dbar (fun z => η z * φ i z) z := by
      have h4 : ∀ z, f z * dbar η z = f z * dbar (fun z => η z * (1 - S z)) z + ∑ i ∈ s, f z * dbar (fun z => η z * φ i z) z := by
        intro z
        have h5 : dbar η z = dbar (fun z => η z * (1 - S z)) z + ∑ i ∈ s, dbar (fun z => η z * φ i z) z := by
          have h6 : η = fun z => η z * (1 - S z) + ∑ i ∈ s, η z * φ i z := by
            funext z; rw [hS, ← Finset.mul_sum]; ring
          have h7 : fderiv ℝ η z = fderiv ℝ (fun z => η z * (1 - S z)) z + ∑ i ∈ s, fderiv ℝ (fun z => η z * φ i z) z := by
            conv_lhs => rw [h6]
            rw [fderiv_fun_add ((hres.differentiable one_ne_zero) z) (DifferentiableAt.fun_sum fun i hi => ((hprod i hi).1.differentiable one_ne_zero) z),
              fderiv_fun_sum fun i hi => ((hprod i hi).1.differentiable one_ne_zero) z]
          simp only [dbar, h7, add_apply, sum_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        rw [h5, mul_add, Finset.mul_sum]
      simp only [h4]
      rw [integral_add (hint hres hηc.mul_right) (integrable_finsetSum _ fun i hi => hint (hprod i hi).1 (hprod i hi).2), hfar, zero_add,
        integral_finsetSum _ fun i hi => hint (hprod i hi).1 (hprod i hi).2]
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun i => 2 * (A + B) * ∫ z, ‖f z - c i‖ * (‖φ i z‖ + ‖fderiv ℝ (φ i) z‖)) fun i hi => ?_) (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h3 (by positivity))
    have h4 : ∫ z, f z * dbar (fun z => η z * φ i z) z = ∫ z, (f z - c i) * dbar (fun z => η z * φ i z) z := by
      have h5 : ∫ z, c i * dbar (fun z => η z * φ i z) z = 0 := by rw [integral_const_mul, integral_dbar (hprod i hi).1 (hprod i hi).2, mul_zero]
      simp only [sub_mul]
      rw [integral_sub (hint (hprod i hi).1 (hprod i hi).2) (((continuous_dbar (hprod i hi).1).integrable_of_hasCompactSupport
        (hasCompactSupport_dbar (hprod i hi).2)).const_mul _), h5, sub_zero]
    rw [h4, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun z => ?_)
    · refine Integrable.const_mul (Continuous.integrable_of_hasCompactSupport ?_ ?_) _
      · exact (hf.sub continuous_const).norm.mul ((h1 i hi).1.continuous.norm.add ((h1 i hi).1.continuous_fderiv one_ne_zero).norm)
      · refine HasCompactSupport.intro (h1 i hi).2 fun z hz => ?_
        have h2 : φ i =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz
        rw [h2.fderiv_eq, h2.eq_of_nhds]; simp
    · rw [norm_mul]
      have h5 : ‖dbar (fun z => η z * φ i z) z‖ ≤ 2 * (A + B) * (‖φ i z‖ + ‖fderiv ℝ (φ i) z‖) := by
        rw [dbar_mul ((hη.differentiable one_ne_zero) z) (((h1 i hi).1.differentiable one_ne_zero) z)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h6 := norm_dbar_le (φ i) z
        have h7 := norm_dbar_le η z
        have h8 : ‖η z‖ * ‖dbar (φ i) z‖ ≤ A * (2 * ‖fderiv ℝ (φ i) z‖) := mul_le_mul (hA z) h6 (norm_nonneg _) hA0
        have h9 : ‖φ i z‖ * ‖dbar η z‖ ≤ ‖φ i z‖ * (2 * B) := mul_le_mul_of_nonneg_left (h7.trans (by linarith [hB z])) (norm_nonneg _)
        nlinarith [norm_nonneg (φ i z), norm_nonneg (fderiv ℝ (φ i) z), mul_nonneg hA0 (norm_nonneg (φ i z)), mul_nonneg hB0 (norm_nonneg (fderiv ℝ (φ i) z))]
      calc ‖f z - c i‖ * ‖dbar (fun z => η z * φ i z) z‖ ≤ ‖f z - c i‖ * (2 * (A + B) * (‖φ i z‖ + ‖fderiv ℝ (φ i) z‖)) :=
            mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        _ = _ := by ring
  have h0 : ‖∫ z, f z * dbar η z‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := key (ε / (2 * (A + B) + 1)) (by positivity)
    refine h1.trans ?_
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact norm_le_zero_iff.1 h0

end Gasket
