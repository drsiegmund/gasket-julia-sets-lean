import Gasket.PlaneSep
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Gasket.Textbook
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.ExtendFrom

/-!
# Carathéodory's continuity theorem

A conformal map of the unit disc onto a bounded domain with locally connected boundary extends continuously to the closed disc. The
proof is the one in Pommerenke, Theorem 2.1: Wolff's length–area estimate gives short crosscuts at every boundary point, local
connectivity closes them by small connected pieces of the boundary, and `not_separated` replaces Janiszewski's theorem.

`det_mul` and `area_eq` are adapted from `LiZhongQC/Lemmas/Conformal.lean` of the project Li-Zhong-QC-formalization
(github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization, Apache 2.0).
-/

namespace Gasket

open Complex Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

/-- Close points of a compact locally connected set lie in a small connected closed subset. -/
theorem small_continuum {X : Set ℂ} (hX : IsCompact X) (hL : LocallyConnectedSpace X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ X, ∀ q ∈ X, dist q p < δ → ∃ E ⊆ X, IsClosed E ∧ IsPreconnected E ∧ p ∈ E ∧ q ∈ E ∧ E ⊆ closedBall p ε := by
  haveI : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have h1 : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsConnected V ∧ V ⊆ ball x (ε / 2) := fun x => by
    obtain ⟨V, ⟨h1, h2, h3⟩, h4⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 (ball_mem_nhds x (half_pos hε))
    exact ⟨V, h1, h2, h3, h4⟩
  choose V hVo hxV hVc hVb using h1
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X)) isCompact_univ hVo
    (fun x _ => mem_iUnion.2 ⟨x, hxV x⟩)
  refine ⟨δ, hδ, fun p hp q hq hpq => ?_⟩
  obtain ⟨x, hx⟩ := h ⟨p, hp⟩ (mem_univ _)
  have hpV : (⟨p, hp⟩ : X) ∈ V x := hx (mem_ball_self hδ)
  have hqV : (⟨q, hq⟩ : X) ∈ V x := hx (by simpa [Subtype.dist_eq] using hpq)
  have hsub : closure ((↑) '' V x : Set ℂ) ⊆ closedBall (x : ℂ) (ε / 2) := by
    refine closure_minimal ?_ isClosed_closedBall
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_ball.1 (hVb x hy)).le
  refine ⟨closure ((↑) '' V x), closure_minimal ?_ hX.isClosed, isClosed_closure,
    ((hVc x).isPreconnected.image _ continuous_subtype_val.continuousOn).closure, subset_closure ⟨_, hpV, rfl⟩,
    subset_closure ⟨_, hqV, rfl⟩, fun z hz => ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  · have h1 := mem_closedBall.1 (hsub hz)
    have h2 := mem_closedBall.1 (hsub (subset_closure ⟨_, hpV, rfl⟩) : p ∈ closedBall (x : ℂ) (ε / 2))
    rw [mem_closedBall]
    linarith [dist_triangle_right z p (x : ℂ)]

/-! ### The conformal map and its inverse -/

section conformal

variable {f : ℂ → ℂ} {W : Set ℂ}

theorem image_open (hW : IsOpen W) (hWc : IsPreconnected W) (hf : DifferentiableOn ℂ f W) (hi : InjOn f W) {s : Set ℂ} (hs : s ⊆ W)
    (hso : IsOpen s) : IsOpen (f '' s) := by
  rcases (hf.analyticOnNhd hW).is_constant_or_isOpen hWc with ⟨w, hw⟩ | h
  · have h1 : s = ∅ := by
      by_contra hne
      obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hso z hz
      have h2 : z + (r / 2 : ℝ) ∈ s := hr' (by simp [abs_of_pos hr, abs_of_pos (half_pos hr), hr])
      have h3 := hi (hs h2) (hs hz) ((hw _ (hs h2)).trans (hw _ (hs hz)).symm)
      have h4 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h3
      have h5 : r / 2 = 0 := by exact_mod_cast h4
      linarith
    simp [h1]
  · exact h s hs hso

theorem inv_contOn (hW : IsOpen W) (hWc : IsPreconnected W) (hf : DifferentiableOn ℂ f W) (hi : InjOn f W) :
    ContinuousOn (Function.invFunOn f W) (f '' W) := by
  rintro _ ⟨z, hz, rfl⟩
  have hinv : ∀ z ∈ W, Function.invFunOn f W (f z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  rw [ContinuousWithinAt, hinv z hz, tendsto_def]
  intro V hV
  obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1 hV
  refine mem_nhdsWithin_of_mem_nhds (mem_of_superset
    ((image_open hW hWc hf hi inter_subset_left (hW.inter hOo)).mem_nhds ⟨z, ⟨hz, hzO⟩, rfl⟩) ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_preimage, hinv w hw.1]
  exact hO hw.2

/-- Limits of `f` at the boundary lie in the boundary of the image. -/
theorem limit_mem_frontier (hW : IsOpen W) (hWc : IsPreconnected W) (hf : DifferentiableOn ℂ f W) (hi : InjOn f W) {ι : Type*}
    {l : Filter ι} [l.NeBot] {w : ι → ℂ} {ζ p : ℂ} (hw : ∀ᶠ i in l, w i ∈ W) (hζ : ζ ∉ W) (h1 : Tendsto w l (𝓝 ζ))
    (h2 : Tendsto (fun i => f (w i)) l (𝓝 p)) : p ∈ frontier (f '' W) := by
  rw [(image_open hW hWc hf hi subset_rfl hW).frontier_eq]
  refine ⟨mem_closure_of_tendsto h2 (hw.mono fun i hi => ⟨_, hi, rfl⟩), ?_⟩
  rintro hp
  have h3 := (inv_contOn hW hWc hf hi p hp).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h2, hw.mono fun i hi => ⟨_, hi, rfl⟩⟩)
  have h4 : Tendsto w l (𝓝 (Function.invFunOn f W p)) :=
    h3.congr' (hw.mono fun i hiw => hi.leftInvOn_invFunOn hiw)
  rw [tendsto_nhds_unique h1 h4] at hζ
  exact hζ (Function.invFunOn_mem hp)

theorem det_mul (a : ℂ) : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

theorem area_eq (hW : IsOpen W) (hf : DifferentiableOn ℂ f W) (hi : InjOn f W) :
    ∫⁻ z in W, ‖deriv f z‖ₑ ^ 2 = volume (f '' W) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hW.measurableSet
    (fun z hz => ((hf.differentiableAt (hW.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi (fun _ => 1)
  rw [setLIntegral_one] at h
  rw [h]
  refine setLIntegral_congr_fun hW.measurableSet fun z _ => ?_
  simp only [det_mul, mul_one]
  rw [abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end conformal

/-! ### Wolff's length–area estimate -/

/-- The point `ρ e^{it}`. -/
noncomputable def arcPt (ρ t : ℝ) : ℂ := ρ * exp (t * I)

theorem arcPt_cont (ρ : ℝ) : Continuous (arcPt ρ) := by
  unfold arcPt
  fun_prop

/-- **Wolff's lemma**: if `h` is injective and holomorphic on the open set `W` with image of finite area, then arbitrarily small circles
about `0` meet `W` in arcs with short images. -/
theorem wolff {h : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hh : DifferentiableOn ℂ h W) (hi : InjOn h W) (hA : volume (h '' W) ≠ ⊤)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ ρ ∈ Ioo 0 r, ∫⁻ t in Ioo (-π) π, (arcPt ρ ⁻¹' W).indicator (fun t => ENNReal.ofReal ρ * ‖deriv h (arcPt ρ t)‖ₑ) t
      < ENNReal.ofReal δ := by
  by_contra hcon
  push Not at hcon
  have hmd : Measurable (deriv h) := measurable_deriv h
  -- the area in polar coordinates
  set F : ℂ → ℝ≥0∞ := W.indicator fun z => ‖deriv h z‖ₑ ^ 2 with hF
  have hFm : Measurable F := (hmd.enorm.pow_const 2).indicator hW.measurableSet
  have hptm : Measurable fun p : ℝ × ℝ => arcPt p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => arcPt p.1 p.2 := by
      unfold arcPt
      fun_prop
    exact this.measurable
  have h1 : ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ t in Ioo (-π) π, ENNReal.ofReal ρ * F (arcPt ρ t) = volume (h '' W) := by
    rw [← area_eq hW hh hi, ← lintegral_indicator hW.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
    rw [show (polarCoord.target : Set (ℝ × ℝ)) = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict, lintegral_prod]
    · refine lintegral_congr fun ρ => lintegral_congr fun t => ?_
      rw [smul_eq_mul, Complex.polarCoord_symm_apply]
      simp only [arcPt, hF, Complex.exp_mul_I]
      push_cast
      rfl
    · have : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (arcPt p.1 p.2) :=
        (measurable_fst.ennreal_ofReal).mul (hFm.comp hptm)
      refine this.aemeasurable.congr (Eventually.of_forall fun p => ?_)
      simp only [smul_eq_mul, Complex.polarCoord_symm_apply, arcPt, hF, Complex.exp_mul_I]
      push_cast
      rfl
  -- Cauchy–Schwarz on every circle
  have h2 : ∀ ρ ∈ Ioo 0 r, ENNReal.ofReal (δ ^ 2 / (2 * π)) * ENNReal.ofReal ρ⁻¹
      ≤ ∫⁻ t in Ioo (-π) π, ENNReal.ofReal ρ * F (arcPt ρ t) := by
    intro ρ hρ
    set u : ℝ → ℝ≥0∞ := (arcPt ρ ⁻¹' W).indicator fun t => ‖deriv h (arcPt ρ t)‖ₑ with hu
    have hum : Measurable u := (hmd.comp (arcPt_cont ρ).measurable).enorm.indicator ((arcPt_cont ρ).measurable hW.measurableSet)
    have h3 : ENNReal.ofReal δ ≤ ENNReal.ofReal ρ * ∫⁻ t in Ioo (-π) π, u t := by
      rw [← lintegral_const_mul _ hum]
      refine (hcon ρ hρ).trans (lintegral_mono fun t => ?_)
      by_cases ht : t ∈ arcPt ρ ⁻¹' W
      · simp only [hu, indicator_of_mem ht]
        exact le_rfl
      · simp only [hu, indicator_of_notMem ht]
        exact zero_le
    have h4 : (∫⁻ t in Ioo (-π) π, u t) ^ 2 ≤ ENNReal.ofReal (2 * π) * ∫⁻ t in Ioo (-π) π, u t ^ 2 := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (-π) π)) Real.HolderConjugate.two_two
        (aemeasurable_const (b := (1 : ℝ≥0∞))) hum.aemeasurable
      simp only [Pi.mul_apply, one_mul, one_pow, ENNReal.one_rpow, lintegral_one, ENNReal.rpow_two, Measure.restrict_apply_univ,
        Real.volume_Ioo] at h
      have e : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      have h' := pow_le_pow_left' h 2
      rw [mul_pow, e, e] at h'
      rwa [show π - -π = 2 * π by ring] at h'
    have h5 : ∀ t, F (arcPt ρ t) = u t ^ 2 := fun t => by
      by_cases ht : arcPt ρ t ∈ W
      · rw [hF, hu, indicator_of_mem ht, indicator_of_mem (show t ∈ arcPt ρ ⁻¹' W from ht)]
      · rw [hF, hu, indicator_of_notMem ht, indicator_of_notMem (show t ∉ arcPt ρ ⁻¹' W from ht)]
        simp
    simp only [h5]
    rw [lintegral_const_mul _ (hum.pow_const 2)]
    have h6 := pow_le_pow_left' h3 2
    rw [mul_pow] at h6
    have h7 : ENNReal.ofReal δ ^ 2 ≤ ENNReal.ofReal ρ ^ 2 * (ENNReal.ofReal (2 * π) * ∫⁻ t in Ioo (-π) π, u t ^ 2) :=
      h6.trans (by gcongr)
    calc ENNReal.ofReal (δ ^ 2 / (2 * π)) * ENNReal.ofReal ρ⁻¹
        = ENNReal.ofReal δ ^ 2 * ENNReal.ofReal ((2 * π)⁻¹ * ρ⁻¹) := by
          rw [← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal ρ ^ 2 * (ENNReal.ofReal (2 * π) * ∫⁻ t in Ioo (-π) π, u t ^ 2) * ENNReal.ofReal ((2 * π)⁻¹ * ρ⁻¹) := by
          gcongr
      _ = ENNReal.ofReal ρ * (∫⁻ t in Ioo (-π) π, u t ^ 2) *
            (ENNReal.ofReal ρ * ENNReal.ofReal (2 * π) * ENNReal.ofReal ((2 * π)⁻¹ * ρ⁻¹)) := by ring
      _ = ENNReal.ofReal ρ * ∫⁻ t in Ioo (-π) π, u t ^ 2 := by
          rw [← ENNReal.ofReal_mul hρ.1.le, ← ENNReal.ofReal_mul (by have := hρ.1; positivity)]
          have : ρ * (2 * π) * ((2 * π)⁻¹ * ρ⁻¹) = 1 := by
            have := hρ.1.ne'
            field_simp
          rw [this, ENNReal.ofReal_one, mul_one]
  -- `∫ dρ/ρ` diverges
  have hc : 0 < δ ^ 2 / (2 * π) := by positivity
  have h3 : ENNReal.ofReal (δ ^ 2 / (2 * π)) * ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal ρ⁻¹ ≤ volume (h '' W) := by
    rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo h2).trans ?_
    exact lintegral_mono_set fun ρ hρ => hρ.1
  have h4 : ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal ρ⁻¹ ≠ ⊤ := fun e => by
    rw [e, ENNReal.mul_top (by simpa using hc)] at h3
    exact hA (top_le_iff.1 h3)
  have h5 : IntegrableOn (fun ρ : ℝ => ρ⁻¹) (Ioo 0 r) := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.2 h4
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      exact inv_nonneg.2 hρ.1.le
  have h6 : IntervalIntegrable (fun ρ : ℝ => ρ⁻¹) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]
    exact h5
  rcases intervalIntegrable_inv_iff.1 h6 with h7 | h7
  · exact hr.ne h7
  · exact h7 left_mem_uIcc

/-! ### Short crosscuts -/

theorem pt_mem {ρ t : ℝ} (hρ : 0 < ρ) : arcPt ρ t ∈ ball (1 : ℂ) 1 ↔ ρ < 2 * Real.cos t := by
  have h1 : ‖arcPt ρ t - 1‖ ^ 2 = ρ ^ 2 - 2 * ρ * Real.cos t + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (arcPt ρ t - 1).re = ρ * Real.cos t - 1 := by simp [arcPt, Complex.exp_ofReal_mul_I_re]
    have him : (arcPt ρ t - 1).im = ρ * Real.sin t := by simp [arcPt, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [mem_ball, dist_eq_norm, ← sq_lt_one_iff₀ (norm_nonneg _), h1]
  constructor
  · intro h
    by_contra h'
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') hρ.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hρ]

/-- For the disc `W` of radius `1` about `1`, the image of a small arc `|w| = ρ` in `W` is a curve with two ends on the boundary of the
image, of small diameter. -/
theorem short_arc {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 1 1)) (hi : InjOn h (ball 1 1))
    (hb : Bornology.IsBounded (h '' ball 1 1)) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ ρ ∈ Ioo 0 r, ∃ T : Set ℂ, ∃ p q : ℂ, IsClosed T ∧ p ∈ frontier (h '' ball 1 1) ∧ q ∈ frontier (h '' ball 1 1) ∧
      T ∩ frontier (h '' ball 1 1) ⊆ {p, q} ∧ T ⊆ closedBall p δ ∧ dist q p < δ ∧ (∀ w ∈ ball (1 : ℂ) 1, ‖w‖ = ρ → h w ∈ T) := by
  have hWo : IsOpen (ball (1 : ℂ) 1) := isOpen_ball
  have hWc : IsPreconnected (ball (1 : ℂ) 1) := (convex_ball _ _).isPreconnected
  obtain ⟨ρ, hρ, hlen⟩ := wolff hWo hh hi hb.measure_lt_top.ne hδ (lt_min hr one_pos)
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := hρ.2.trans_le (min_le_right _ _)
  -- the parameter interval
  set β : ℝ := Real.arccos (ρ / 2) with hβ
  have hcosβ : Real.cos β = ρ / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hβ0 : 0 < β := Real.arccos_pos.2 (by linarith)
  have hβπ : β < π := by
    have : β ≤ π / 2 := Real.arccos_le_pi_div_two.2 (by linarith)
    linarith [Real.pi_pos]
  have hmem : ∀ t ∈ Ioo (-π) π, (arcPt ρ t ∈ ball (1 : ℂ) 1 ↔ t ∈ Ioo (-β) β) := by
    intro t ht
    rw [pt_mem hρ0]
    have h1 : ρ < 2 * Real.cos t ↔ Real.cos β < Real.cos |t| := by
      rw [hcosβ, Real.cos_abs]
      constructor <;> intro h <;> linarith
    rw [h1, Real.strictAntiOn_cos.lt_iff_gt ⟨hβ0.le, hβπ.le⟩ ⟨abs_nonneg t, (abs_lt.2 ⟨ht.1, ht.2⟩).le⟩, abs_lt]
    rfl
  have hsub : Ioo (-β) β ⊆ Ioo (-π) π := Ioo_subset_Ioo (by linarith) hβπ.le
  -- the derivative of `t ↦ h (ρ e^{it})`
  set g : ℝ → ℂ := (Ioo (-β) β).indicator fun t => deriv h (arcPt ρ t) * (arcPt ρ t * I) with hg
  have hptn : ∀ t, ‖arcPt ρ t‖ = ρ := fun t => by simp [arcPt, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0]
  have hgm : Measurable g :=
    (((measurable_deriv h).comp (arcPt_cont ρ).measurable).mul ((arcPt_cont ρ).measurable.mul_const _)).indicator measurableSet_Ioo
  have hgl : ∫⁻ t, ‖g t‖ₑ < ENNReal.ofReal δ := by
    refine lt_of_le_of_lt (le_of_eq ?_) hlen
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (-β) β
    · rw [indicator_of_mem (hsub ht), indicator_of_mem (show t ∈ arcPt ρ ⁻¹' ball 1 1 from (hmem t (hsub ht)).2 ht), hg,
        indicator_of_mem ht, enorm_mul, enorm_mul, mul_comm]
      congr 1
      rw [← ofReal_norm, ← ofReal_norm, hptn, norm_I, ENNReal.ofReal_one, mul_one]
    · rw [hg, indicator_of_notMem ht, enorm_zero]
      by_cases ht' : t ∈ Ioo (-π) π
      · rw [indicator_of_mem ht', indicator_of_notMem (show t ∉ arcPt ρ ⁻¹' ball 1 1 from fun h' => ht ((hmem t ht').1 h'))]
      · rw [indicator_of_notMem ht']
  have hgi : Integrable g := ⟨hgm.aestronglyMeasurable, hgl.trans ENNReal.ofReal_lt_top⟩
  -- the continuous extension of `t ↦ h (ρ e^{it})`
  set G : ℝ → ℂ := fun t => h (arcPt ρ 0) + ∫ s in (0 : ℝ)..t, g s with hG
  have hGc : Continuous G := continuous_const.add (hgi.continuous_primitive 0)
  have hGh : ∀ t ∈ Ioo (-β) β, G t = h (arcPt ρ t) := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Ioo (-β) β := ⟨by linarith, hβ0⟩
    have hs : uIcc 0 t ⊆ Ioo (-β) β := ordConnected_Ioo.uIcc_subset h0 ht
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s : ℝ => h (arcPt ρ s)) (g s) s := by
      intro s hs'
      have h1 := hs hs'
      have h2 : HasDerivAt (fun s : ℝ => arcPt ρ s) (arcPt ρ s * I) s := by
        have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) (1 * I) s := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
        have h4 := (h3.cexp).const_mul (ρ : ℂ)
        exact h4.congr_deriv (by simp only [arcPt]; ring)
      have h3 := ((hh.differentiableAt (hWo.mem_nhds ((hmem s (hsub h1)).2 h1))).hasDerivAt).comp s h2
      rw [hg, indicator_of_mem h1]
      exact h3
    simp only [hG]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hgi.intervalIntegrable]
    ring
  have hGd : ∀ s t, dist (G s) (G t) < δ := by
    intro s t
    have h1 : G s - G t = ∫ x in t..s, g x := by
      simp only [hG]
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hgi.intervalIntegrable hgi.intervalIntegrable]
    rw [dist_eq_norm, h1, ← ENNReal.ofReal_lt_ofReal_iff hδ, ofReal_norm]
    refine lt_of_le_of_lt ?_ hgl
    rw [← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_le_lintegral _ _)
  -- the two ends
  have hend : ∀ t₀, |t₀| = β → G t₀ ∈ frontier (h '' ball 1 1) := by
    intro t₀ ht₀
    have hcl : t₀ ∈ closure (Ioo (-β) β) := by
      rw [closure_Ioo (by linarith), mem_Icc, ← abs_le]
      exact ht₀.le
    have : (𝓝[Ioo (-β) β] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hio : t₀ ∈ Ioo (-π) π := abs_lt.1 (ht₀ ▸ hβπ)
    refine limit_mem_frontier (l := 𝓝[Ioo (-β) β] t₀) (w := arcPt ρ) (ζ := arcPt ρ t₀) hWo hWc hh hi ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hmem t (hsub ht)).2 ht
    · rw [hmem t₀ hio, mem_Ioo, ← abs_lt, ht₀]
      exact lt_irrefl _
    · exact (arcPt_cont ρ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · refine (hGc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hGh t ht
  refine ⟨ρ, ⟨hρ0, hρ.2.trans_le (min_le_left _ _)⟩, G '' Icc (-β) β, G (-β), G β, (isCompact_Icc.image hGc).isClosed,
    hend _ (by rw [abs_neg, abs_of_pos hβ0]), hend _ (abs_of_pos hβ0), ?_, ?_, hGd _ _, ?_⟩
  · rintro _ ⟨⟨t, ht, rfl⟩, hfr⟩
    rcases eq_or_lt_of_le ht.1 with e | h1
    · exact Or.inl (by rw [e])
    · rcases eq_or_lt_of_le ht.2 with e | h2
      · exact Or.inr (by rw [e]; rfl)
      · exfalso
        rw [(image_open hWo hWc hh hi subset_rfl hWo).frontier_eq, hGh t ⟨h1, h2⟩] at hfr
        exact hfr.2 ⟨_, (hmem t (hsub ⟨h1, h2⟩)).2 ⟨h1, h2⟩, rfl⟩
  · rintro _ ⟨t, _, rfl⟩
    exact (hGd _ _).le
  · intro w hw hwρ
    have e : arcPt ρ (arg w) = w := by
      rw [arcPt, ← hwρ]
      exact Complex.norm_mul_exp_arg_mul_I w
    have h1 : arg w ∈ Ioo (-π) π := by
      refine ⟨neg_pi_lt_arg w, lt_of_le_of_ne (arg_le_pi w) fun e' => ?_⟩
      have h2 : ρ < 2 * Real.cos (arg w) := (pt_mem hρ0).1 (by rwa [e])
      rw [e', Real.cos_pi] at h2
      linarith
    have h2 : arg w ∈ Ioo (-β) β := (hmem _ h1).1 (by rwa [e])
    exact ⟨arg w, Ioo_subset_Icc_self h2, by rw [hGh _ h2, e]⟩

/-- Near the boundary point `0` of the disc about `1` the map `h` varies little. -/
theorem small_osc {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 1 1)) (hi : InjOn h (ball 1 1))
    (hb : Bornology.IsBounded (h '' ball 1 1)) (hL : LocallyConnectedSpace (frontier (h '' ball 1 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ w ∈ ball (1 : ℂ) 1, ∀ w' ∈ ball (1 : ℂ) 1, ‖w‖ < ρ → ‖w'‖ < ρ → dist (h w) (h w') ≤ ε := by
  have hWo : IsOpen (ball (1 : ℂ) 1) := isOpen_ball
  have hWc : IsPreconnected (ball (1 : ℂ) 1) := (convex_ball _ _).isPreconnected
  have hGo : IsOpen (h '' ball 1 1) := image_open hWo hWc hh hi subset_rfl hWo
  have h1W : (1 : ℂ) ∈ ball (1 : ℂ) 1 := mem_ball_self one_pos
  have h1G : h 1 ∈ h '' ball 1 1 := ⟨1, h1W, rfl⟩
  obtain ⟨d, hd, hd'⟩ := Metric.isOpen_iff.1 hGo _ h1G
  set η : ℝ := min (ε / 2) (d / 2) with hη
  have hη0 : 0 < η := lt_min (half_pos hε) (half_pos hd)
  have hX : IsCompact (frontier (h '' ball 1 1)) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨δ, hδ, hδ'⟩ := small_continuum hX hL hη0
  obtain ⟨ρ, hρ, T, p, q, hT, hp, hq, hTfr, hTb, hpq, hcirc⟩ := short_arc hh hi hb (lt_min hδ hη0) one_pos
  obtain ⟨E, hEX, hE, hEc, hpE, hqE, hEb⟩ := hδ' p hp q hq (hpq.trans_le (min_le_left _ _))
  have key : ∀ w ∈ ball (1 : ℂ) 1, ‖w‖ < ρ → h w ∈ closedBall p η := by
    intro w hw hwρ
    by_contra hout
    have h1out : h 1 ∉ closedBall p η := by
      intro h1
      have h2 : p ∈ ball (h 1) d := by
        rw [mem_ball, dist_comm]
        have := min_le_right (ε / 2) (d / 2)
        have h3 := mem_closedBall.1 h1
        linarith
      rw [hGo.frontier_eq] at hp
      exact hp.2 (hd' h2)
    obtain ⟨S, hSG, hSc, hST, h1S, hwS⟩ := not_separated hGo (hWc.image _ hh.continuousOn) hb hE hEc hEX hT
      (hTfr.trans (by
        rintro x (rfl | rfl)
        · exact hpE
        · exact hqE)) hη0.le
      (union_subset hEb (hTb.trans (closedBall_subset_closedBall (min_le_right _ _)))) h1G ⟨w, hw, rfl⟩ h1out hout
    have h3 : IsPreconnected (Function.invFunOn h (ball 1 1) '' S) := hSc.image _ ((inv_contOn hWo hWc hh hi).mono hSG)
    have hinv : ∀ z ∈ ball (1 : ℂ) 1, Function.invFunOn h (ball 1 1) (h z) = z := fun z hz => hi.leftInvOn_invFunOn hz
    have h4 : ∀ z ∈ Function.invFunOn h (ball 1 1) '' S, ‖z‖ ≠ ρ := by
      rintro _ ⟨s, hs, rfl⟩ e
      obtain ⟨z, hz, rfl⟩ := hSG hs
      rw [hinv z hz] at e
      exact Set.disjoint_left.1 hST hs (hcirc z hz e)
    have h5 : ρ < ‖w‖ := h3.lt_of_ne continuous_norm.continuousOn h4 ⟨1, ⟨h 1, h1S, hinv 1 h1W⟩, by simpa using hρ.2⟩
      ⟨h w, hwS, hinv w hw⟩
    exact lt_asymm h5 hwρ
  refine ⟨ρ, hρ.1, fun w hw w' hw' hwρ hwρ' => ?_⟩
  have h1 := mem_closedBall.1 (key w hw hwρ)
  have h2 := mem_closedBall.1 (key w' hw' hwρ')
  have h3 := min_le_left (ε / 2) (d / 2)
  linarith [dist_triangle_right (h w) (h w') p]

/-- **Carathéodory's continuity theorem.** -/
theorem caratheodory : Caratheodory := by
  intro f hf hi hb hL
  have hlim : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∃ y, Tendsto f (𝓝[ball 0 1] ζ) (𝓝 y) := by
    intro ζ hζ
    by_cases hζ1 : ζ ∈ ball (0 : ℂ) 1
    · exact ⟨f ζ, hf.continuousOn ζ hζ1⟩
    have hζn : ‖ζ‖ = 1 := le_antisymm (by simpa using hζ) (by simpa using hζ1)
    have hζ0 : ζ ≠ 0 := fun e => by simp [e] at hζn
    -- turn the disc so that `ζ` becomes `0`
    set φ : ℂ → ℂ := fun w => ζ * (1 - w) with hφ
    have hφm : ∀ w, φ w ∈ ball (0 : ℂ) 1 ↔ w ∈ ball (1 : ℂ) 1 := fun w => by
      rw [mem_ball_zero_iff, hφ, norm_mul, hζn, one_mul, mem_ball, dist_comm, dist_eq_norm]
    have hφi : Function.Injective φ := fun w w' e => by
      have := mul_left_cancel₀ hζ0 e
      linear_combination -this
    have hφim : φ '' ball 1 1 = ball 0 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hφm w).2 hw
      · intro hz
        have e : φ (1 - z / ζ) = z := by
          simp only [hφ]
          field_simp
          ring
        exact ⟨1 - z / ζ, (hφm _).1 (by rwa [e]), e⟩
    have him : (f ∘ φ) '' ball 1 1 = f '' ball 0 1 := by rw [image_comp, hφim]
    have hd : DifferentiableOn ℂ (f ∘ φ) (ball 1 1) :=
      hf.comp (by fun_prop) fun w hw => (hφm w).2 hw
    have hi' : InjOn (f ∘ φ) (ball 1 1) := fun w hw w' hw' e => hφi (hi ((hφm w).2 hw) ((hφm w').2 hw') e)
    have hosc := fun ε hε => small_osc (ε := ε) hd hi' (by rwa [him]) (by rwa [him]) hε
    have : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
      exact hζ
    have hC : Cauchy (map f (𝓝[ball (0 : ℂ) 1] ζ)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨ρ, hρ, h⟩ := hosc (ε / 2) (half_pos hε)
      refine ⟨f '' (ball ζ ρ ∩ ball 0 1), image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ hρ)) self_mem_nhdsWithin), ?_⟩
      have h1 : ∀ z ∈ ball ζ ρ ∩ ball 0 1, ∃ w ∈ ball (1 : ℂ) 1, ‖w‖ < ρ ∧ φ w = z := by
        rintro z ⟨hz, hz1⟩
        obtain ⟨w, hw, rfl⟩ := hφim.symm ▸ hz1
        refine ⟨w, hw, ?_, rfl⟩
        rw [mem_ball, dist_eq_norm] at hz
        have : φ w - ζ = -(ζ * w) := by
          simp only [hφ]
          ring
        rwa [this, norm_neg, norm_mul, hζn, one_mul] at hz
      rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
      obtain ⟨w, hw, hwρ, rfl⟩ := h1 z hz
      obtain ⟨w', hw', hwρ', rfl⟩ := h1 z' hz'
      exact lt_of_le_of_lt (h w hw w' hw' hwρ hwρ') (half_lt_self hε)
    exact CompleteSpace.complete hC
  refine ⟨extendFrom (ball 0 1) f, continuousOn_extendFrom (by rw [closure_ball _ one_ne_zero]) hlim, fun z hz => ?_⟩
  exact extendFrom_eq (subset_closure hz) (hf.continuousOn z hz)

end Gasket
