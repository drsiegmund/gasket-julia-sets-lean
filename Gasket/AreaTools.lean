import Gasket.CaratheodoryProof
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Area estimates for holomorphic functions of bounded valence
-/

namespace Gasket

open Complex Function Set Filter Topology MeasureTheory Metric
open scoped ENNReal Real

/-! ### The change of variables with multiplicity -/

section image

variable {G : ℂ → ℂ} {D : Set ℂ}

/-- the noncritical points of a holomorphic function are covered by countably many disjoint measurable sets on which it is injective -/
theorem exists_pieces (hD : IsOpen D) (hG : DifferentiableOn ℂ G D) :
    ∃ A : ℕ → Set ℂ, (∀ k, MeasurableSet (A k)) ∧ Pairwise (Disjoint on A) ∧ (∀ k, InjOn G (A k)) ∧ (∀ k, A k ⊆ D) ∧
      ⋃ k, A k = {z ∈ D | deriv G z ≠ 0} := by
  have hcd : ContinuousOn (deriv G) D := (hG.deriv hD).continuousOn
  have hDo : IsOpen {z ∈ D | deriv G z ≠ 0} := hcd.isOpen_inter_preimage hD isOpen_ne
  have h1 : ∀ z ∈ {z ∈ D | deriv G z ≠ 0}, ∃ U, IsOpen U ∧ z ∈ U ∧ InjOn G U := by
    rintro z ⟨hz, hz'⟩
    have h2 : HasStrictDerivAt G (deriv G z) z := (hG.analyticAt (hD.mem_nhds hz)).hasStrictDerivAt
    have h3 := h2.hasStrictFDerivAt_equiv hz'
    have h4 := (HasStrictFDerivAt.toOpenPartialHomeomorph _ h3).injOn
    rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe h3] at h4
    exact ⟨_, (HasStrictFDerivAt.toOpenPartialHomeomorph _ h3).open_source, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source h3, h4⟩
  choose! U hUo hzU hUi using h1
  obtain ⟨t, htD, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U) (s := {z ∈ D | deriv G z ≠ 0})
    fun z hz => mem_nhdsWithin_of_mem_nhds ((hUo z hz).mem_nhds (hzU z hz))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ _ _ => disjoint_bot_left, fun _ => injOn_empty _, fun _ => empty_subset _, ?_⟩
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hcov ⊢
    exact (subset_empty_iff.1 hcov).symm
  obtain ⟨e, he⟩ := htc.exists_eq_range hne
  have het : ∀ k, e k ∈ t := fun k => he ▸ mem_range_self k
  refine ⟨disjointed fun k => U (e k) ∩ {z ∈ D | deriv G z ≠ 0}, fun k => ?_, disjoint_disjointed _, fun k => ?_, fun k => ?_, ?_⟩
  · exact MeasurableSet.disjointed (fun k => ((hUo _ (htD (het k))).inter hDo).measurableSet) k
  · exact (hUi _ (htD (het k))).mono ((disjointed_subset _ k).trans inter_subset_left)
  · exact (disjointed_subset _ k).trans (inter_subset_right.trans fun z hz => hz.1)
  · rw [iUnion_disjointed]
    refine subset_antisymm (iUnion_subset fun k => inter_subset_right) fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    rw [he] at hx
    obtain ⟨k, rfl⟩ := hx
    exact mem_iUnion.2 ⟨k, hzx, hz⟩

theorem piece_eq (hD : IsOpen D) (hG : DifferentiableOn ℂ G D) {A : Set ℂ} (hA : MeasurableSet A) (hAD : A ⊆ D) (hi : InjOn G A) (h : ℂ → ℝ≥0∞) :
    ∫⁻ z in G '' A, h z = ∫⁻ z in A, ‖deriv G z‖ₑ ^ 2 * h (G z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
    (fun z hz => ((hG.differentiableAt (hD.mem_nhds (hAD hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi]
  refine setLIntegral_congr_fun hA fun z _ => ?_
  simp only [det_mul]
  rw [abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **valence at most `N`** -/
def ValLe (G : ℂ → ℂ) (D : Set ℂ) (N : ℕ) : Prop := ∀ w, (D ∩ G ⁻¹' {w}).encard ≤ N

/-- the area with multiplicity is at most `N` times the area of the image -/
theorem area_le_mul (hD : IsOpen D) (hG : DifferentiableOn ℂ G D) {N : ℕ} (hN : ValLe G D N) :
    ∫⁻ z in D, ‖deriv G z‖ₑ ^ 2 ≤ N * volume (G '' D) := by
  obtain ⟨A, hAm, hAd, hAi, hAD, hAU⟩ := exists_pieces hD hG
  have h1 : ∫⁻ z in D, ‖deriv G z‖ₑ ^ 2 = ∫⁻ z in ⋃ k, A k, ‖deriv G z‖ₑ ^ 2 := by
    have hUm : MeasurableSet (⋃ k, A k) := MeasurableSet.iUnion hAm
    have hUD : (⋃ k, A k) ⊆ D := iUnion_subset hAD
    rw [← lintegral_inter_add_sdiff _ D hUm, inter_eq_self_of_subset_right hUD]
    have h2 : ∫⁻ z in D \ ⋃ k, A k, ‖deriv G z‖ₑ ^ 2 = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) (MeasurableSet.diff hD.measurableSet hUm) fun z hz => ?_]
      · simp
      · have h3 : deriv G z = 0 := by
          by_contra h3
          exact hz.2 (hAU ▸ ⟨hz.1, h3⟩)
        simp [h3]
    rw [h2, add_zero]
  have hme : ∀ k, MeasurableSet (G '' A k) := fun k => (hAm k).image_of_continuousOn_injOn (hG.continuousOn.mono (hAD k)) (hAi k)
  have h3 : ∀ k, ∫⁻ z in A k, ‖deriv G z‖ₑ ^ 2 = ∫⁻ w in G '' D, (G '' A k).indicator 1 w := by
    intro k
    have h4 := piece_eq hD hG (hAm k) (hAD k) (hAi k) fun _ => 1
    simp only [mul_one] at h4
    rw [← h4, lintegral_indicator_one (hme k), Measure.restrict_apply (hme k), inter_eq_self_of_subset_left (image_mono (hAD k)), setLIntegral_one]
  rw [h1, lintegral_iUnion hAm hAd]
  simp only [h3]
  rw [← lintegral_tsum fun k => (measurable_one.indicator (hme k)).aemeasurable]
  calc ∫⁻ w in G '' D, ∑' k, (G '' A k).indicator 1 w ≤ ∫⁻ w in G '' D, N := by
        refine lintegral_mono fun w => ?_
        refine ENNReal.tsum_le_of_sum_range_le ?_ |>.trans le_rfl
        intro j
        classical
        have h5 : ∑ k ∈ Finset.range j, (G '' A k).indicator (1 : ℂ → ℝ≥0∞) w = ((Finset.range j).filter fun k => w ∈ G '' A k).card := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : w ∈ G '' A k <;> simp [hk]
        rw [h5, Nat.cast_le]
        have h6 : ∀ k ∈ (Finset.range j).filter fun k => w ∈ G '' A k, ∃ z ∈ A k, G z = w := fun k hk => (Finset.mem_filter.1 hk).2
        choose! z hz hzw using h6
        have h7 : InjOn z ((Finset.range j).filter fun k => w ∈ G '' A k) := by
          intro a ha b hb hab
          by_contra hne
          exact Set.disjoint_left.1 (hAd hne) (hz a ha) (hab ▸ hz b hb)
        have h8 : (((Finset.range j).filter fun k => w ∈ G '' A k).image z : Set ℂ) ⊆ D ∩ G ⁻¹' {w} := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
          exact ⟨hAD k (hz k hk), hzw k hk⟩
        have h9 := (encard_le_encard h8).trans (hN w)
        rw [encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn h7] at h9
        exact_mod_cast h9
    _ = N * volume (G '' D) := by rw [setLIntegral_const]

/-- an integral over the image is at most the integral over the domain -/
theorem lintegral_image_le (hD : IsOpen D) (hG : DifferentiableOn ℂ G D) (h : ℂ → ℝ≥0∞) :
    ∫⁻ z in G '' D, h z ≤ ∫⁻ z in D, ‖deriv G z‖ₑ ^ 2 * h (G z) := by
  obtain ⟨A, hAm, hAd, hAi, hAD, hAU⟩ := exists_pieces hD hG
  have h0 : volume (G '' {z ∈ D | deriv G z = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz => ((hG.differentiableAt (hD.mem_nhds hz.1)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) fun z hz => ?_
    rw [det_mul, hz.2]; simp
  have h1 : G '' D ⊆ G '' {z ∈ D | deriv G z = 0} ∪ ⋃ k, G '' A k := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h2 : deriv G z = 0
    · exact Or.inl ⟨z, ⟨hz, h2⟩, rfl⟩
    · have h3 : z ∈ ⋃ k, A k := hAU ▸ ⟨hz, h2⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 h3
      exact Or.inr (mem_iUnion.2 ⟨k, z, hk, rfl⟩)
  calc ∫⁻ z in G '' D, h z ≤ ∫⁻ z in G '' {z ∈ D | deriv G z = 0} ∪ ⋃ k, G '' A k, h z := lintegral_mono_set h1
    _ ≤ (∫⁻ z in G '' {z ∈ D | deriv G z = 0}, h z) + ∫⁻ z in ⋃ k, G '' A k, h z := lintegral_union_le _ _ _
    _ ≤ 0 + ∑' k, ∫⁻ z in G '' A k, h z := by
        refine add_le_add (le_of_eq ?_) (lintegral_iUnion_le _ _)
        exact setLIntegral_measure_zero _ _ h0
    _ = ∑' k, ∫⁻ z in A k, ‖deriv G z‖ₑ ^ 2 * h (G z) := by
        rw [zero_add]
        exact tsum_congr fun k => piece_eq hD hG (hAm k) (hAD k) (hAi k) h
    _ = ∫⁻ z in ⋃ k, A k, ‖deriv G z‖ₑ ^ 2 * h (G z) := (lintegral_iUnion hAm hAd _).symm
    _ ≤ _ := lintegral_mono_set (iUnion_subset hAD)

end image

/-! ### The mean value estimate -/

theorem circle_mean {g : ℂ → ℂ} {a : ℂ} {r ρ : ℝ} (hg : DifferentiableOn ℂ g (ball a r)) (hρ : 0 < ρ) (hρr : ρ < r) :
    ENNReal.ofReal (2 * π) * ‖g a‖ₑ ^ 2 ≤ ∫⁻ θ in Ioo (-π) π, ‖g (a + ρ * exp (θ * I))‖ₑ ^ 2 := by
  have hsub : closedBall a |ρ| ⊆ ball a r := by rw [abs_of_pos hρ]; exact closedBall_subset_ball hρr
  have h1 : Real.circleAverage (fun z => g z ^ 2) a ρ = g a ^ 2 :=
    circleAverage_of_differentiable_on_off_countable countable_empty ((hg.pow 2).continuousOn.mono hsub) fun z hz =>
      (hg.pow 2).differentiableAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz.1)))
  have hper : Periodic (fun θ : ℝ => g (circleMap a ρ θ) ^ 2) (2 * π) := fun θ => by
    beta_reduce; rw [periodic_circleMap a ρ θ]
  have h2 : ∫ θ in (0 : ℝ)..2 * π, g (circleMap a ρ θ) ^ 2 = ∫ θ in (-π)..π, g (circleMap a ρ θ) ^ 2 := by
    have := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at this
    exact this
  have h3 : ((2 * π : ℝ) : ℂ) * g a ^ 2 = ∫ θ in Ioo (-π) π, g (circleMap a ρ θ) ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← h2, ← h1, Real.circleAverage, real_smul, ← mul_assoc]
    have : (2 * π : ℝ) ≠ 0 := by positivity
    rw [← ofReal_mul, mul_inv_cancel₀ this, ofReal_one, one_mul]
  have h4 : ‖((2 * π : ℝ) : ℂ) * g a ^ 2‖ₑ = ENNReal.ofReal (2 * π) * ‖g a‖ₑ ^ 2 := by
    rw [enorm_mul, enorm_pow]
    congr 1
    rw [← ofReal_norm, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← h4, h3]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun θ => ?_
  rw [enorm_pow]; rfl

/-- `|g(a)|² r² ≤ ∫ |g|²` over the disc of radius `r` about `a` -/
theorem area_mean {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball a r)) :
    ENNReal.ofReal (r ^ 2) * ‖g a‖ₑ ^ 2 ≤ ∫⁻ z in ball a r, ‖g z‖ₑ ^ 2 := by
  -- integrate over the circles
  have h1 : ∫⁻ z in ball a r, ‖g z‖ₑ ^ 2 = ∫⁻ z, (ball (0 : ℂ) r).indicator (fun z => ‖g (a + z)‖ₑ ^ 2) z := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self _ a]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hz, indicator_of_mem]
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hz
    · rw [indicator_of_notMem hz, indicator_of_notMem]
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact fun h => hz (mem_ball_zero_iff.2 h)
  rw [h1, ← Complex.lintegral_comp_polarCoord_symm]
  have hcont : ContinuousOn (fun z => ‖g (a + z)‖ₑ ^ 2) (ball (0 : ℂ) r) := by
    refine (ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn (hg.continuousOn.comp (by fun_prop) fun z hz => ?_))
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hz
  have hmeas : Measurable ((ball (0 : ℂ) r).indicator fun z => ‖g (a + z)‖ₑ ^ 2) := by
    refine measurable_of_restrict_of_restrict_compl (s := ball (0 : ℂ) r) measurableSet_ball ?_ ?_
    · have h2 := (continuousOn_iff_continuous_domRestrict.1 hcont).measurable
      have h3 : (ball (0 : ℂ) r).domRestrict ((ball (0 : ℂ) r).indicator fun z => ‖g (a + z)‖ₑ ^ 2) = (ball (0 : ℂ) r).domRestrict fun z => ‖g (a + z)‖ₑ ^ 2 := by
        funext z; exact indicator_of_mem z.2 _
      rw [h3]; exact h2
    · have h3 : (ball (0 : ℂ) r)ᶜ.domRestrict ((ball (0 : ℂ) r).indicator fun z => ‖g (a + z)‖ₑ ^ 2) = fun _ => 0 := by
        funext z; exact indicator_of_notMem z.2 _
      rw [h3]; exact measurable_const
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hsymm : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  rw [lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • (ball (0 : ℂ) r).indicator (fun z => ‖g (a + z)‖ₑ ^ 2) (Complex.polarCoord.symm p)) (((measurable_fst.ennreal_ofReal).smul (hmeas.comp hsymm)).aemeasurable)]
  have h2 : ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal ρ * (ENNReal.ofReal (2 * π) * ‖g a‖ₑ ^ 2) ≤
      ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ • (ball (0 : ℂ) r).indicator (fun z => ‖g (a + z)‖ₑ ^ 2) (Complex.polarCoord.symm (ρ, θ)) := by
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo 0 r ⊆ Ioi 0))
    refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
    simp only [smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    refine (circle_mean hg hρ.1 hρ.2).trans (le_of_eq (lintegral_congr fun θ => ?_))
    have h3 : Complex.polarCoord.symm (ρ, θ) = ρ * exp (θ * I) := by
      rw [Complex.polarCoord_symm_apply, exp_mul_I]; push_cast; rfl
    rw [h3, indicator_of_mem]
    rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hρ.1.le]
    exact hρ.2
  refine le_trans ?_ h2
  rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
  have h4 : ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal ρ = ENNReal.ofReal (r ^ 2 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x ^ 2 / 2) (f' := fun x => x) (fun x _ => ?_) (continuous_id.intervalIntegrable _ _)]
      · simp
      · exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by simp)
    · exact (continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ using hρ.1.le
  rw [h4, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  nlinarith [Real.pi_gt_three, sq_nonneg r]

/-- **The oscillation of a function of valence `≤ N`** in a smaller disc is bounded by the area of its image. -/
theorem osc_le {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {N : ℕ} (hN : ValLe G (ball 0 1) N) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : volume (G '' ball 0 1) ≤ ENNReal.ofReal A) {r : ℝ} (hr : r < 1) {s s' : ℂ} (hs : s ∈ closedBall (0 : ℂ) r) (hs' : s' ∈ closedBall (0 : ℂ) r) :
    ‖G s - G s'‖ ^ 2 ≤ 4 * N * A / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hr0 : 0 ≤ r := (norm_nonneg s).trans (mem_closedBall_zero_iff.1 hs)
  have hd : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv G z‖ ≤ √(N * A / (1 - r) ^ 2) := by
    intro z hz
    have hsub : ball z (1 - r) ⊆ ball 0 1 := by
      intro y hy
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y z
      linarith [mem_closedBall_zero_iff.1 hz]
    have h2 := (area_mean h1r ((hG.deriv isOpen_ball).mono hsub)).trans ((lintegral_mono_set hsub).trans (area_le_mul isOpen_ball hG hN))
    have h3 : ENNReal.ofReal ((1 - r) ^ 2 * ‖deriv G z‖ ^ 2) ≤ ENNReal.ofReal (N * A) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_natCast]
      exact h2.trans (by gcongr)
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  have h5 := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hG.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr hz))) hd hs' hs
  have h6 : ‖s - s'‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [mem_closedBall_zero_iff.1 hs, mem_closedBall_zero_iff.1 hs']
  have h7 : ‖G s - G s'‖ ≤ √(N * A / (1 - r) ^ 2) * 2 := h5.trans (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _))
  calc ‖G s - G s'‖ ^ 2 ≤ (√(N * A / (1 - r) ^ 2) * 2) ^ 2 := by gcongr
    _ = 4 * N * A / (1 - r) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

end Gasket
