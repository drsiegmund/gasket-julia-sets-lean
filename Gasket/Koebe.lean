import Gasket.Periodic

/-!
# A distortion theorem for injective holomorphic functions

Koebe's distortion theorem with a bad constant. If `h` is injective in the unit disc and `h ≠ a`, then `L = log(1 - h/a)` is injective, and its image
contains no two points which differ by `2πi`; hence it contains no large disc, and Bloch's theorem bounds `L'`.
-/

namespace Gasket

open Complex Function Set Filter Topology Metric
open scoped Real

theorem ball_simplyConnected {a : ℂ} {r : ℝ} (hr : 0 < r) : IsSimplyConnected (ball a r) := by
  have := (convex_ball a r).contractibleSpace ⟨a, mem_ball_self hr⟩
  change SimplyConnectedSpace (ball a r)
  infer_instance

/-- a holomorphic logarithm in a disc -/
theorem exists_log {a : ℂ} {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball a r)) (h0 : ∀ z ∈ ball a r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball a r) ∧ ∀ z ∈ ball a r, exp (L z) = h z := by
  obtain ⟨L, hL, hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp (ball_simplyConnected hr) isOpen_ball hh.continuousOn
    (by rintro ⟨z, hz, h1⟩; exact h0 z hz h1)
  exact ⟨L, log_differentiable isOpen_ball hL hh hLe, hLe⟩

/-- an injective function of the unit disc with `h(0) = 0`, `h'(0) = 1` omits a value of absolute value at most `2` -/
theorem exists_omitted {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) (hi : InjOn h (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0) (h0 : h 0 = 0) (h1 : deriv h 0 = 1) :
    ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≤ 2 ∧ ∀ z ∈ ball (0 : ℂ) 1, h z ≠ a := by
  by_contra hcon
  push Not at hcon
  have hsurj : ∀ a ∈ ball (0 : ℂ) 2, ∃ z ∈ ball (0 : ℂ) 1, h z = a := by
    intro a ha
    by_cases h2 : a = 0
    · exact ⟨0, mem_ball_self one_pos, by rw [h0, h2]⟩
    · exact hcon a h2 (mem_ball_zero_iff.1 ha).le
  choose! k hk hhk using hsurj
  have hkh : ∀ z ∈ ball (0 : ℂ) 1, h z ∈ ball (0 : ℂ) 2 → k (h z) = z := fun z hz h2 => hi (hk _ h2) hz (hhk _ h2)
  have hkd : DifferentiableOn ℂ k (ball 0 2) := by
    intro a ha
    have hka := hk a ha
    have h2 : HasStrictDerivAt h (deriv h (k a)) (k a) := (hh.analyticAt (isOpen_ball.mem_nhds hka)).hasStrictDerivAt
    have h3 := hne _ hka
    have h4 : HasStrictDerivAt (h2.localInverse h (deriv h (k a)) (k a) h3) (deriv h (k a))⁻¹ (h (k a)) := h2.to_localInverse h3
    have h5 := (h2.eventually_right_inverse h3)
    have h6 : k =ᶠ[𝓝 a] h2.localInverse h (deriv h (k a)) (k a) h3 := by
      have h7 : Tendsto (h2.localInverse h (deriv h (k a)) (k a) h3) (𝓝 a) (𝓝 (k a)) := by
        have := h4.hasDerivAt.continuousAt.tendsto
        rw [hhk a ha] at this
        convert this using 2
        have h8 := (h2.eventually_left_inverse h3).self_of_nhds
        rw [hhk a ha] at h8
        exact h8.symm
      rw [hhk a ha] at h5
      filter_upwards [h5, h7.eventually (isOpen_ball.mem_nhds hka), isOpen_ball.mem_nhds ha] with y hy1 hy2 hy3
      exact hi (hk y hy3) hy2 (by rw [hhk y hy3, hy1])
    rw [hhk a ha] at h4
    exact (h4.hasDerivAt.differentiableAt.congr_of_eventuallyEq h6).differentiableWithinAt
  have hk0 : k 0 = 0 := by
    have := hkh 0 (mem_ball_self one_pos) (by rw [h0]; exact mem_ball_self two_pos)
    rwa [h0] at this
  have h2 : ‖deriv k 0‖ ≤ 1 / 2 := by
    refine Complex.norm_deriv_le_div_of_mapsTo_ball hkd (fun a ha => ?_) two_pos
    rw [hk0]; exact ball_subset_closedBall (hk a ha)
  have h3 : HasDerivAt (k ∘ h) (deriv k 0 * 1) 0 := by
    refine HasDerivAt.comp (h₂ := k) (h := h) 0 ?_ ?_
    · rw [h0]; exact (hkd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self two_pos))).hasDerivAt
    · rw [← h1]; exact (hh.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have h4 : k ∘ h =ᶠ[𝓝 0] id := by
    have h5 : ContinuousAt h 0 := (hh.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos), h5 (isOpen_ball.mem_nhds (by rw [h0]; exact mem_ball_self two_pos : h 0 ∈ ball (0 : ℂ) 2))] with z hz hz'
    exact hkh z hz hz'
  have h6 : deriv k 0 * 1 = 1 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id 0)
  rw [mul_one] at h6
  rw [h6, norm_one] at h2
  norm_num at h2

/-- the logarithm of `1 - h/a`, where the injective function `h` omits `a`, has a bounded derivative -/
theorem exists_log_omitted {h : ℂ → ℂ} (hhd : DifferentiableOn ℂ h (ball 0 1)) (hhi : InjOn h (ball 0 1)) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ a) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, exp (L z) = 1 - h z / a) ∧ ∀ w, ‖w‖ ≤ 1 / 2 → ‖deriv L w‖ ≤ 800 := by
  -- the logarithm
  obtain ⟨L, hL, hLe⟩ := exists_log one_pos (h := fun z => 1 - h z / a) ((hhd.div_const a).const_sub 1) fun z hz h2 =>
    ha z hz ((div_eq_one_iff_eq ha0).1 (sub_eq_zero.1 h2).symm)
  have hLi : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, exp (L z) = exp (L w) → z = w := by
    intro z hz w hw h2
    rw [hLe z hz, hLe w hw] at h2
    exact hhi hz hw ((div_left_inj' ha0).1 (sub_right_injective h2))
  -- no large disc in the image
  have hsmall : ∀ c, ¬ ball c 4 ⊆ L '' ball 0 1 := by
    intro c hc
    have hpi : ‖(π : ℂ) * I‖ < 4 := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]; exact Real.pi_lt_four
    obtain ⟨z, hz, hz'⟩ := hc (show c + π * I ∈ ball c 4 by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hpi)
    obtain ⟨w, hw, hw'⟩ := hc (show c - π * I ∈ ball c 4 by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hpi)
    have h2 : z = w := hLi z hz w hw (by
      rw [hz', hw', show c + π * I = c - π * I + 2 * π * I by ring, exp_add, exp_two_pi_mul_I, mul_one])
    rw [h2, hw'] at hz'
    have h3 : (2 * π * I : ℂ) = 0 := by linear_combination (-1 : ℂ) * hz'
    simp [Real.pi_ne_zero] at h3
  have hLd : ∀ w, ‖w‖ ≤ 1 / 2 → ‖deriv L w‖ ≤ 800 := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have hsub : ball w (1 / 2) ⊆ ball 0 1 := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' y w]
    obtain ⟨c, hc⟩ := bloch (h := L) (a := w) (R := 1 / 2) (by norm_num) (hL.mono hsub)
    exact hsmall c ((ball_subset_ball (by linarith)).trans (hc.trans (image_mono hsub)))
  exact ⟨L, hL, hLe, hLd⟩

/-- the derivative of `h` from the one of the logarithm -/
theorem deriv_of_log {h L : ℂ → ℂ} (hhd : DifferentiableOn ℂ h (ball 0 1)) (hL : DifferentiableOn ℂ L (ball 0 1)) {a : ℂ} (ha0 : a ≠ 0)
    (hLe : ∀ z ∈ ball (0 : ℂ) 1, exp (L z) = 1 - h z / a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : deriv h z = -a * (deriv L z * exp (L z)) := by
  have h2 : (fun z => exp (L z)) =ᶠ[𝓝 z] fun z => 1 - h z / a := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hLe w hw
  have h3 := h2.deriv_eq
  have h4 := (hL.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp.deriv
  rw [h4] at h3
  have h5 : deriv (fun z => 1 - h z / a) z = -(deriv h z / a) := by rw [deriv_const_sub, deriv_div_const]
  rw [h5] at h3
  have h6 : deriv h z = -a * (exp (L z) * deriv L z) := by rw [h3]; field_simp
  rw [h6]; ring

/-- **Koebe's covering theorem** with the constant `1/800` in place of `1/4` -/
theorem covering {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hi : InjOn g (ball 0 1)) {b : ℂ} (hb : 800 * ‖b - g 0‖ < ‖deriv g 0‖) :
    b ∈ g '' ball 0 1 := by
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_contra hcon
  have ha0 : b - g 0 ≠ 0 := fun h => hcon ⟨0, h01, (sub_eq_zero.1 h).symm⟩
  have hd : DifferentiableOn ℂ (fun z => g z - g 0) (ball 0 1) := hg.sub_const _
  obtain ⟨L, hL, hLe, hLd⟩ := exists_log_omitted hd (fun x hx y hy he => hi hx hy (sub_left_injective he)) ha0
    fun z hz h => hcon ⟨z, hz, sub_left_injective h⟩
  have h1 := deriv_of_log hd hL ha0 hLe h01
  rw [deriv_sub_const, hLe 0 h01, sub_self, zero_div, sub_zero, mul_one] at h1
  rw [h1, norm_mul, norm_neg] at hb
  have h2 := hLd 0 (by simp)
  nlinarith [norm_nonneg (b - g 0)]

/-- the constant of the distortion theorem -/
noncomputable def KK : ℝ := 1600 * Real.exp 400

theorem KK_ge : 1 ≤ KK := by
  have := Real.one_le_exp (show (0 : ℝ) ≤ 400 by norm_num)
  unfold KK; linarith

/-- **Distortion**, normalized -/
theorem distort_unit {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hi : InjOn g (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, deriv g z ≠ 0) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖deriv g z‖ ≤ KK * ‖deriv g 0‖ := by
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd := hne 0 h01
  set d := deriv g 0 with hdd
  set h : ℂ → ℂ := fun z => (g z - g 0) / d with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (hg.sub_const _).div_const _
  have hhi : InjOn h (ball 0 1) := fun x hx y hy he => hi hx hy (sub_left_injective ((div_left_inj' hd).1 he))
  have hder : ∀ z ∈ ball (0 : ℂ) 1, deriv h z = deriv g z / d := fun z hz => by
    rw [hh, deriv_div_const, deriv_sub_const]
  obtain ⟨a, ha0, ha2, ha⟩ := exists_omitted hhd hhi (fun z hz => by rw [hder z hz]; exact div_ne_zero (hne z hz) hd) (by simp [hh]) (by rw [hder 0 h01, div_self hd])
  obtain ⟨L, hL, hLe, hLd⟩ := exists_log_omitted hhd hhi ha0 ha
  have hzb : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → w ∈ ball (0 : ℂ) 1 := fun w hw => mem_ball_zero_iff.2 (by linarith)
  have hL0 : ‖L z - L 0‖ ≤ 400 := by
    have h2 := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le (f := L) (C := 800)
      (fun w hw => hL.differentiableAt (isOpen_ball.mem_nhds (hzb w (mem_closedBall_zero_iff.1 hw)))) (fun w hw => hLd w (mem_closedBall_zero_iff.1 hw))
      (mem_closedBall_self (by norm_num)) (mem_closedBall_zero_iff.2 hz)
    rw [sub_zero] at h2
    linarith
  have hexp : ‖exp (L z)‖ ≤ Real.exp 400 := by
    have h2 : exp (L 0) = 1 := by rw [hLe 0 h01]; simp [hh]
    have h3 : exp (L z) = exp (L z - L 0) := by rw [exp_sub, h2, div_one]
    rw [h3, norm_exp]
    exact Real.exp_le_exp.2 ((re_le_norm _).trans hL0)
  -- `h' = - a L' e^L`
  have hform : deriv g z / d = -a * (deriv L z * exp (L z)) := by
    rw [← hder z (hzb z hz)]; exact deriv_of_log hhd hL ha0 hLe (hzb z hz)
  have h2 : ‖deriv g z‖ = ‖a‖ * (‖deriv L z‖ * ‖exp (L z)‖) * ‖d‖ := by
    rw [← norm_neg a, ← norm_mul, ← norm_mul, ← hform, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hd)]
  rw [h2]
  gcongr
  calc ‖a‖ * (‖deriv L z‖ * ‖exp (L z)‖) ≤ 2 * (800 * Real.exp 400) := by
        gcongr
        exact hLd z hz
    _ = KK := by unfold KK; ring

/-- one step: points of distance at most `1/4` -/
theorem distort_step {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hi : InjOn g (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, deriv g z ≠ 0) {z w : ℂ} (hw : ‖w‖ ≤ 1 / 2) (hzw : ‖z - w‖ ≤ 1 / 4) :
    ‖deriv g z‖ ≤ KK * ‖deriv g w‖ := by
  have hsub : ∀ s ∈ ball (0 : ℂ) 1, w + s / 2 ∈ ball (0 : ℂ) 1 := by
    intro s hs
    rw [mem_ball_zero_iff] at hs ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_div, Complex.norm_ofNat]; linarith
  have hin : ∀ s : ℂ, HasDerivAt (fun s : ℂ => w + s / 2) (1 / 2) s := fun s => ((hasDerivAt_id s).div_const 2).const_add w
  have hd : ∀ s ∈ ball (0 : ℂ) 1, HasDerivAt (fun s => g (w + s / 2)) (deriv g (w + s / 2) * (1 / 2)) s := fun s hs =>
    (hg.differentiableAt (isOpen_ball.mem_nhds (hsub s hs))).hasDerivAt.comp s (hin s)
  have h1 := distort_unit (g := fun s => g (w + s / 2)) (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs t ht h => by
      have := hi (hsub s hs) (hsub t ht) h
      linear_combination 2 * this)
    (fun s hs => by rw [(hd s hs).deriv]; exact mul_ne_zero (hne _ (hsub s hs)) (by norm_num)) (z := 2 * (z - w)) (by rw [norm_mul, Complex.norm_ofNat]; linarith)
  rw [(hd _ (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith)).deriv, (hd 0 (mem_ball_self one_pos)).deriv,
    show w + 2 * (z - w) / 2 = z by ring, zero_div, add_zero, norm_mul, norm_mul, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (by norm_num)

/-- **Distortion theorem** -/
theorem distort {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hi : InjOn g (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, deriv g z ≠ 0) {z w : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hw : ‖w‖ ≤ 1 / 2) :
    ‖deriv g z‖ ≤ KK ^ 4 * ‖deriv g w‖ := by
  let p : ℕ → ℂ := fun j => w + (j / 4 : ℝ) • (z - w)
  have hp : ∀ j : ℕ, j ≤ 4 → ‖p j‖ ≤ 1 / 2 := by
    intro j hj
    have h1 : (j / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one (by norm_num)]; exact_mod_cast hj⟩
    have h2 := (convex_closedBall (0 : ℂ) (1 / 2)).add_smul_sub_mem (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hz) h1
    exact mem_closedBall_zero_iff.1 h2
  have hstep : ∀ j : ℕ, j ≤ 4 → ‖deriv g (p j)‖ ≤ KK ^ j * ‖deriv g w‖ := by
    intro j
    induction j with
    | zero => intro _; simp [p]
    | succ j ih =>
      intro hj
      have h1 : ‖p (j + 1) - p j‖ ≤ 1 / 4 := by
        have h2 : p (j + 1) - p j = (1 / 4 : ℝ) • (z - w) := by
          simp only [p, real_smul]; push_cast; ring
        rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have := norm_sub_le z w
        linarith
      refine (distort_step hg hi hne (hp j (by omega)) h1).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (zero_le_one.trans KK_ge)
  have h4 := hstep 4 le_rfl
  have h5 : p 4 = z := by simp only [p]; norm_num
  rwa [h5] at h4

end Gasket
