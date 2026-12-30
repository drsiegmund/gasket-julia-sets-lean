import Gasket.Landing
import Gasket.Branches
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Lemma 2.1(b): the coordinate `χ` of the trap door

Only the hypothesis of Lemma 2.1 is used: no free critical value lies in `B`. `X(v) = χ⁻¹(1/v)` is a holomorphic injection of the unit disc
onto the trap door with `R(X(v)) = φ⁻¹(1/v^m)`. It is found by lifting `w ↦ φ⁻¹(e^{-mw})` over the left half plane.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

section lifts
variable {A : Set ℂ} (hA : IsOpen A) (hAc : Convex ℝ A) (hAne : A.Nonempty) (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m)
  {κ : ℂ → ℂ} (hκ : ContinuousOn κ A) (hc : ∀ c ∈ Crit lam n m, R lam n m c ∉ κ '' A)
include hA hAc hAne hlam hn hm hκ hc

/-- lifts of `κ` over an open convex set -/
theorem lift_convex {a e : ℂ} (ha : a ∈ A) (he0 : e ≠ 0) (he : R lam n m e = κ a) :
    ∃ L : ℂ → ℂ, ContinuousOn L A ∧ L a = e ∧ (∀ z ∈ A, L z ≠ 0 ∧ R lam n m (L z) = κ z) ∧
      ∀ L' : ℂ → ℂ, ContinuousOn L' A → L' a = e → (∀ z ∈ A, L' z ≠ 0 ∧ R lam n m (L' z) = κ z) → EqOn L' L A := by
  classical
  have : ContractibleSpace A := hAc.contractibleSpace hAne
  have : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  have cov : IsCoveringMapOn (Rhat lam n m) ((↑) '' (κ '' A)) :=
    isCoveringMapOn_Rhat hlam hn hm infty_notMem_image_coe fun c hcr h => hc c hcr (coe_injective.mem_set_image.1 h)
  let k : C(A, Sph) := ⟨fun z => (κ z : Sph), continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 hκ)⟩
  obtain ⟨F, ⟨hF1, hF2⟩, hF3⟩ := cov.existsUnique_continuousMap_lifts k (a₀ := ⟨a, ha⟩) (e₀ := (e : Sph))
    (by rw [Rhat_coe he0, he]; rfl) fun z => ⟨_, ⟨z, z.2, rfl⟩, rfl⟩
  have hFR : ∀ z, Rhat lam n m (F z) = (κ z : Sph) := fun z => congrFun hF2 z
  have hFi : ∀ z, F z ≠ ∞ := fun z h => by have := hFR z; rw [h, Rhat_infty] at this; exact coe_ne_infty _ this.symm
  let L : ℂ → ℂ := fun z => if h : z ∈ A then low (F ⟨z, h⟩) else 0
  have hL : ∀ z : A, (L z : Sph) = F z := fun z => by
    simp only [L, dif_pos z.2]; exact coe_low (hFi z)
  refine ⟨L, ?_, ?_, fun z hz => ?_, fun L' h1 h2 h3 z hz => ?_⟩
  · rw [isOpenEmbedding_coe.isInducing.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun z => (hL z).symm
  · exact coe_injective ((hL ⟨a, ha⟩).trans hF1)
  · have h5 := hFR ⟨z, hz⟩
    rw [← hL ⟨z, hz⟩] at h5
    have h6 : L z ≠ 0 := fun h => by
      change Rhat lam n m (L z : Sph) = _ at h5
      rw [h, Rhat_zero] at h5; exact coe_ne_infty _ h5.symm
    exact ⟨h6, coe_injective ((Rhat_coe h6).symm.trans h5)⟩
  · have h4 := hF3 ⟨fun z : A => (L' z : Sph), continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 h1)⟩
      ⟨congrArg _ h2, funext fun z => by
        change Rhat lam n m (L' z : Sph) = (κ z : Sph); rw [Rhat_coe (h3 z z.2).1, (h3 z z.2).2]⟩
    exact coe_injective ((congrArg (fun G : C(A, Sph) => G ⟨z, hz⟩) h4).trans (hL ⟨z, hz⟩).symm)

end lifts

/-- the unit disc coordinate `f(z) = 1/φ⁻¹(1/z)` of Lemma 2.1(a), on the open disc -/
structure OpenCoord (lam : ℂ) (n m : ℕ) (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f (Metric.ball 0 1)
  inj : InjOn f (Metric.ball 0 1)
  zero : f 0 = 0
  norm : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1)
  img : (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m
  conj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (rcp (f z)) = rcp (f (z ^ n))

/-- no free critical value lies in `B` -/
def NoCV (lam : ℂ) (n m : ℕ) : Prop := ∀ c ∈ Crit lam n m, (R lam n m c : Sph) ∉ Bas lam n m

theorem NoCV.crit (h : NoCV lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : ∀ c ∈ Crit lam n m, (c : Sph) ∉ Bas lam n m := fun c hc hcB => by
  refine h c hc ?_
  rw [← Rhat_coe (crit_ne_zero hlam (by omega) hm hc)]
  exact (preimage_Bas hlam hn hm ▸ Or.inl hcB : (c : Sph) ∈ Rhat lam n m ⁻¹' Bas lam n m)

/-- **Lemma 2.1(a)**, existence -/
theorem exists_openCoord (hB : Boettcher) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : NoCV lam n m) : ∃ f, OpenCoord lam n m f := by
  obtain ⟨f, h1, h2, h0, hlim, himg, hconj⟩ := boettcher_disc' hB hlam hn hm (h.crit hlam hn hm)
  exact ⟨f, h1, h2, h0, hlim, himg, hconj⟩

/-- The part of Lemma 2.1(b) on `χ`: `X(v) = χ⁻¹(1/v)` -/
structure ChiCoord (lam : ℂ) (n m : ℕ) (f X : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ X (Metric.ball 0 1)
  inj : InjOn X (Metric.ball 0 1)
  zero : X 0 = 0
  img : (fun v => (X v : Sph)) '' Metric.ball 0 1 = Trap lam n m
  conj : ∀ v ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (X v) = rcp (f (v ^ m))
  rot : ∀ v ∈ Metric.ball (0 : ℂ) 1, X (omega (n + m) * v) = omega (n + m) * X v

namespace OpenCoord

variable {f : ℂ → ℂ} (F : OpenCoord lam n m f) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include F hlam hn hm

omit hlam hn hm in
theorem ne {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h : z ≠ 0) : f z ≠ 0 := fun h' =>
  h (F.inj hz (Metric.mem_ball_self one_pos) (h'.trans F.zero.symm))

omit F hlam hn in
theorem pow_ball {v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) 1) : v ^ m ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_b, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_b.1 hv) (by omega)

/-- `χ⁻¹` near the pole -/
theorem chi_local : ∃ r > (0 : ℝ), r ≤ 1 ∧ ∃ (a : ℂ) (X : ℂ → ℂ), a ≠ 0 ∧ ContinuousOn X (Metric.ball 0 r) ∧ X 0 = 0 ∧
    Tendsto (fun v => X v / v) (𝓝[≠] 0) (𝓝 a) ∧ ∀ v ∈ Metric.ball (0 : ℂ) r, v ≠ 0 → X v ≠ 0 ∧ R lam n m (X v) = (f (v ^ m))⁻¹ := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hroot : ∀ z : ℂ, (z ^ (1 / m : ℂ)) ^ m = z := fun z => by rw [one_div]; exact cpow_nat_inv_pow z (by omega)
  have h1s : (1 : ℂ) ∈ slitPlane := one_mem_slitPlane
  -- the root of `f(v^m)`
  let h : ℂ → ℂ := dslope f 0
  have hfd : DifferentiableOn ℂ h (Metric.ball 0 1) := (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).2 F.hol
  have hfh : ∀ w, f w = w * h w := fun w => by
    have := sub_smul_dslope f 0 w
    rw [F.zero, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  have hc : ∀ w ∈ Metric.ball (0 : ℂ) 1, ContinuousAt h w := fun w hw => hfd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw)
  have h0 : h 0 = 1 := by
    refine tendsto_nhds_unique (((hc 0 (Metric.mem_ball_self one_pos)).tendsto).mono_left nhdsWithin_le_nhds) (F.norm.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun w (hw : w ≠ 0) => by beta_reduce; rw [hfh, mul_div_cancel_left₀ _ hw]
  let k : ℂ → ℂ := fun v => h (v ^ m) ^ (1 / m : ℂ)
  have hk0 : k 0 = 1 := by simp only [k]; rw [zero_pow (by omega), h0, one_cpow]
  have hkc : ∀ v ∈ Metric.ball (0 : ℂ) 1, h (v ^ m) ∈ slitPlane → ContinuousAt k v := fun v hv hs =>
    ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / m : ℂ)) (f := fun v : ℂ => h (v ^ m)) (continuousAt_cpow_const hs)
      (ContinuousAt.comp (g := h) (f := fun v : ℂ => v ^ m) (hc _ (pow_ball hm hv)) (continuous_pow m).continuousAt)
  have hks : ∀ᶠ v in 𝓝 (0 : ℂ), h (v ^ m) ∈ slitPlane := by
    have h2 : ContinuousAt (fun v : ℂ => h (v ^ m)) 0 := by
      refine ContinuousAt.comp (f := fun v : ℂ => v ^ m) ?_ (continuous_pow m).continuousAt
      rw [zero_pow (by omega)]; exact hc 0 (Metric.mem_ball_self one_pos)
    refine h2.eventually_mem (isOpen_slitPlane.mem_nhds ?_)
    rw [zero_pow (by omega), h0]; exact h1s
  -- the root of `1/R`
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq lam (show 0 < m by omega)
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ha; exact hlam ha.symm
  let σ : ℂ → ℂ := fun x => a⁻¹ * (lam / (x ^ (n + m) + lam)) ^ (1 / m : ℂ)
  have hσ0 : σ 0 = a⁻¹ := by simp only [σ]; rw [zero_pow (by omega), zero_add, div_self hlam, one_cpow, mul_one]
  have hσm : ∀ x, σ x ^ m = (x ^ (n + m) + lam)⁻¹ := fun x => by
    simp only [σ]; rw [mul_pow, hroot, inv_pow, ha]; field_simp
  have hσa : AnalyticAt ℂ σ 0 := by
    refine analyticAt_const.mul (AnalyticAt.cpow ?_ analyticAt_const ?_)
    · exact analyticAt_const.div ((analyticAt_id.pow _).add analyticAt_const) (by rw [zero_pow (by omega), zero_add]; exact hlam)
    · rw [zero_pow (by omega), zero_add, div_self hlam]; exact h1s
  let ψ : ℂ → ℂ := fun x => x * σ x
  have hψd : HasStrictDerivAt ψ a⁻¹ 0 := by
    have h2 := (hasStrictDerivAt_id (0 : ℂ)).mul hσa.hasStrictDerivAt
    simp only [id, one_mul, zero_mul, add_zero, hσ0] at h2; exact h2
  have hψ0 : ψ 0 = 0 := zero_mul _
  have hψe := hψd.hasStrictFDerivAt_equiv (inv_ne_zero ha0)
  let e := HasStrictFDerivAt.toOpenPartialHomeomorph ψ hψe
  have hes : (0 : ℂ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hψe
  have hef : ∀ x, e x = ψ x := fun x => rfl
  have het : (0 : ℂ) ∈ e.target := by have := e.map_source hes; rwa [hef, hψ0] at this
  have he0 : e.symm 0 = 0 := by have := e.left_inv hes; rwa [hef, hψ0] at this
  have hed : HasDerivAt e.symm a 0 := by
    have h3 : HasDerivAt e a⁻¹ (e.symm 0) := by rw [he0]; exact hψd.hasDerivAt
    have := h3.of_local_left_inverse (g := e.symm) (e.continuousAt_symm het) (inv_ne_zero ha0)
      (by filter_upwards [e.open_target.mem_nhds het] with y hy using e.right_inv hy)
    rwa [inv_inv] at this
  let u : ℂ → ℂ := fun v => v * k v
  have hk0c : ContinuousAt k 0 := hkc 0 (Metric.mem_ball_self one_pos) (by rw [zero_pow (by omega), h0]; exact h1s)
  have hu0 : u 0 = 0 := zero_mul _
  have huc : ContinuousAt u 0 := continuousAt_id.mul hk0c
  have hud : HasDerivAt u 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hk0 ▸ hk0c.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    exact eventually_nhdsWithin_of_forall fun v (hv : v ≠ 0) => by
      rw [slope_def_field, hu0, sub_zero, sub_zero]; simp only [u]; rw [mul_div_cancel_left₀ _ hv]
  have hXd : HasDerivAt (fun v => e.symm (u v)) a 0 := by
    have h3 : HasDerivAt e.symm a (u 0) := by rw [hu0]; exact hed
    have h4 := h3.comp 0 hud
    rw [mul_one] at h4; exact h4
  have hev : ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ Metric.ball (0 : ℂ) 1 ∧ h (v ^ m) ∈ slitPlane ∧ u v ∈ e.target :=
    (show ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ Metric.ball (0 : ℂ) 1 from Metric.ball_mem_nhds 0 one_pos).and
      (hks.and (huc.eventually_mem (hu0.symm ▸ e.open_target.mem_nhds het)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, a, fun v => e.symm (u v), ha0, fun v hv => ?_, by simp only [hu0, he0], ?_, fun v hv hv0 => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := hball v (Metric.ball_subset_ball (min_le_left _ _) hv)
    exact (ContinuousAt.comp (g := e.symm) (f := u) (e.continuousAt_symm h4) (continuousAt_id.mul (hkc v h2 h3))).continuousWithinAt
  · refine (hasDerivAt_iff_tendsto_slope.1 hXd).congr fun v => ?_
    rw [slope_def_field, hu0, he0, sub_zero, sub_zero]
  · obtain ⟨h2, h3, h4⟩ := hball v (Metric.ball_subset_ball (min_le_left _ _) hv)
    have h5 : ψ (e.symm (u v)) = u v := e.right_inv h4
    have h6 : f (v ^ m) ≠ 0 := F.ne (pow_ball hm h2) (pow_ne_zero _ hv0)
    have h7 : u v ^ m = f (v ^ m) := by simp only [u, k]; rw [mul_pow, hroot, hfh]
    beta_reduce
    generalize e.symm (u v) = x at h5 ⊢
    have hx0 : x ≠ 0 := by rintro rfl; rw [hψ0] at h5; rw [← h5, zero_pow (by omega)] at h7; exact h6 h7.symm
    refine ⟨hx0, ?_⟩
    rw [← h7, ← h5]
    simp only [ψ]
    rw [mul_pow, hσm, mul_inv, inv_inv, R, pow_add]; field_simp

/-- the values of `φ⁻¹(1/v^m)` lie in `B`, so they are not critical values -/
theorem val_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : rcp (f z) ∈ Bas lam n m := F.img ▸ ⟨z, hz, rfl⟩

theorem inv_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (h0 : z ≠ 0) : (((f z)⁻¹ : ℂ) : Sph) ∈ Bas lam n m := by
  rw [← rcp_coe (F.ne hz h0)]; exact F.val_mem hlam hn hm hz

/-- a continuous solution of `R(X(v)) = φ⁻¹(1/v^m)` on the punctured disc -/
def Lft (lam : ℂ) (n m : ℕ) (f X : ℂ → ℂ) : Prop :=
  ContinuousOn X (Metric.ball 0 1 \ {0}) ∧ ∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 → X v ≠ 0 ∧ R lam n m (X v) = (f (v ^ m))⁻¹

omit F hlam hn hm in
theorem half_open (c : ℝ) : IsOpen {w : ℂ | w.re < c} := isOpen_lt continuous_re continuous_const
omit F hlam hn hm in
theorem half_convex (c : ℝ) : Convex ℝ {w : ℂ | w.re < c} :=
  (convex_Iio c).is_linear_preimage reCLM.isLinear
omit F hlam hn hm in
theorem exp_ball {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w.re < Real.log r) : exp w ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_exp]; exact (Real.lt_log_iff_exp_lt hr).1 hw
omit F hlam hn hm in
theorem log_half {v : ℂ} {r : ℝ} (hr : v ∈ Metric.ball (0 : ℂ) r) (h0 : v ≠ 0) : (log v).re < Real.log r := by
  rw [log_re]; exact Real.log_lt_log (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 hr)

theorem kappa_cont : ContinuousOn (fun w => (f (exp w ^ m))⁻¹) {w : ℂ | w.re < 0} := by
  have h1 : ∀ w ∈ {w : ℂ | w.re < 0}, exp w ^ m ∈ Metric.ball (0 : ℂ) 1 := fun w hw =>
    pow_ball hm (exp_ball one_pos (by rw [Real.log_one]; exact hw))
  exact (F.hol.continuousOn.comp (by fun_prop) h1).inv₀ fun w hw => F.ne (h1 w hw) (pow_ne_zero _ (exp_ne_zero _))

theorem kappa_off (hcv : NoCV lam n m) : ∀ c ∈ Crit lam n m, R lam n m c ∉ (fun w => (f (exp w ^ m))⁻¹) '' {w : ℂ | w.re < 0} := by
  rintro c hc ⟨w, hw, h⟩
  refine hcv c hc (h ▸ F.inv_mem hlam hn hm (pow_ball hm (exp_ball one_pos (by rw [Real.log_one]; exact hw))) (pow_ne_zero _ (exp_ne_zero _)))

/-- Two solutions which agree at one point agree. -/
theorem lft_unique (hcv : NoCV lam n m) {X X' : ℂ → ℂ} (h : Lft lam n m f X) (h' : Lft lam n m f X') {v₀ : ℂ} (hv : v₀ ∈ Metric.ball (0 : ℂ) 1)
    (h0 : v₀ ≠ 0) (he : X v₀ = X' v₀) : ∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 → X v = X' v := by
  have hb : ∀ w ∈ {w : ℂ | w.re < 0}, exp w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => exp_ball one_pos (by rw [Real.log_one]; exact hw)
  have hl : ∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 → log v ∈ {w : ℂ | w.re < 0} := fun v hv h0 => by
    have := log_half hv h0; rwa [Real.log_one] at this
  have hc : ∀ {X}, Lft lam n m f X → ContinuousOn (fun w => X (exp w)) {w : ℂ | w.re < 0} := fun h =>
    h.1.comp (by fun_prop) fun w hw => ⟨hb w hw, exp_ne_zero w⟩
  obtain ⟨L, -, -, -, h4⟩ := lift_convex (half_open 0) (half_convex 0) ⟨_, hl v₀ hv h0⟩ hlam (by omega) hm (F.kappa_cont hlam hn hm)
    (F.kappa_off hlam hn hm hcv) (hl v₀ hv h0) (h.2 v₀ hv h0).1 (by rw [exp_log h0]; exact (h.2 v₀ hv h0).2)
  intro v hv' hv0
  have e1 := h4 _ (hc h) (by rw [exp_log h0]) (fun w hw => h.2 _ (hb w hw) (exp_ne_zero w)) (hl v hv' hv0)
  have e2 := h4 _ (hc h') (by rw [exp_log h0, he]) (fun w hw => h'.2 _ (hb w hw) (exp_ne_zero w)) (hl v hv' hv0)
  beta_reduce at e1 e2
  rw [exp_log hv0] at e1 e2
  rw [e1, e2]

/-- the global solution -/
theorem lft_exists (hcv : NoCV lam n m) : ∃ (a : ℂ) (X : ℂ → ℂ), a ≠ 0 ∧ X 0 = 0 ∧ ContinuousAt X 0 ∧ Tendsto (fun v => X v / v) (𝓝[≠] 0) (𝓝 a) ∧
    Lft lam n m f X := by
  obtain ⟨r, hr, hr1, a, X₀, ha, hXc, hX0, hXl, hXR⟩ := F.chi_local hlam hn hm
  have hlr : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  let w₀ : ℂ := ((Real.log r - 1 : ℝ) : ℂ)
  have hw₀ : w₀.re < Real.log r := by simp only [w₀, ofReal_re]; linarith
  have hsub : {w : ℂ | w.re < Real.log r} ⊆ {w : ℂ | w.re < 0} := fun w (hw : w.re < _) => lt_of_lt_of_le hw hlr
  obtain ⟨h1, h2⟩ := hXR _ (exp_ball hr hw₀) (exp_ne_zero w₀)
  obtain ⟨L, l1, l2, l3, l4⟩ := lift_convex (half_open 0) (half_convex 0) ⟨w₀, hsub hw₀⟩ hlam (by omega) hm (F.kappa_cont hlam hn hm)
    (F.kappa_off hlam hn hm hcv) (hsub hw₀) h1 h2
  -- `L(w) = X₀(e^w)` on the smaller half plane
  have hLX : ∀ w : ℂ, w.re < Real.log r → L w = X₀ (exp w) := by
    obtain ⟨L', -, -, -, l4'⟩ := lift_convex (half_open (Real.log r)) (half_convex _) ⟨w₀, hw₀⟩ hlam (by omega) hm
      ((F.kappa_cont hlam hn hm).mono hsub) (fun c hc h => F.kappa_off hlam hn hm hcv c hc (image_mono hsub h)) hw₀ h1 h2
    intro w hw
    have e1 := l4' L (l1.mono hsub) l2 (fun z hz => l3 z (hsub hz)) hw
    have e2 := l4' (fun w => X₀ (exp w)) (hXc.comp (by fun_prop) fun z hz => exp_ball hr hz) rfl
      (fun z hz => hXR _ (exp_ball hr hz) (exp_ne_zero z)) hw
    exact e1.trans e2.symm
  -- `L` has the period `2πi`
  have hper : ∀ j : ℤ, ∀ w : ℂ, w.re < 0 → L (w + j * (2 * Real.pi * I)) = L w := by
    intro j w hw
    have hre : ∀ w : ℂ, (w + j * (2 * Real.pi * I)).re = w.re := fun w => by simp
    have hexp : ∀ w : ℂ, exp (w + j * (2 * Real.pi * I)) = exp w := fun w => (exp_periodic.int_mul j) w
    have hmap : MapsTo (fun w : ℂ => w + j * (2 * Real.pi * I)) {w : ℂ | w.re < 0} {w : ℂ | w.re < 0} := fun z (hz : z.re < 0) => by
      change (z + j * (2 * Real.pi * I)).re < 0; rw [hre]; exact hz
    refine l4 (fun w => L (w + j * (2 * Real.pi * I))) (l1.comp (by fun_prop) hmap) ?_ (fun z hz => ?_) hw
    · beta_reduce; rw [hLX _ (by rw [hre]; exact hw₀), hexp]
    · have := l3 (z + j * (2 * Real.pi * I)) (hmap hz)
      beta_reduce at this ⊢; rwa [hexp] at this
  let X : ℂ → ℂ := fun v => if v = 0 then 0 else L (log v)
  have hX : ∀ w : ℂ, w.re < 0 → X (exp w) = L w := by
    intro w hw
    simp only [X, if_neg (exp_ne_zero w)]
    obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero w))
    rw [hj, hper j w hw]
  have hXX : EqOn X X₀ (Metric.ball 0 r) := by
    intro v hv
    by_cases h0 : v = 0
    · rw [h0, hX0]; exact if_pos rfl
    · have h3 := log_half hv h0
      have h4 := hX _ (lt_of_lt_of_le h3 hlr)
      rw [hLX _ h3, exp_log h0] at h4; exact h4
  have hrn := Metric.ball_mem_nhds (0 : ℂ) hr
  refine ⟨a, X, ha, if_pos rfl, ?_, ?_, ?_, fun v hv h0 => ?_⟩
  · exact (hXc.continuousAt hrn).congr (by filter_upwards [hrn] with v hv using (hXX hv).symm)
  · refine hXl.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hrn] with v hv
    rw [hXX hv]
  · rintro v ⟨hv, h0⟩
    have h0 : v ≠ 0 := h0
    have hlv := log_half hv h0
    rw [Real.log_one] at hlv
    refine ContinuousAt.continuousWithinAt ?_
    -- near `v` use the branch of the logarithm which is continuous there
    have h3 : ContinuousAt (fun z => L (log (z / v) + log v)) v := by
      refine ContinuousAt.comp (g := L) ?_ (((continuousAt_id.div_const v).clog (by simp only [id]; rw [div_self h0]; exact one_mem_slitPlane)).add continuousAt_const)
      change ContinuousAt L (log (v / v) + log v)
      rw [div_self h0, log_one, zero_add]
      exact l1.continuousAt ((half_open 0).mem_nhds hlv)
    refine h3.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hv, isOpen_ne.mem_nhds h0] with z hz hz0
    have hz0 : z ≠ 0 := hz0
    have h4 : exp (log (z / v) + log v) = z := by rw [exp_add, exp_log (div_ne_zero hz0 h0), exp_log h0, div_mul_cancel₀ _ h0]
    have h5 : (log (z / v) + log v).re < 0 := by
      have h6 : ‖exp (log (z / v) + log v)‖ = ‖z‖ := by rw [h4]
      rw [norm_exp] at h6
      rw [← Real.exp_lt_one_iff, h6]; exact mem_b.1 hz
    rw [← hX _ h5, h4]
  · have h3 := log_half hv h0
    rw [Real.log_one] at h3
    have h4 := l3 _ h3
    beta_reduce at h4
    rw [← hX _ h3, exp_log h0] at h4; exact h4

/-- **Lemma 2.1(b)**: the coordinate `χ` of the trap door exists; only the hypothesis that no free critical value lies in `B` is used. -/
theorem exists_chi (hcv : NoCV lam n m) : ∃ X, ChiCoord lam n m f X := by
  obtain ⟨a, X, ha, hX0, hXc0, hXl, hL⟩ := F.lft_exists hlam hn hm hcv
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hcont : ContinuousOn X (Metric.ball 0 1) := by
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]; exact hXc0.continuousWithinAt
    · exact (hL.1.continuousAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hv, h0⟩)).continuousWithinAt
  have hconj : ∀ v ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (X v) = rcp (f (v ^ m)) := by
    intro v hv
    by_cases h0 : v = 0
    · rw [h0, hX0, Rhat_zero, zero_pow (by omega), F.zero, rcp_zero]
    · rw [Rhat_coe (hL.2 v hv h0).1, (hL.2 v hv h0).2, rcp_coe (F.ne (pow_ball hm hv) (pow_ne_zero _ h0))]
  have hRB : ∀ v ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (X v) ∈ Bas lam n m := fun v hv => by
    rw [hconj v hv]; exact F.val_mem hlam hn hm (pow_ball hm hv)
  -- holomorphy
  have hhol : DifferentiableOn ℂ X (Metric.ball 0 1) := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds 0 one_pos)).1 ⟨?_, hXc0⟩
    rintro v ⟨hv, h0⟩
    have h0 : v ≠ 0 := h0
    have hXv := (hL.2 v hv h0).1
    have hcr : X v ∉ Crit lam n m := fun hc => hcv _ hc (by rw [← Rhat_coe hXv]; exact hRB v hv)
    have hd : DifferentiableOn ℂ (R lam n m) {z | z ≠ 0} := fun w hw => (hasDerivAt_R hw).differentiableAt.differentiableWithinAt
    have hs := (hd.analyticAt (isOpen_ne.mem_nhds hXv)).hasStrictDerivAt
    have hne : deriv (R lam n m) (X v) ≠ 0 := fun h => hcr ((deriv_eq_zero_iff (by omega) hXv).1 h)
    have hs' := hs.hasStrictFDerivAt_equiv hne
    let e := HasStrictFDerivAt.toOpenPartialHomeomorph (R lam n m) hs'
    have hes : X v ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hs'
    have hed : HasDerivAt e.symm (deriv (R lam n m) (X v))⁻¹ (R lam n m (X v)) := (hs.to_localInverse hne).hasDerivAt
    have hg : DifferentiableAt ℂ (fun z => (f (z ^ m))⁻¹) v :=
      ((F.hol.differentiableAt (Metric.isOpen_ball.mem_nhds (pow_ball hm hv))).comp v (differentiableAt_pow m)).inv
        (F.ne (pow_ball hm hv) (pow_ne_zero _ h0))
    have h3 : DifferentiableAt ℂ (fun z => e.symm ((f (z ^ m))⁻¹)) v := by
      refine DifferentiableAt.comp (g := e.symm) v ?_ hg
      rw [← (hL.2 v hv h0).2]; exact hed.differentiableAt
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    have h4 : ContinuousAt X v := hcont.continuousAt (Metric.isOpen_ball.mem_nhds hv)
    filter_upwards [h4.eventually_mem (e.open_source.mem_nhds hes), Metric.isOpen_ball.mem_nhds hv, isOpen_ne.mem_nhds h0] with z h5 h6 h7
    rw [← (hL.2 z h6 h7).2]; exact (e.left_inv h5).symm
  -- rotations by `m`-th roots of unity
  have hrotL : ∀ ζ : ℂ, ζ ^ m = 1 → Lft lam n m f fun v => X (ζ * v) := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ (by omega)
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ1]; exact one_ne_zero)
    have h3 : ∀ v ∈ Metric.ball (0 : ℂ) 1, ζ * v ∈ Metric.ball (0 : ℂ) 1 := fun v hv => by
      rw [mem_b, norm_mul, hζ1, one_mul]; exact mem_b.1 hv
    refine ⟨hcont.comp (by fun_prop) fun v hv => h3 v hv.1, fun v hv h0 => ?_⟩
    have := hL.2 _ (h3 v hv) (mul_ne_zero hζ0 h0)
    rwa [mul_pow, hζ, one_mul] at this
  have hlimζ : ∀ ζ : ℂ, ζ ≠ 0 → Tendsto (fun v => X (ζ * v) / v) (𝓝[≠] 0) (𝓝 (ζ * a)) := by
    intro ζ hζ
    have h3 : Tendsto (fun v : ℂ => ζ * v) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun v hv => mul_ne_zero hζ hv⟩
      have : Tendsto (fun v : ℂ => ζ * v) (𝓝 0) (𝓝 (ζ * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    refine ((hXl.comp h3).const_mul ζ).congr' (eventually_nhdsWithin_of_forall fun v (hv : v ≠ 0) => ?_)
    simp only [Function.comp]; field_simp
  have hone : ∀ ζ : ℂ, ζ ≠ 0 → ∀ X' : ℂ → ℂ, Tendsto (fun v => X' v / v) (𝓝[≠] 0) (𝓝 a) →
      (∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 → X' v = X (ζ * v)) → ζ = 1 := by
    intro ζ hζ X' h3 h4
    have h5 := tendsto_nhds_unique (h3.congr' (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin] with v hv h0
      rw [h4 v hv h0])) (hlimζ ζ hζ)
    exact (mul_eq_right₀ ha).1 h5.symm
  have hfib : ∀ v ∈ Metric.ball (0 : ℂ) 1, ∀ v' ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 → Rhat lam n m (X v) = Rhat lam n m (X v') →
      ∃ ζ : ℂ, ζ ≠ 0 ∧ ζ ^ m = 1 ∧ v' = ζ * v := by
    intro v hv v' hv' h0 h
    rw [hconj v hv, hconj v' hv'] at h
    have h3 : v ^ m = v' ^ m := F.inj (pow_ball hm hv) (pow_ball hm hv') (coe_injective (rcp.injective h))
    have h4 : (v' / v) ^ m = 1 := by rw [div_pow, ← h3, div_self (pow_ne_zero _ h0)]
    exact ⟨v' / v, fun h => by rw [h, zero_pow (by omega)] at h4; exact zero_ne_one h4, h4, (div_mul_cancel₀ _ h0).symm⟩
  have hinj : InjOn X (Metric.ball 0 1) := by
    intro v hv v' hv' h
    by_cases h0 : v = 0
    · by_contra hne
      have h0' : v' ≠ 0 := fun h => hne (h0.trans h.symm)
      rw [h0, hX0] at h; exact (hL.2 v' hv' h0').1 h.symm
    · obtain ⟨ζ, z1, z2, rfl⟩ := hfib v hv v' hv' h0 (by rw [h])
      have := hone ζ z1 X hXl (F.lft_unique hlam hn hm hcv hL (hrotL ζ z2) hv h0 h)
      rw [this, one_mul]
  -- the image
  have hcS : ContinuousOn (fun v => (X v : Sph)) (Metric.ball 0 1) := continuous_coe.comp_continuousOn hcont
  have himT : (fun v => (X v : Sph)) '' Metric.ball 0 1 ⊆ Trap lam n m := by
    refine ((convex_ball (0 : ℂ) 1).isPreconnected.image _ hcS).subset_connectedComponentIn ⟨0, hb0, by beta_reduce; rw [hX0]⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (R_mem_basin _).1 (connectedComponentIn_subset _ _ (hRB v hv))
  have himo : IsOpen ((fun v => (X v : Sph)) '' Metric.ball 0 1) := by
    rw [show (fun v => (X v : Sph)) '' Metric.ball 0 1 = (↑) '' (X '' Metric.ball 0 1) by rw [image_image]]
    exact isOpen_image_coe.2 (open_image hhol hinj _ subset_rfl Metric.isOpen_ball)
  have hRc := Rhat_continuous hlam (show 1 ≤ n by omega) hm
  have hfo : ∀ s ≤ (1 : ℝ), IsOpen ((fun z => rcp (f z)) '' Metric.ball 0 s) := fun s hs => by
    rw [show (fun z => rcp (f z)) '' Metric.ball 0 s = rcp '' ((↑) '' (f '' Metric.ball 0 s)) by rw [image_image, image_image]]
    exact rcp.isOpenMap _ (isOpen_image_coe.2 (open_image F.hol F.inj _ (Metric.ball_subset_ball hs) Metric.isOpen_ball))
  have himg : (fun v => (X v : Sph)) '' Metric.ball 0 1 = Trap lam n m := by
    refine himT.antisymm ?_
    by_contra hne
    obtain ⟨x, hx, hxn⟩ := not_subset.1 hne
    -- the image is closed in the trap door
    have hcl : ∀ x ∈ Trap lam n m, x ∈ closure ((fun v => (X v : Sph)) '' Metric.ball 0 1) → x ∈ (fun v => (X v : Sph)) '' Metric.ball 0 1 := by
      intro x hx hxc
      have h3 : Rhat lam n m x ∈ Bas lam n m := by
        have : x ∈ Rhat lam n m ⁻¹' Bas lam n m := by rw [preimage_Bas hlam hn hm]; exact Or.inr hx
        exact this
      rw [← F.img] at h3
      obtain ⟨u, hu, hux⟩ := h3
      beta_reduce at hux
      obtain ⟨t, ht1, ht2⟩ := exists_between (mem_b.1 hu)
      have ht0 : 0 ≤ t := (norm_nonneg u).trans ht1.le
      obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ m = t :=
        ⟨t ^ (1 / m : ℝ), Real.rpow_nonneg ht0 _, by rw [one_div]; exact Real.rpow_inv_natCast_pow ht0 (by omega)⟩
      have hs1 : s < 1 := by by_contra h; exact absurd (one_le_pow₀ (n := m) (not_lt.1 h)) (by rw [hs]; linarith)
      have hK : IsClosed ((fun v => (X v : Sph)) '' Metric.closedBall 0 s) :=
        ((isCompact_closedBall _ _).image_of_continuousOn (hcS.mono (Metric.closedBall_subset_ball hs1))).isClosed
      have hU : IsOpen (Rhat lam n m ⁻¹' ((fun z => rcp (f z)) '' Metric.ball 0 t)) := (hfo t ht2.le).preimage hRc
      have hxU : x ∈ Rhat lam n m ⁻¹' ((fun z => rcp (f z)) '' Metric.ball 0 t) := ⟨u, mem_ball_zero_iff.2 ht1, hux⟩
      have h4 : x ∈ closure ((fun v => (X v : Sph)) '' Metric.closedBall 0 s) := by
        refine closure_mono ?_ (hU.inter_closure ⟨hxU, hxc⟩)
        rintro _ ⟨⟨z, hz, hz'⟩, v, hv, rfl⟩
        refine ⟨v, ?_, rfl⟩
        beta_reduce at hz'
        rw [hconj v hv] at hz'
        have h5 := F.inj (Metric.ball_subset_ball ht2.le hz) (pow_ball hm hv) (coe_injective (rcp.injective hz'))
        rw [h5, mem_ball_zero_iff, norm_pow, ← hs] at hz
        exact mem_closedBall_zero_iff.2 (lt_of_pow_lt_pow_left₀ m hs0 hz).le
      rw [hK.closure_eq] at h4
      exact image_mono (Metric.closedBall_subset_ball hs1) h4
    have hTp : IsPreconnected (Trap lam n m) := isPreconnected_connectedComponentIn
    obtain ⟨y, -, h3, h4⟩ := hTp _ (closure ((fun v => (X v : Sph)) '' Metric.ball 0 1))ᶜ himo isClosed_closure.isOpen_compl
      (fun y hy => by
        by_cases h : y ∈ closure ((fun v => (X v : Sph)) '' Metric.ball 0 1)
        · exact Or.inl (hcl y hy h)
        · exact Or.inr h)
      ⟨_, himT ⟨0, hb0, rfl⟩, ⟨0, hb0, rfl⟩⟩ ⟨x, hx, fun h => hxn (hcl x hx h)⟩
    exact h4 (subset_closure h3)
  refine ⟨X, hhol, hinj, hX0, himg, hconj, ?_⟩
  -- the symmetry
  have hN : n + m ≠ 0 := by omega
  have hω := omega_pow_self hN
  have hω0 := omega_ne_zero (n + m)
  have hω1 : ‖omega (n + m)‖ = 1 := norm_eq_one_of_pow_eq_one hω hN
  have hωb : ∀ v ∈ Metric.ball (0 : ℂ) 1, omega (n + m) * v ∈ Metric.ball (0 : ℂ) 1 := fun v hv => by
    rw [mem_b, norm_mul, hω1, one_mul]; exact mem_b.1 hv
  have hfω : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (omega (n + m) ^ m * z) = omega (n + m) ^ m * f z := fun z hz => by
    have := coord_symm hn hm F.hol F.inj F.zero F.norm F.img F.conj (ω := (omega (n + m) ^ m)⁻¹)
      (by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hω, one_pow, inv_one]) z hz
    rwa [inv_inv] at this
  let X' : ℂ → ℂ := fun v => (omega (n + m))⁻¹ * X (omega (n + m) * v)
  have hX' : Lft lam n m f X' := by
    refine ⟨continuousOn_const.mul (hcont.comp (by fun_prop) fun v hv => hωb v hv.1), fun v hv h0 => ?_⟩
    obtain ⟨h3, h4⟩ := hL.2 _ (hωb v hv) (mul_ne_zero hω0 h0)
    refine ⟨mul_ne_zero (inv_ne_zero hω0) h3, ?_⟩
    have h5 : (omega (n + m))⁻¹ ^ n = omega (n + m) ^ m := by
      rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left (by rw [← pow_add, add_comm m n, hω])).symm
    have h6 : R lam n m ((omega (n + m))⁻¹ * X (omega (n + m) * v)) = (omega (n + m))⁻¹ ^ n * R lam n m (X (omega (n + m) * v)) := by
      have h7 : ((omega (n + m))⁻¹) ^ (n + m) = 1 := by rw [inv_pow, hω, inv_one]
      have h8 : ((omega (n + m))⁻¹) ^ n * ((omega (n + m))⁻¹) ^ m = 1 := by rw [← pow_add, h7]
      have h9 : ((omega (n + m))⁻¹) ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero hω0)
      generalize X (omega (n + m) * v) = x at h3 ⊢
      generalize (omega (n + m))⁻¹ = o at *
      rw [R, R, mul_pow, mul_pow, mul_add]
      congr 1
      field_simp
      linear_combination -h8
    change R lam n m _ = _
    rw [h6, h4, mul_pow, hfω _ (pow_ball hm hv), h5, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hω0), one_mul]
  have hX'l : Tendsto (fun v => X' v / v) (𝓝[≠] 0) (𝓝 a) := by
    have := (hlimζ _ hω0).const_mul (omega (n + m))⁻¹
    rw [inv_mul_cancel_left₀ hω0] at this
    exact this.congr fun v => by simp only [X']; ring
  -- `X'(v)` is a point of the trap door over the same point of `B`
  let v₁ : ℂ := 1 / 2
  have hv₁ : v₁ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_b]; norm_num [v₁]
  have hv₁0 : v₁ ≠ 0 := by norm_num [v₁]
  have hT : (X' v₁ : Sph) ∈ Trap lam n m := by
    have hsub : (fun v => (X' v : Sph)) '' Metric.ball 0 1 ⊆ Trap lam n m := by
      have hc' : ContinuousOn X' (Metric.ball 0 1) := continuousOn_const.mul (hcont.comp (by fun_prop) fun v hv => hωb v hv)
      have h00 : X' 0 = 0 := by simp only [X']; rw [mul_zero, hX0, mul_zero]
      refine ((convex_ball (0 : ℂ) 1).isPreconnected.image _ (continuous_coe.comp_continuousOn hc')).subset_connectedComponentIn
        ⟨0, hb0, congrArg _ h00⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      by_cases h0 : v = 0
      · rw [h0]; change (X' 0 : Sph) ∈ _; rw [h00]; exact zero_mem_basin
      · refine (R_mem_basin (X' v : Sph)).1 (connectedComponentIn_subset (basin lam n m) ∞ ?_)
        change Rhat lam n m (X' v : Sph) ∈ Bas lam n m
        rw [Rhat_coe (hX'.2 v hv h0).1, (hX'.2 v hv h0).2]
        exact F.inv_mem hlam hn hm (pow_ball hm hv) (pow_ne_zero _ h0)
    exact hsub ⟨v₁, hv₁, rfl⟩
  rw [← himg] at hT
  obtain ⟨v₂, hv₂, h3⟩ := hT
  have h3 : X v₂ = X' v₁ := coe_injective h3
  obtain ⟨ζ, z1, z2, rfl⟩ := hfib v₁ hv₁ v₂ hv₂ hv₁0 (by
    rw [h3, Rhat_coe (hL.2 _ hv₁ hv₁0).1, Rhat_coe (hX'.2 _ hv₁ hv₁0).1, (hL.2 _ hv₁ hv₁0).2, (hX'.2 _ hv₁ hv₁0).2])
  have h4 := F.lft_unique hlam hn hm hcv hX' (hrotL ζ z2) hv₁ hv₁0 h3.symm
  have h5 := hone ζ z1 X' hX'l h4
  intro v hv
  by_cases h0 : v = 0
  · rw [h0, mul_zero, hX0, mul_zero]
  · have h6 := h4 v hv h0
    simp only [X'] at h6
    rw [h5, one_mul] at h6
    rw [← h6, mul_inv_cancel_left₀ hω0]

end OpenCoord

end Gasket
