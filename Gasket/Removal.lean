import Gasket.AreaZero
import Gasket.Weyl
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Rigidity: conjugacies which are conformal on the Fatou set are entire

Let the homeomorphism `Ψ` conjugate two postcritically finite maps `f`, `g`, and let it be holomorphic off the Julia set. The partition of unity `χ_i` near the Julia
set of `f` is pulled back by `f^k`. On a pullback `U'` the Dirichlet integral of the pulled back function is bounded, because it is invariant under conformal
maps, and the oscillation of `Ψ` is at most a constant times the root of the area of a pullback for `g`. As the Julia set has area zero, the
criterion `removable` applies.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric MeasureTheory
open OnePoint hiding some
open scoped Manifold

variable {P Q P' Q' : ℂ[X]} {n n' : ℕ}

/-- **Pullbacks of discs lie near the Julia set.** -/
theorem Pcf.pull_small (D : Pcf P Q n) (hinv : ∀ x, ratMap P Q x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q)) {z : ℂ} (hz : z ∈ JJ P Q) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ∀ η > 0, ∀ᶠ k in atTop, pull P Q k (ball z ε) ⊆ thickening η (JJ P Q) := by
  have DR := D.toRatData
  obtain ⟨N, ε₁, hε₁, hd⟩ := D.exists_disc hz
  have hd := hd ε₁ hε₁ le_rfl
  have hN := hd.hN
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hinvk : ∀ k x, (ratMap P Q)^[k] x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hinv, ih]
  refine ⟨ε₁ * (1 / 2) ^ N, by positivity, fun ε hε η hη => ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  have key : ∀ j : ℕ, ∃ (k : ℕ) (G : ℂ → ℂ), j ≤ k ∧ Branch P Q z ε₁ N k G ∧ ∃ s ∈ closedBall (0 : ℂ) (1 / 2), G s ∉ thickening η (JJ P Q) := by
    intro j
    obtain ⟨k, hk, hkj⟩ := (hcon.and_eventually (eventually_ge_atTop j)).exists
    obtain ⟨y, ⟨w, hw, hwy⟩, hy⟩ := not_subset.1 hk
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((w - z) / ε₁) hN
    have hε0 : (ε₁ : ℂ) ≠ 0 := by exact_mod_cast hε₁.ne'
    have h1 : z + ε₁ * s ^ N = w := by rw [hs]; field_simp; ring
    have h2 : ‖s‖ ≤ 1 / 2 := by
      have h3 : ‖s‖ ^ N ≤ (1 / 2) ^ N := by
        rw [← norm_pow, hs, norm_div, norm_real, Real.norm_of_nonneg hε₁.le, div_le_iff₀ hε₁]
        rw [mem_ball, dist_eq_norm] at hw
        linarith
      exact le_of_pow_le_pow_left₀ hN.ne' (by norm_num) h3
    obtain ⟨G, B, hG⟩ := hd.ex k s (mem_ball_zero_iff.2 (by linarith)) y (by rw [← hwy, h1])
    exact ⟨k, G, hkj, B, s, mem_closedBall_zero_iff.2 h2, hG ▸ hy⟩
  choose k G hk B s hs hbad using key
  have hG0 : ∀ j, G j 0 ∈ JJ P Q := by
    intro j
    change (G j 0 : Sph) ∈ frontier (ratBasin P Q)
    rw [← hinvk (k j), (B j).e 0 h0, zero_pow hN.ne', mul_zero, add_zero]
    exact hz
  have h1 := shrink_seq DR (h := fun s => z + ε₁ * s ^ N) (M := ‖z‖ + ε₁) (fun s hs => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hε₁.le]
      gcongr
      exact mul_le_of_le_one_right hε₁.le (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hs).le))
    (tendsto_atTop_mono hk tendsto_id) (fun j => (B j).d) (fun j => (B j).e) h0 (fun j => frontier_subset_closure (hG0 j)) (r := 1 / 2) (by norm_num) hη
  obtain ⟨j, hj⟩ := h1.exists
  refine hbad j (mem_thickening_iff.2 ⟨G j 0, hG0 j, ?_⟩)
  rw [dist_eq_norm]
  exact hj _ (hs j) _ (mem_closedBall_self (by norm_num))

/-! ### One pullback -/

open Classical in
/-- the function `χ ∘ f^k` on one pullback, and `0` outside -/
noncomputable def cut (P Q : ℂ[X]) (k : ℕ) (G : ℂ → ℂ) (χ : ℂ → ℝ) (w : ℂ) : ℂ :=
  if w ∈ G '' ball 0 1 then ((χ (low ((ratMap P Q)^[k] (w : Sph))) : ℝ) : ℂ) else 0

/-- the integral over an open set, estimated by the Dirichlet integral -/
theorem dirichlet_estimate {ψ : ℂ → ℂ} {U : Set ℂ} (hC : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) (hUo : IsOpen U)
    (hψ0 : ∀ w ∉ U, ψ w = 0 ∧ fderiv ℝ ψ w = 0) (hψ1 : ∀ w ∈ U, ‖ψ w‖ ≤ 1) {E : ℝ}
    (hdir : ∫ w in U, ‖fderiv ℝ ψ w‖ ^ 2 ≤ 4 * E ^ 2)
    {F : ℂ → ℂ} (hF : Continuous F) {c : ℂ} {o V : ℝ} (ho : 0 ≤ o) (hoF : ∀ w ∈ U, ‖F w - c‖ ≤ o) (hV : volume U = ENNReal.ofReal V) (hV0 : 0 < V) :
    ∫ w, ‖F w - c‖ * (‖ψ w‖ + ‖fderiv ℝ ψ w‖) ≤ o * (V + √V * (4 * E ^ 2 + 1) / 2) := by
  have hb : Continuous fun w => ‖fderiv ℝ ψ w‖ := (hC.continuous_fderiv one_ne_zero).norm
  have hf0 : ∀ w ∉ tsupport ψ, fderiv ℝ ψ w = 0 := by
    intro w hw
    have h3 : ψ =ᶠ[𝓝 w] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hw
    rw [h3.fderiv_eq]; simp
  have hbs : HasCompactSupport fun w => ‖fderiv ℝ ψ w‖ := HasCompactSupport.intro hcs fun w hw => by rw [hf0 w hw, norm_zero]
  have hb2s : HasCompactSupport fun w => ‖fderiv ℝ ψ w‖ ^ 2 := HasCompactSupport.intro hcs fun w hw => by
    rw [hf0 w hw, norm_zero]; norm_num
  have hb2c : Continuous fun w => ‖fderiv ℝ ψ w‖ ^ 2 := hb.pow 2
  have hb2 : Integrable fun w => ‖fderiv ℝ ψ w‖ ^ 2 := hb2c.integrable_of_hasCompactSupport hb2s
  have hvol : volume U < ⊤ := by rw [hV]; exact ENNReal.ofReal_lt_top
  have hVr : (volume.real U) = V := by rw [Measure.real, hV, ENNReal.toReal_ofReal hV0.le]
  have hsq : 0 < √V := Real.sqrt_pos.2 hV0
  have hsq2 : √V * √V = V := Real.mul_self_sqrt hV0.le
  have hk : ∀ a : ℝ, IntegrableOn (fun _ : ℂ => a) U := fun a => integrableOn_const hvol.ne
  have hset : ∫ w, ‖F w - c‖ * (‖ψ w‖ + ‖fderiv ℝ ψ w‖) = ∫ w in U, ‖F w - c‖ * (‖ψ w‖ + ‖fderiv ℝ ψ w‖) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    rw [(hψ0 w hw).1, (hψ0 w hw).2]; simp
  rw [hset]
  have hint : IntegrableOn (fun w => o * (1 + (√V * ‖fderiv ℝ ψ w‖ ^ 2 + 1 / √V) / 2)) U := by
    refine Integrable.const_mul ?_ _
    refine (hk _).add (Integrable.div_const ?_ _)
    exact (hb2.integrableOn.const_mul _).add (hk _)
  calc ∫ w in U, ‖F w - c‖ * (‖ψ w‖ + ‖fderiv ℝ ψ w‖) ≤ ∫ w in U, o * (1 + (√V * ‖fderiv ℝ ψ w‖ ^ 2 + 1 / √V) / 2) := by
        refine setIntegral_mono_on ?_ hint hUo.measurableSet fun w hw => ?_
        · refine Integrable.integrableOn (Continuous.integrable_of_hasCompactSupport ((hF.sub continuous_const).norm.mul (hC.continuous.norm.add hb)) ?_)
          exact (hcs.norm.add hbs).mul_left
        · refine mul_le_mul (hoF w hw) ?_ (by positivity) ho
          have h1 : ‖ψ w‖ ≤ 1 := by
            exact hψ1 w hw
          have h2 : ‖fderiv ℝ ψ w‖ ≤ (√V * ‖fderiv ℝ ψ w‖ ^ 2 + 1 / √V) / 2 := by
            set b := ‖fderiv ℝ ψ w‖
            have h3 : √V * b ^ 2 + 1 / √V - 2 * b = (√V * b - 1) ^ 2 / √V := by field_simp; ring
            have h4 : 0 ≤ (√V * b - 1) ^ 2 / √V := by positivity
            linarith
          linarith
    _ = o * (V + (√V * (∫ w in U, ‖fderiv ℝ ψ w‖ ^ 2) + 1 / √V * V) / 2) := by
        have i1 : IntegrableOn (fun w => √V * ‖fderiv ℝ ψ w‖ ^ 2) U := hb2.integrableOn.const_mul _
        have i2 : IntegrableOn (fun w => √V * ‖fderiv ℝ ψ w‖ ^ 2 + 1 / √V) U := i1.add (hk _)
        have i3 : IntegrableOn (fun w => (√V * ‖fderiv ℝ ψ w‖ ^ 2 + 1 / √V) / 2) U := i2.div_const 2
        have e1 : ∫ w in U, (√V * ‖fderiv ℝ ψ w‖ ^ 2 + 1 / √V) = √V * (∫ w in U, ‖fderiv ℝ ψ w‖ ^ 2) + 1 / √V * V :=
          (integral_add i1 (hk _)).trans (by rw [integral_const_mul, setIntegral_const, hVr, smul_eq_mul, mul_comm V])
        have e2 : ∫ w in U, (√V * ‖fderiv ℝ ψ w‖ ^ 2 + 1 / √V) / 2 = (√V * (∫ w in U, ‖fderiv ℝ ψ w‖ ^ 2) + 1 / √V * V) / 2 := by
          rw [integral_div, e1]
        have e3 := (integral_add (hk 1) i3).trans (by rw [e2, setIntegral_const, hVr, smul_eq_mul, mul_one])
        rw [integral_const_mul]
        exact congrArg _ e3
    _ ≤ o * (V + √V * (4 * E ^ 2 + 1) / 2) := by
        have h1 : 1 / √V * V = √V := by rw [div_mul_eq_mul_div, one_mul, div_eq_iff hsq.ne', hsq2]
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ ho
        have := mul_le_mul_of_nonneg_left hdir hsq.le
        linarith

section one

variable {z : ℂ} {ε : ℝ} {N k : ℕ} {G : ℂ → ℂ} (B : Branch P Q z ε N k G) (D : RatData P Q n) (hε : 0 < ε) (hN : 0 < N) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ)
  (hsupp : tsupport χ ⊆ ball z ε)
include B

theorem cut_G {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) : cut P Q k G χ (G s) = ((χ (z + ε * s ^ N) : ℝ) : ℂ) := by
  rw [cut, if_pos ⟨s, hs, rfl⟩, B.e s hs, low_coe]

include D hε hN hχ hsupp

theorem cut_facts : ContDiff ℝ 1 (cut P Q k G χ) ∧ HasCompactSupport (cut P Q k G χ) ∧ tsupport (cut P Q k G χ) ⊆ G '' ball 0 1 := by
  have hUo : IsOpen (G '' ball 0 1) := B.isOpen_image hε hN isOpen_ball subset_rfl
  -- the support comes from a smaller disc
  obtain ⟨t, ht1, hts⟩ : ∃ t : ℝ, t < 1 ∧ ∀ s ∈ ball (0 : ℂ) 1, z + ε * s ^ N ∈ tsupport χ → s ∈ closedBall (0 : ℂ) t := by
    have hK : IsCompact (tsupport χ) := (isCompact_closedBall z ε).of_isClosed_subset (isClosed_tsupport χ) (hsupp.trans ball_subset_closedBall)
    rcases (tsupport χ).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, fun s _ h => absurd h (by rw [he]; exact notMem_empty _)⟩
    obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn hne (f := fun w => dist w z) (continuous_id.dist continuous_const).continuousOn
    have ha1 : dist a z / ε < 1 := (div_lt_one hε).2 (hsupp ha)
    have ha0 : 0 ≤ dist a z / ε := by positivity
    refine ⟨(dist a z / ε) ^ ((1 : ℝ) / N), Real.rpow_lt_one ha0 ha1 (by positivity), fun s hs h => ?_⟩
    have h1 : dist (z + ε * s ^ N) z ≤ dist a z := hmax h
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hε.le] at h1
    rw [mem_closedBall_zero_iff]
    refine le_of_pow_le_pow_left₀ hN.ne' (Real.rpow_nonneg ha0 _) ?_
    rw [← Real.rpow_natCast ((dist a z / ε) ^ ((1 : ℝ) / N)), ← Real.rpow_mul ha0, one_div_mul_cancel (by exact_mod_cast hN.ne'), Real.rpow_one, le_div_iff₀ hε]
    linarith
  set K := G '' closedBall 0 t with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (B.d.continuousOn.mono (closedBall_subset_ball ht1))
  have hKU : K ⊆ G '' ball 0 1 := image_mono (closedBall_subset_ball ht1)
  have hoff : ∀ w ∉ K, cut P Q k G χ w = 0 := by
    intro w hw
    by_cases h1 : w ∈ G '' ball 0 1
    · obtain ⟨s, hs, rfl⟩ := h1
      rw [cut_G B hs]
      have h2 : z + ε * s ^ N ∉ tsupport χ := fun h => hw ⟨s, hts s hs h, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport h2, ofReal_zero]
    · exact if_neg h1
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, HasCompactSupport.intro hKc hoff,
    (closure_minimal (fun w (hw : cut P Q k G χ w ≠ 0) => by_contra fun h => hw (hoff w h)) hKc.isClosed).trans hKU⟩
  by_cases hw : w ∈ K
  · have h1 : cut P Q k G χ =ᶠ[𝓝 w] fun w => ((χ (low ((ratMap P Q)^[k] (w : Sph))) : ℝ) : ℂ) := by
      filter_upwards [hUo.mem_nhds (hKU hw)] with y hy using if_pos hy
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    have h2 : (ratMap P Q)^[k] (w : Sph) ≠ ∞ := by
      obtain ⟨s, hs, rfl⟩ := hKU hw
      rw [B.e s hs]; exact coe_ne_infty _
    exact ofRealCLM.contDiff.contDiffAt.comp w (hχ.contDiffAt.comp w ((D.iter_analytic k h2).contDiffAt.restrict_scalars ℝ))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hw] with y hy using hoff y hy

/-- **The Dirichlet integral is conformally invariant**; here the bound which we need. -/
theorem cut_dirichlet {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ s ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun s : ℂ => ((χ (z + ε * s ^ N) : ℝ) : ℂ)) s‖ ≤ E) :
    ∫⁻ w in G '' ball 0 1, ‖fderiv ℝ (cut P Q k G χ) w‖ₑ ^ 2 ≤ ENNReal.ofReal (E ^ 2) * volume (ball (0 : ℂ) 1) := by
  have hC := (cut_facts B D hε hN hχ hsupp).1
  refine (lintegral_image_le isOpen_ball B.d _).trans ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_ball fun s hs => ?_
  have hGd := (B.d.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  set a := deriv G s with ha
  set T := fderiv ℝ (cut P Q k G χ) (G s) with hT
  have h1 : HasFDerivAt (cut P Q k G χ ∘ G) (T.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)) s :=
    ((hC.differentiable one_ne_zero) (G s)).hasFDerivAt.comp s (hGd.hasFDerivAt.restrictScalars ℝ)
  have h2 : cut P Q k G χ ∘ G =ᶠ[𝓝 s] fun s : ℂ => ((χ (z + ε * s ^ N) : ℝ) : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hs] with y hy using cut_G B hy
  have h3 := hE s hs
  rw [← h2.fderiv_eq, h1.fderiv] at h3
  have h4 : ‖a‖ * ‖T‖ ≤ E := by
    by_cases ha0 : a = 0
    · rw [ha0, norm_zero, zero_mul]; exact hE0
    have h5 : ‖T‖ ≤ E / ‖a‖ := by
      refine T.opNorm_le_bound (by positivity) fun v => ?_
      have h6 := (T.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)).le_opNorm (v / a)
      have h7 : (T.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)) (v / a) = T v := by
        simp [ha0]
      rw [h7, norm_div] at h6
      calc ‖T v‖ ≤ E * (‖v‖ / ‖a‖) := h6.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
        _ = E / ‖a‖ * ‖v‖ := by ring
    calc ‖a‖ * ‖T‖ ≤ ‖a‖ * (E / ‖a‖) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ = E := by field_simp
  calc ‖a‖ₑ ^ 2 * ‖T‖ₑ ^ 2 = ENNReal.ofReal ((‖a‖ * ‖T‖) ^ 2) := by
        rw [← mul_pow, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ ≤ ENNReal.ofReal (E ^ 2) := ENNReal.ofReal_le_ofReal (by gcongr)

/-- the Dirichlet integral as an integral with real values -/
theorem cut_dirichlet' {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ s ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun s : ℂ => ((χ (z + ε * s ^ N) : ℝ) : ℂ)) s‖ ≤ E) :
    ∫ w in G '' ball 0 1, ‖fderiv ℝ (cut P Q k G χ) w‖ ^ 2 ≤ 4 * E ^ 2 := by
  have hC := (cut_facts B D hε hN hχ hsupp).1
  have hm : Continuous fun w => ‖fderiv ℝ (cut P Q k G χ) w‖ ^ 2 := (hC.continuous_fderiv one_ne_zero).norm.pow 2
  have h1 := cut_dirichlet B D hε hN hχ hsupp hE0 hE
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity) hm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have h2 : ∀ w, ENNReal.ofReal (‖fderiv ℝ (cut P Q k G χ) w‖ ^ 2) = ‖fderiv ℝ (cut P Q k G χ) w‖ₑ ^ 2 := fun w => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [h2]
  refine h1.trans ?_
  rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, mul_comm, show (4 : ℝ) * E ^ 2 = 4 * (E ^ 2) from rfl, ENNReal.ofReal_mul (by norm_num)]
  gcongr
  rw [show ENNReal.ofReal 4 = ((4 : NNReal) : ENNReal) by simp]
  exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by simpa using Real.pi_lt_four.le))

/-- **The estimate for one pullback** -/
theorem cut_estimate (hχ1 : ∀ w, ‖χ w‖ ≤ 1) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ s ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun s : ℂ => ((χ (z + ε * s ^ N) : ℝ) : ℂ)) s‖ ≤ E)
    {F : ℂ → ℂ} (hF : Continuous F) {c : ℂ} {o V : ℝ} (ho : 0 ≤ o) (hoF : ∀ w ∈ G '' ball 0 1, ‖F w - c‖ ≤ o) (hV : volume (G '' ball 0 1) = ENNReal.ofReal V) (hV0 : 0 < V) :
    ∫ w, ‖F w - c‖ * (‖cut P Q k G χ w‖ + ‖fderiv ℝ (cut P Q k G χ) w‖) ≤ o * (V + √V * (4 * E ^ 2 + 1) / 2) := by
  obtain ⟨hC, hcs, hcU⟩ := cut_facts B D hε hN hχ hsupp
  have hUo : IsOpen (G '' ball 0 1) := B.isOpen_image hε hN isOpen_ball subset_rfl
  refine dirichlet_estimate hC hcs hUo (fun w hw => ?_) (fun w hw => ?_) (cut_dirichlet' B D hε hN hχ hsupp hE0 hE) hF ho hoF hV hV0
  · have h3 : cut P Q k G χ =ᶠ[𝓝 w] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hw (hcU h)
    exact ⟨h3.eq_of_nhds, by rw [h3.fderiv_eq]; simp⟩
  · rw [cut, if_pos hw, norm_real]; exact hχ1 _

end one

/-! ### All pullbacks of one disc -/

/-- the images of the branches with different centres are disjoint -/
theorem Branch.disj {z : ℂ} {ε : ℝ} {N k : ℕ} {G G' : ℂ → ℂ} (B : Branch P Q z ε N k G) (B' : Branch P Q z ε N k G') (D : RatData P Q n) (hε : 0 < ε) (hN : 0 < N)
    (hne : G 0 ≠ G' 0) : Disjoint (G '' ball 0 1) (G' '' ball 0 1) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro h
  exact hne (B.centre hε hN B' (B.image_eq D hε hN B' h ▸ ⟨0, mem_ball_self one_pos, rfl⟩)).symm

theorem Branch.sub_pull {z : ℂ} {ε : ℝ} {N k : ℕ} {G : ℂ → ℂ} (B : Branch P Q z ε N k G) (hε : 0 < ε) (hN : 0 < N) : G '' ball 0 1 ⊆ pull P Q k (ball z ε) := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨_, ?_, (B.e s hs).symm⟩
  have := B.maps hε hN le_rfl hs
  rwa [one_pow, mul_one] at this

theorem Branch.vol_pos {z : ℂ} {ε : ℝ} {N k : ℕ} {G : ℂ → ℂ} (B : Branch P Q z ε N k G) (hε : 0 < ε) (hN : 0 < N) : 0 < volume (G '' ball 0 1) :=
  (B.isOpen_image hε hN isOpen_ball subset_rfl).measure_pos _ ⟨_, 0, mem_ball_self one_pos, rfl⟩

/-- the sum of the areas -/
theorem sum_vol (D : RatData P Q n) {z : ℂ} {ε : ℝ} {N k : ℕ} (hε : 0 < ε) (hN : 0 < N) {ι : Type*} (s : Finset ι) (G : ι → ℂ → ℂ) (hG : ∀ i ∈ s, Branch P Q z ε N k (G i))
    (hinj : ∀ i ∈ s, ∀ j ∈ s, G i 0 = G j 0 → i = j) (hfin : volume (pull P Q k (ball z ε)) ≠ ⊤) :
    (∀ i ∈ s, volume (G i '' ball 0 1) = ENNReal.ofReal (volume.real (G i '' ball 0 1)) ∧ 0 < volume.real (G i '' ball 0 1)) ∧
      ∑ i ∈ s, volume.real (G i '' ball 0 1) ≤ volume.real (pull P Q k (ball z ε)) := by
  have hf : ∀ i ∈ s, volume (G i '' ball 0 1) ≠ ⊤ := fun i hi => ne_top_of_le_ne_top hfin (measure_mono ((hG i hi).sub_pull hε hN))
  refine ⟨fun i hi => ⟨(ENNReal.ofReal_toReal (hf i hi)).symm, ENNReal.toReal_pos ((hG i hi).vol_pos hε hN).ne' (hf i hi)⟩, ?_⟩
  rw [← measureReal_biUnion_finset (fun i hi j hj hij => (hG i hi).disj (hG j hj) D hε hN fun h => hij (hinj i hi j hj h))
    (fun i hi => ((hG i hi).isOpen_image hε hN isOpen_ball subset_rfl).measurableSet) hf]
  exact measureReal_mono (iUnion₂_subset fun i hi => (hG i hi).sub_pull hε hN) hfin

/-- pullbacks of discs are bounded -/
theorem RatData.pull_bounded (D : RatData P Q n) (z : ℂ) (ε : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k, volume (pull P Q k (ball z ε)) ≤ ENNReal.ofReal A := by
  obtain ⟨M, hM⟩ := branch_bound D (‖z‖ + ε)
  refine ⟨volume.real (closedBall (0 : ℂ) M), measureReal_nonneg, fun k => ?_⟩
  rw [Measure.real, ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne]
  refine measure_mono ?_
  rintro x ⟨w, hw, hwx⟩
  refine mem_closedBall_zero_iff.2 (hM x w k ?_ hwx.symm)
  rw [mem_ball, dist_eq_norm] at hw
  linarith [norm_le_norm_add_norm_sub' w z]

section level

variable (D : Pcf P Q n) (D' : Pcf P' Q' n') (hinv : ∀ x, ratMap P Q x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q))
  {F : ℂ → ℂ} (hF : Continuous F) (hconj : ∀ (z w : ℂ) (k : ℕ), (ratMap P Q)^[k] (z : Sph) = w → (ratMap P' Q')^[k] (F z : Sph) = F w)
  (hFi : Injective F)
include D D' hinv hF hconj hFi

theorem level_small {z : ℂ} {ε ε' : ℝ} {N N' : ℕ} (hd : Disc P Q z ε N) (hd' : Disc P' Q' (F z) ε' N')
    (hball : ∀ w ∈ ball z ε, F w ∈ ball (F z) (ε' * (1 / 2) ^ N')) (hpull : ∀ η > 0, ∀ᶠ k in atTop, pull P Q k (ball z ε) ⊆ thickening η (JJ P Q))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hsupp : tsupport χ ⊆ ball z ε) (hχ1 : ∀ w, ‖χ w‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ (s : Finset ℂ) (G : ℂ → ℂ → ℂ), (∀ x ∈ s, Branch P Q z ε N k (G x) ∧ G x 0 = x) →
      ∑ x ∈ s, ∫ w, ‖F w - F x‖ * (‖cut P Q k (G x) χ w‖ + ‖fderiv ℝ (cut P Q k (G x) χ) w‖) ≤ δ := by
  have DR := D.toRatData
  have DR' := D'.toRatData
  have hε := hd.hε
  have hN := hd.hN
  have hε' := hd'.hε
  have hN' := hd'.hN
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the gradient of `χ (z + ε s^N)`
  obtain ⟨E, hE0, hE⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ s ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun s : ℂ => ((χ (z + ε * s ^ N) : ℝ) : ℂ)) s‖ ≤ E := by
    have h1 : ContDiff ℝ 1 (fun s : ℂ => ((χ (z + ε * s ^ N) : ℝ) : ℂ)) :=
      ofRealCLM.contDiff.comp (hχ.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.pow N))))
    obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (h1.continuous_fderiv one_ne_zero).continuousOn
    exact ⟨E, (norm_nonneg _).trans (hE 0 (mem_closedBall_self zero_le_one)), fun s hs => hE s (ball_subset_closedBall hs)⟩
  obtain ⟨A, hA0, hA⟩ := DR'.pull_bounded (F z) ε'
  set c : ℝ := (4 * E ^ 2 + 1) / 2 with hc
  have hc0 : 0 < c := by positivity
  set X : ℝ := 16 * N' * A with hX
  have hX0 : 0 ≤ X := by positivity
  set θ : ℝ := δ / ((1 + c) * X + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθX : (1 + c) * X * θ ≤ δ := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  -- the pullbacks have small area
  set v₀ : ℝ := min 1 (δ * θ / (1 + c)) with hv₀
  have hv₀0 : 0 < v₀ := by positivity
  have hsmall : ∀ᶠ k in atTop, volume (pull P Q k (ball z ε)) ≤ ENNReal.ofReal v₀ := by
    obtain ⟨hJc, -⟩ := DR.JJ_facts fun x hx => (hinv x).2 hx
    have h1 := tendsto_measure_thickening_of_isClosed (μ := volume) (s := JJ P Q)
      ⟨1, one_pos, (hJc.isBounded.thickening).measure_lt_top.ne⟩ hJc.isClosed
    rw [D.area_zero fun x hx => (hinv x).2 hx] at h1
    obtain ⟨η, hη, hη0⟩ := ((h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hv₀0))).and self_mem_nhdsWithin).exists
    filter_upwards [hpull η hη0] with k hk
    exact (measure_mono hk).trans hη
  filter_upwards [hsmall] with k hk s G hG
  have hvk : volume.real (pull P Q k (ball z ε)) ≤ v₀ := ENNReal.toReal_le_of_le_ofReal hv₀0.le hk
  obtain ⟨hV, hVsum⟩ := sum_vol DR hε hN s G (fun x hx => (hG x hx).1) (fun x hx y hy h => by rw [(hG x hx).2, (hG y hy).2] at h; exact h)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
  -- the branches of the other map
  have hH : ∀ x ∈ s, ∃ H, Branch P' Q' (F z) ε' N' k H ∧ H 0 = F x := by
    intro x hx
    refine hd'.ex k 0 h0 (F x) ?_
    rw [zero_pow hN'.ne', mul_zero, add_zero]
    refine hconj x z k ?_
    have h1 := (hG x hx).1.e 0 h0
    rwa [(hG x hx).2, zero_pow hN.ne', mul_zero, add_zero] at h1
  choose! H hHb hH0 using hH
  have hAk := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hA k)
  obtain ⟨hV', hVsum'⟩ := sum_vol DR' hε' hN' s H hHb (fun x hx y hy h => by rw [hH0 x hx, hH0 y hy] at h; exact hFi h) hAk
  have hAs : ∑ x ∈ s, volume.real (H x '' ball 0 1) ≤ A := hVsum'.trans (ENNReal.toReal_le_of_le_ofReal hA0 (hA k))
  -- one term
  have hterm : ∀ x ∈ s, ∫ w, ‖F w - F x‖ * (‖cut P Q k (G x) χ w‖ + ‖fderiv ℝ (cut P Q k (G x) χ) w‖) ≤
      (1 + c) / 2 * (θ * (16 * N' * volume.real (H x '' ball 0 1)) + volume.real (G x '' ball 0 1) / θ) := by
    intro x hx
    obtain ⟨Bx, hx0⟩ := hG x hx
    set V := volume.real (G x '' ball 0 1) with hVdef
    set Y := 16 * N' * volume.real (H x '' ball 0 1) with hY
    have hY0 : 0 ≤ Y := by positivity
    have hosc : ∀ w ∈ G x '' ball 0 1, ‖F w - F x‖ ≤ √Y := by
      have h1 : F '' (G x '' ball 0 1) ⊆ H x '' ball 0 (1 / 2) := by
        refine (hHb x hx).contains DR' hε' hN' (by norm_num) (by norm_num)
          (((convex_ball _ _).isPreconnected.image _ Bx.d.continuousOn).image _ hF.continuousOn) ?_ ?_
        · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          have h2 := Bx.maps hε hN le_rfl hs
          rw [one_pow, mul_one] at h2
          exact ⟨_, hball _ h2, hconj _ _ k (Bx.e s hs)⟩
        · exact ⟨F x, ⟨x, ⟨0, h0, hx0⟩, rfl⟩, ⟨0, h0, hH0 x hx⟩⟩
      intro w hw
      obtain ⟨t, ht, htw⟩ := h1 ⟨w, hw, rfl⟩
      have h2 := osc_le (hHb x hx).d ((hHb x hx).valence hε' hN') measureReal_nonneg (hV' x hx).1.le (r := 1 / 2) (by norm_num)
        (ball_subset_closedBall ht) (mem_closedBall_self (by norm_num))
      rw [htw, hH0 x hx] at h2
      refine Real.le_sqrt_of_sq_le (h2.trans (le_of_eq ?_))
      rw [hY]; ring
    have h3 := cut_estimate Bx DR hε hN hχ hsupp hχ1 hE0 hE hF (Real.sqrt_nonneg Y) hosc (hV x hx).1 (hV x hx).2
    have hV0 := (hV x hx).2
    have hV1 : V ≤ 1 := by
      have h4 := Finset.single_le_sum (f := fun x => volume.real (G x '' ball 0 1)) (fun _ _ => measureReal_nonneg) hx
      exact h4.trans (hVsum.trans (hvk.trans (min_le_left _ _)))
    have hsq2 : √V * √V = V := Real.mul_self_sqrt hV0.le
    have hsq1 : √V ≤ 1 := Real.sqrt_le_one.2 hV1
    have hsq0 : 0 ≤ √V := Real.sqrt_nonneg _
    have h4 : V + √V * (4 * E ^ 2 + 1) / 2 ≤ (1 + c) * √V := by
      have : V ≤ √V := by nlinarith
      rw [hc]; nlinarith
    have h5 : 2 * (√Y * √V) ≤ θ * Y + V / θ := by
      have h6 : θ * Y + V / θ - 2 * (√Y * √V) = (θ * √Y - √V) ^ 2 / θ := by
        rw [eq_div_iff hθ0.ne']
        have h7 : V / θ * θ = V := div_mul_cancel₀ _ hθ0.ne'
        have h8 : √Y * √Y = Y := Real.mul_self_sqrt hY0
        linear_combination h7 - θ ^ 2 * h8 - hsq2
      have h7 : 0 ≤ (θ * √Y - √V) ^ 2 / θ := by positivity
      linarith
    calc _ ≤ √Y * (V + √V * (4 * E ^ 2 + 1) / 2) := h3
      _ ≤ √Y * ((1 + c) * √V) := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
      _ = (1 + c) / 2 * (2 * (√Y * √V)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
  have h1 : θ * (16 * N' * ∑ x ∈ s, volume.real (H x '' ball 0 1)) ≤ θ * X := by
    rw [hX]; gcongr
  have h2 : (∑ x ∈ s, volume.real (G x '' ball 0 1)) / θ ≤ δ / (1 + c) := by
    rw [div_le_iff₀ hθ0]
    calc _ ≤ v₀ := hVsum.trans hvk
      _ ≤ δ * θ / (1 + c) := min_le_right _ _
      _ = _ := by ring
  calc _ ≤ (1 + c) / 2 * (θ * X + δ / (1 + c)) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = ((1 + c) * X * θ + δ) / 2 := by field_simp
    _ ≤ δ := by linarith

/-- **Rigidity**: a conjugacy which is holomorphic off the Julia set is entire. -/
theorem entire (hFJ : ∀ z ∈ JJ P Q, F z ∈ JJ P' Q') (hhol : ∀ z ∉ JJ P Q, AnalyticAt ℂ F z) : Differentiable ℂ F := by
  have DR := D.toRatData
  obtain ⟨hJc, hJf⟩ := DR.JJ_facts fun x hx => (hinv x).2 hx
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the discs
  have hdata : ∀ z ∈ JJ P Q, ∃ (ε ε' : ℝ) (N N' : ℕ), Disc P Q z ε N ∧ Disc P' Q' (F z) ε' N' ∧ (∀ w ∈ ball z ε, F w ∈ ball (F z) (ε' * (1 / 2) ^ N')) ∧
      ∀ η > 0, ∀ᶠ k in atTop, pull P Q k (ball z ε) ⊆ thickening η (JJ P Q) := by
    intro z hz
    obtain ⟨N', ε', hε', h1⟩ := D'.exists_disc (hFJ z hz)
    have h1 := h1 ε' hε' le_rfl
    obtain ⟨N, ε₀, hε₀, h2⟩ := D.exists_disc hz
    obtain ⟨ε₁, hε₁, h3⟩ := D.pull_small hinv hz
    obtain ⟨ε₂, hε₂, h4⟩ := Metric.mem_nhds_iff.1 (hF.continuousAt (x := z) (ball_mem_nhds (F z) (show 0 < ε' * (1 / 2) ^ N' by positivity)))
    refine ⟨min ε₀ (min ε₁ ε₂), ε', N, N', h2 _ (by positivity) (min_le_left _ _), h1, fun w hw => h4 ?_, h3 _ ((min_le_right _ _).trans (min_le_left _ _))⟩
    exact ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw
  choose! ε ε' N N' hd hd' hball hpull using hdata
  obtain ⟨t, hcov⟩ := hJc.elim_nhds_subcover' (fun z _ => ball z (ε z)) fun z hz => ball_mem_nhds z (hd z hz).hε
  have hcov' : JJ P Q ⊆ ⋃ i : t, ball ((i : JJ P Q) : ℂ) (ε (i : JJ P Q)) := by
    refine fun x hx => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨K, hKc, hJK, hKU⟩ := exists_compact_between hJc (isOpen_iUnion fun i : t => isOpen_ball (x := ((i : JJ P Q) : ℂ)) (ε := ε (i : JJ P Q))) hcov'
  obtain ⟨χ, hχs⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) hKc.isClosed (fun i : t => ball ((i : JJ P Q) : ℂ) (ε (i : JJ P Q))) (fun _ => isOpen_ball) hKU
  have hχc : ∀ i, ContDiff ℝ 1 (χ i) := fun i => ((χ i).contMDiff.contDiff).of_le (by exact_mod_cast le_top)
  have hχ1 : ∀ i w, ‖χ i w‖ ≤ 1 := fun i w => by rw [Real.norm_of_nonneg (χ.nonneg i w)]; exact χ.le_one i w
  refine removable hF hhol fun δ hδ => ?_
  -- the level
  have hlev : ∀ᶠ k in atTop, ∀ i : t, ∀ (s : Finset ℂ) (G : ℂ → ℂ → ℂ), (∀ x ∈ s, Branch P Q ((i : JJ P Q) : ℂ) (ε (i : JJ P Q)) (N (i : JJ P Q)) k (G x) ∧ G x 0 = x) →
      ∑ x ∈ s, ∫ w, ‖F w - F x‖ * (‖cut P Q k (G x) (χ i) w‖ + ‖fderiv ℝ (cut P Q k (G x) (χ i)) w‖) ≤ δ / (t.card + 1) := by
    rw [eventually_all]
    intro i
    have hi := (i : JJ P Q).2
    exact level_small D D' hinv hF hconj hFi (hd _ hi) (hd' _ hi) (hball _ hi) (hpull _ hi) (hχc i) (hχs i) (hχ1 i) (by positivity)
  obtain ⟨k, hk⟩ := hlev.exists
  have hG : ∀ (i : t) (x : ℂ), (ratMap P Q)^[k] (x : Sph) = ((i : JJ P Q) : ℂ) → ∃ G, Branch P Q ((i : JJ P Q) : ℂ) (ε (i : JJ P Q)) (N (i : JJ P Q)) k G ∧ G 0 = x := by
    intro i x hx
    have h1 := hd _ (i : JJ P Q).2
    exact h1.ex k 0 h0 x (by rw [hx, zero_pow h1.hN.ne', mul_zero, add_zero])
  choose! G hGb hG0 using hG
  set fib : t → Finset ℂ := fun i => (DR.fibre_finite k ((i : JJ P Q) : ℂ)).toFinset with hfib
  have hmem : ∀ i x, x ∈ fib i ↔ (ratMap P Q)^[k] (x : Sph) = ((i : JJ P Q) : ℂ) := fun i x => by simp [hfib]
  refine ⟨(_ : t) × ℂ, Finset.univ.sigma fib, fun p => cut P Q k (G p.1 p.2) (χ p.1), fun p => F p.2, ?_, ?_, ?_⟩
  · rintro ⟨i, x⟩ hp
    have hx := (hmem i x).1 (Finset.mem_sigma.1 hp).2
    have h1 := hd _ (i : JJ P Q).2
    have h2 := cut_facts (hGb i x hx) DR h1.hε h1.hN (hχc i) (hχs i)
    exact ⟨h2.1, h2.2.1⟩
  · intro z hz
    -- near `z` the iterate has values in `K`
    obtain ⟨w₀, hw₀, hw₁⟩ := hJf z hz k
    have h1 : pull P Q k (interior K) ∈ 𝓝 z := (DR.isOpen_pull k isOpen_interior).mem_nhds ⟨w₀, hJK hw₀, hw₁.symm⟩
    filter_upwards [h1] with y hy
    obtain ⟨w, hwK, hwy⟩ := hy
    rw [Finset.sum_sigma]
    have h2 : ∀ i : t, ∑ x ∈ fib i, cut P Q k (G i x) (χ i) y = ((χ i w : ℝ) : ℂ) := by
      intro i
      have hi := hd _ (i : JJ P Q).2
      have hval : ∀ x, y ∈ G i x '' ball 0 1 → cut P Q k (G i x) (χ i) y = ((χ i w : ℝ) : ℂ) := fun x hx => by
        rw [cut, if_pos hx, ← hwy, low_coe]
      by_cases hwi : w ∈ ball ((i : JJ P Q) : ℂ) (ε (i : JJ P Q))
      · -- the branch through `y`
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((w - ((i : JJ P Q) : ℂ)) / (ε (i : JJ P Q))) hi.hN
        have hε0 : ((ε (i : JJ P Q) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi.hε.ne'
        have h3 : ((i : JJ P Q) : ℂ) + (ε (i : JJ P Q) : ℝ) * s ^ N (i : JJ P Q) = w := by rw [hs]; field_simp; ring
        have hs1 : s ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          refine lt_of_pow_lt_pow_left₀ (N (i : JJ P Q)) zero_le_one ?_
          rw [one_pow, ← norm_pow, hs, norm_div, norm_real, Real.norm_of_nonneg hi.hε.le, div_lt_one hi.hε]
          exact mem_ball_iff_norm.1 hwi
        obtain ⟨G', B', hG'⟩ := hi.ex k s hs1 y (by rw [← hwy, h3])
        have hx : (ratMap P Q)^[k] (G' 0 : Sph) = ((i : JJ P Q) : ℂ) := by rw [B'.e 0 h0, zero_pow hi.hN.ne', mul_zero, add_zero]
        have h4 : G i (G' 0) '' ball 0 1 = G' '' ball 0 1 := (hGb i _ hx).image_eq DR hi.hε hi.hN B' ⟨G' 0, ⟨0, h0, hG0 i _ hx⟩, ⟨0, h0, rfl⟩⟩
        have hy4 : y ∈ G i (G' 0) '' ball 0 1 := h4 ▸ ⟨s, hs1, hG'⟩
        rw [Finset.sum_eq_single_of_mem (G' 0) ((hmem i _).2 hx) fun x' hx' hne => ?_]
        · exact hval _ hy4
        · refine if_neg fun h5 => ?_
          have hx'' := (hmem i x').1 hx'
          exact Set.disjoint_left.1 ((hGb i x' hx'').disj (hGb i _ hx) DR hi.hε hi.hN (by rw [hG0 i _ hx'', hG0 i _ hx]; exact hne)) h5 hy4
      · have h3 : χ i w = 0 := image_eq_zero_of_notMem_tsupport fun h => hwi (hχs i h)
        rw [h3, ofReal_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        by_cases h4 : y ∈ G i x '' ball 0 1
        · rw [hval x h4, h3, ofReal_zero]
        · exact if_neg h4
    simp only [h2]
    rw [← ofReal_sum]
    have h3 := χ.sum_eq_one (interior_subset hwK)
    rw [finsum_eq_sum_of_fintype] at h3
    rw [h3, ofReal_one]
  · rw [Finset.sum_sigma]
    calc _ ≤ ∑ _i : t, δ / (t.card + 1) := Finset.sum_le_sum fun i _ => hk i (fib i) (G i) fun x hx => ⟨hGb i x ((hmem i x).1 hx), hG0 i x ((hmem i x).1 hx)⟩
      _ ≤ δ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

end level

end Gasket
