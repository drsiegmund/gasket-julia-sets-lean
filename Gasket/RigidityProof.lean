import Gasket.Removal
import Gasket.Conformal
import Gasket.SchoenfliesProof

/-!
# Proposition 7.5(b) without assuming Thurston's theorem

The conjugacy `Ψ` of `rigidity_a_conformal` is conformal on the Fatou set. By `entire` it is an entire function, and as it is asymptotic to the identity
at `∞`, it is affine.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {lam mu : ℂ} {n m : ℕ}

/-- an entire function of linear growth is affine -/
theorem affine_of_growth {F : ℂ → ℂ} (hF : Differentiable ℂ F) {C ρ : ℝ} (h : ∀ z, ρ ≤ ‖z‖ → ‖F z‖ ≤ C * ‖z‖) : ∃ a b : ℂ, ∀ z, F z = a * z + b := by
  have hd : Differentiable ℂ (dslope F 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
    exact hF.differentiableOn
  have hb : Bornology.IsBounded (range (dslope F 0)) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (max ρ 1)).exists_bound_of_continuousOn hd.continuous.continuousOn
    refine isBounded_iff_forall_norm_le.2 ⟨max M (|C| + ‖F 0‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ max ρ 1
    · exact (hM z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    · rw [not_le, max_lt_iff] at hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      refine le_trans ?_ (le_max_right _ _)
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, norm_div, div_le_iff₀ (by linarith)]
      have h1 := h z hz.1.le
      have h2 := norm_sub_le (F z) (F 0)
      nlinarith [le_abs_self C, norm_nonneg (F 0), norm_nonneg z, mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg z),
        le_mul_of_one_le_right (norm_nonneg (F 0)) hz.2.le]
  refine ⟨dslope F 0 0, F 0, fun z => ?_⟩
  have h1 := hd.apply_eq_apply_of_bounded hb z 0
  by_cases hz : z = 0
  · rw [hz]; simp
  · rw [← h1, dslope_of_ne _ hz, slope_def_field, sub_zero]; field_simp; ring

/-- MS maps are maps to which `Removal` applies -/
theorem pcf_ms (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) : Pcf (X ^ (n + m) + C lam) (X ^ m) n := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hmon, hdeg⟩ := poly_facts (lam := lam) hn1 m
  have hrat := ratMap_eq (lam := lam) hlam hn1 hm
  have hcs := critSet_sub (lam := lam) hn1 hm
  refine ⟨⟨hn, hmon, monic_X_pow m, coprime_PQ hlam, hdeg⟩, fun c hc => ?_, fun z _ c hc hrec => ?_⟩
  · rw [hrat]
    rcases hcs c hc with rfl | ⟨a, rfl, ha | ha⟩
    · refine (finite_singleton (∞ : Sph)).subset ?_
      rintro _ ⟨k, rfl⟩; exact Rhat_iter_infty k
    · refine (toFinite {((0 : ℂ) : Sph), ∞}).subset ?_
      rintro _ ⟨k, rfl⟩
      rw [ha]
      cases k with
      | zero => exact Or.inl rfl
      | succ k => right; change (Rhat lam n m)^[k + 1] _ = _; rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty]
    · exact h.fin a ha
  · rw [hrat] at hrec ⊢
    rcases hcs c hc with rfl | ⟨a, rfl, ha⟩
    · intro h1
      obtain ⟨k, hk⟩ := (mapClusterPt_iff_frequently.1 h1 _ (isOpen_compl_singleton.mem_nhds (coe_ne_infty z))).exists
      exact hk (Rhat_iter_infty k)
    · exact absurd hrec (not_recurrent hlam hn hm (fun c hc => frontier_Bas_subset hlam hn hm (h.crit c hc)) h.fin ha)

/-- **MS maps with a common critical angle are conjugate by an affine map.** -/
theorem rigid_affine (hS : Schoenflies) (hM : Mane) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m)
    {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {θ : UnitAddCircle} (hc : gam Φ θ ∈ Crit lam n m) (hc' : gam Φ' θ ∈ Crit mu n m) :
    ∃ Ψ : Sph ≃ₜ Sph, (∀ x, Ψ (Rhat lam n m x) = Rhat mu n m (Ψ x)) ∧ ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, Ψ (z : Sph) = ((a * z + b : ℂ) : Sph) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨Ψ, h1, h2, h3, h4, h5, h6, h7⟩ := rigidity_a_conformal hS hM noIndifferent hlam hmu hn hm h h' D D' hc hc'
  refine ⟨Ψ, h1, ?_⟩
  have E := pcf_ms hlam hn hm h
  have E' := pcf_ms hmu hn hm h'
  have hrat := ratMap_eq (lam := lam) hlam hn1 hm
  have hrat' := ratMap_eq (lam := mu) hmu hn1 hm
  have hbas : ratBasin (X ^ (n + m) + C lam) (X ^ m) = basin lam n m := by unfold ratBasin; rw [hrat]; rfl
  have hbas' : ratBasin (X ^ (n + m) + C mu) (X ^ m) = basin mu n m := by unfold ratBasin; rw [hrat']; rfl
  set F : ℂ → ℂ := fun z => low (Ψ z) with hF
  have hcF : ∀ z, ((F z : ℂ) : Sph) = Ψ z := fun z => coe_low (h5 z)
  have hFc : Continuous F := by
    rw [isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (Ψ.continuous.comp continuous_coe).congr fun z => (hcF z).symm
  have hit : ∀ (k : ℕ) (x : Sph), Ψ ((Rhat lam n m)^[k] x) = (Rhat mu n m)^[k] (Ψ x) := fun k x => (Semiconj.iterate_right h1 k) x
  have hbasin : Ψ ⁻¹' basin mu n m = basin lam n m := by
    ext x
    change Tendsto (fun k => (Rhat mu n m)^[k] (Ψ x)) atTop (𝓝 ∞) ↔ Tendsto (fun k => (Rhat lam n m)^[k] x) atTop (𝓝 ∞)
    simp only [← hit]
    constructor
    · intro h
      have := (Ψ.symm.continuous.tendsto ∞).comp h
      rw [show Ψ.symm ∞ = ∞ by rw [← h4, Ψ.symm_apply_apply, h4]] at this
      exact this.congr fun k => Ψ.symm_apply_apply _
    · intro h
      have := (Ψ.continuous.tendsto ∞).comp h
      rwa [h4] at this
  have hfr : ∀ x, Ψ x ∈ Julia mu n m ↔ x ∈ Julia lam n m := by
    intro x
    have := Ψ.preimage_frontier (basin mu n m)
    rw [hbasin] at this
    exact Set.ext_iff.1 this x
  have hent : Differentiable ℂ F := by
    refine entire E E' (fun x => by rw [hrat, hbas]; exact R_mem_Julia hlam hn hm x) hFc (fun z w k hk => ?_) (fun z w hzw => ?_) (fun z hz => ?_) fun z hz => ?_
    · rw [hrat] at hk
      rw [hrat', hcF, hcF, ← hit, hk]
    · have h8 : Ψ (z : Sph) = Ψ (w : Sph) := by rw [← hcF, ← hcF, hzw]
      exact coe_injective (Ψ.injective h8)
    · change (F z : Sph) ∈ frontier _
      change (z : Sph) ∈ frontier _ at hz
      rw [hbas] at hz
      rw [hbas', hcF]
      exact (hfr _).2 hz
    · refine h6 z ?_
      rw [h3]
      change (z : Sph) ∉ frontier _ at hz
      rw [hbas] at hz
      exact hz
  -- the growth
  set q : ℂ → ℂ := fun z => low (rcp (Ψ (rcp z))) with hq
  have hq0 : q 0 = 0 := by change low (rcp (Ψ (rcp ((0 : ℂ) : Sph)))) = 0; rw [rcp_zero, h4, rcp_infty, low_coe]
  obtain ⟨p1, p2, p3⟩ := D.deriv_zero
  obtain ⟨p1', p2', p3'⟩ := D'.deriv_zero
  have hqd : deriv q 0 = 1 := by
    have e1 : (fun z => low (rcp (Φ' z))) =ᶠ[𝓝 0] q ∘ fun z => low (rcp (Φ z)) := by
      have e2 : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
      filter_upwards [e2] with u hu
      change low (rcp (Φ' u)) = low (rcp (Ψ (rcp ((low (rcp (Φ u)) : ℂ) : Sph))))
      have e3 : rcp (Φ u) ≠ ∞ := by
        intro e4
        have e5 : Φ u = ((0 : ℂ) : Sph) := rcp.injective (e4.trans rcp_zero.symm)
        by_cases hu0 : u = 0
        · rw [hu0, D.zero] at e5; exact infty_ne_coe _ e5
        · have hun : u ^ n ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hu) (by omega)
          have e6 : Φ (u ^ n) = ∞ := by rw [← D.conj u (ball_subset_closedBall hu), e5, Rhat_zero]
          exact hu0 (pow_eq_zero_iff (by omega) |>.1 (D.inj hun (mem_ball_self one_pos) (e6.trans D.zero.symm)))
      rw [coe_low e3, rcp_rcp, h2 u (ball_subset_closedBall hu)]
    have e2 : HasDerivAt (q ∘ fun z => low (rcp (Φ z))) (deriv q 0 * 1) 0 := by
      refine HasDerivAt.comp (h₂ := q) (h := fun z => low (rcp (Φ z))) (0 : ℂ) ?_ (p3 ▸ p1.differentiableAt.hasDerivAt)
      beta_reduce; rw [p2]; exact h7.differentiableAt.hasDerivAt
    have e3 := (e2.congr_of_eventuallyEq e1).deriv
    rw [p3', mul_one] at e3
    exact e3.symm
  have hgrow : ∃ ρ : ℝ, ∀ z, ρ ≤ ‖z‖ → ‖F z‖ ≤ 2 * ‖z‖ := by
    have e1 : HasDerivAt q 1 0 := hqd ▸ h7.differentiableAt.hasDerivAt
    have e2 : ∀ᶠ w in 𝓝 (0 : ℂ), 1 / 2 * ‖w‖ ≤ ‖q w‖ := by
      have := (hasDerivAt_iff_isLittleO.1 e1).def (show (0 : ℝ) < 1 / 2 by norm_num)
      filter_upwards [this] with w hw
      rw [hq0, sub_zero, sub_zero, smul_eq_mul, mul_one] at hw
      have e3 := norm_sub_norm_le w (w - q w)
      rw [sub_sub_cancel, norm_sub_rev w] at e3
      linarith
    obtain ⟨r, hr, e3⟩ := Metric.eventually_nhds_iff_ball.1 e2
    refine ⟨2 / r, fun z hz => ?_⟩
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
    have hz1 : z ≠ 0 := norm_pos_iff.1 hz0
    have e4 := e3 z⁻¹ (by
      rw [mem_ball_zero_iff, norm_inv]
      rw [div_le_iff₀ hr] at hz
      rw [inv_lt_comm₀ hz0 hr, inv_eq_one_div, div_lt_iff₀ hr]; linarith)
    have e5 : q z⁻¹ = low (rcp ((F z : ℂ) : Sph)) := by
      change low (rcp (Ψ (rcp ((z⁻¹ : ℂ) : Sph)))) = _
      rw [rcp_coe (inv_ne_zero hz1), inv_inv, hcF]
    by_cases hFz : F z = 0
    · rw [hFz, norm_zero]; positivity
    rw [e5, rcp_coe hFz, low_coe, norm_inv, norm_inv] at e4
    have e6 : 0 < ‖F z‖ := norm_pos_iff.2 hFz
    have e7 : ‖z‖⁻¹ ≤ 2 * ‖F z‖⁻¹ := by linarith
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hz0 e6] at e7
    linarith
  obtain ⟨ρ, hρ⟩ := hgrow
  obtain ⟨a, b, hab⟩ := affine_of_growth hent hρ
  refine ⟨a, b, fun ha => ?_, fun z => by rw [← hcF, hab]⟩
  have e1 : Ψ ((0 : ℂ) : Sph) = Ψ ((1 : ℂ) : Sph) := by rw [← hcF, ← hcF, hab, hab, ha]; simp
  exact zero_ne_one (coe_injective (Ψ.injective e1))

/-- the conclusion which Section 7 draws from Thurston's theorem, for MS maps -/
theorem rigid_ms (hS : Schoenflies) (hM : Mane) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m)
    {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {θ : UnitAddCircle} (hc : gam Φ θ ∈ Crit lam n m) (hc' : gam Φ' θ ∈ Crit mu n m) :
    ∃ ζ : ℂ, ζ ^ (n - 1) = 1 ∧ mu = lam * ζ ^ (m + 1) := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨Ψ, h1, a, b, ha, hab⟩ := rigid_affine hS hM hlam hmu hn hm h h' D D' hc hc'
  obtain ⟨b', θ₀, T⟩ := D'.toDiscCoord.exists_sectors hmu hn hm hS h'.crit
  exact moebius_step hlam hn hm (T.basin_compl D'.toDiscCoord hmu hn hm hS h'.crit hM noIndifferent h'.fin) Ψ h1
    ⟨a, b, 0, 1, by simpa using ha, fun z _ => by rw [hab]; simp⟩

/-- `ThurstonMS` holds -/
theorem thurstonMS : ThurstonMS := fun hlam hmu hn hm h h' _ _ D D' _ hc hc' => rigid_ms schoenflies mane hlam hmu hn hm h h' D D' hc hc'

end Gasket
