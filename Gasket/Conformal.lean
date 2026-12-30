import Gasket.Rigidity
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Proposition 7.5(a): the conjugacy `Ψ` is conformal on the Fatou set
-/

open Function Set Topology Complex OnePoint Filter
open scoped ComplexConjugate

namespace Gasket

variable {lam mu : ℂ} {n m : ℕ}

theorem analytic_R {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (R lam n m) z :=
  DifferentiableOn.analyticAt (s := {z | z ≠ 0}) (fun _ hw => (hasDerivAt_R hw).differentiableAt.differentiableWithinAt) (isOpen_ne.mem_nhds hz)

section
variable (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ')
  (hG' : ∀ c ∈ Crit mu n m, (c : Sph) ∈ frontier (Bas mu n m)) (Ψ : Sph ≃ₜ Sph) (hΨ : ∀ x, Ψ (Rhat lam n m x) = Rhat mu n m (Ψ x))
  (hB : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u)

include D D' hB in
theorem conj_infty : Ψ ∞ = ∞ := by
  have h := hB 0 (Metric.mem_closedBall_self zero_le_one)
  rwa [D.zero, D'.zero] at h

/-- `Ψ` is continuous in the coordinate of the plane -/
theorem cont_low (h0 : Ψ ∞ = ∞) : Continuous fun z : ℂ => low (Ψ z) := by
  rw [← continuousOn_univ]
  exact low_continuousOn (Ψ.continuous.comp continuous_coe).continuousOn fun z _ h => coe_ne_infty z (Ψ.injective (h.trans h0.symm))

include hn D D' hB in
/-- near `∞` -/
theorem analytic_large : ∃ ρ : ℝ, ∀ z : ℂ, ρ < ‖z‖ → AnalyticAt ℂ (fun z : ℂ => low (Ψ z)) z := by
  obtain ⟨h1, h2, h3⟩ := D.deriv_zero
  set f : ℂ → ℂ := fun z => low (rcp (Φ z)) with hf
  have hd : deriv f 0 ≠ 0 := by rw [h3]; exact one_ne_zero
  have hdc : ∀ᶠ z in 𝓝 (0 : ℂ), deriv f z ≠ 0 := h1.deriv.continuousAt.eventually_ne hd
  have hnear : ∀ᶠ u in 𝓝 (0 : ℂ), deriv f u ≠ 0 ∧ u ∈ Metric.ball (0 : ℂ) 1 := hdc.and (Metric.ball_mem_nhds _ one_pos)
  have hmap : map f (𝓝 0) = 𝓝 (f 0) := (h1.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).map_nhds_eq_of_equiv
  have h4 : f '' {u | deriv f u ≠ 0 ∧ u ∈ Metric.ball (0 : ℂ) 1} ∈ 𝓝 (0 : ℂ) := by
    have : f 0 = 0 := h2
    have h6 := image_mem_map (m := f) hnear
    rw [hmap, this] at h6; exact h6
  obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 h4
  refine ⟨ε⁻¹, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hε).trans hz)
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := h5 (show z⁻¹ ∈ Metric.ball (0 : ℂ) ε by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hε hz)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hz0 (hu.symm.trans h2)
  obtain ⟨z₀, q, h6, h7, h8⟩ := D.holo_at hn D' (Ψ := Ψ) hB hu2 hu0 hu1
  have h9 : z₀ = z := by
    have : low (rcp (z₀ : Sph)) = z⁻¹ := by rw [← h6]; exact hu
    rwa [low_rcp, inv_inj] at this
  subst h9
  exact h7.congr (h8.mono fun w hw => by change q w = low (Ψ w); rw [hw, low_coe])

include hmu hn hm hG' hΨ in
/-- pulling back by `R` at a point of the basin different from `0` -/
theorem analytic_pull (h0 : Ψ ∞ = ∞) {x : ℂ} (hx0 : x ≠ 0) (hx : (x : Sph) ∈ basin lam n m) (h : AnalyticAt ℂ (fun z : ℂ => low (Ψ z)) (R lam n m x)) :
    AnalyticAt ℂ (fun z : ℂ => low (Ψ z)) x := by
  set F : ℂ → ℂ := fun z => low (Ψ z) with hF
  have hcoe : ∀ z : ℂ, ((F z : ℂ) : Sph) = Ψ z := fun z => coe_low fun h => coe_ne_infty z (Ψ.injective (h.trans h0.symm))
  have hFc : Continuous F := cont_low Ψ h0
  have hne : ∀ z : ℂ, z ≠ 0 → F z ≠ 0 := by
    intro z hz h1
    have h2 := hΨ z
    rw [← hcoe, h1, Rhat_zero, Rhat_coe hz] at h2
    exact coe_ne_infty _ (Ψ.injective (h2.trans h0.symm))
  have hconj : ∀ z : ℂ, z ≠ 0 → R mu n m (F z) = F (R lam n m z) := by
    intro z hz
    have h2 := hΨ z
    rw [← hcoe z, Rhat_coe hz, Rhat_coe (hne z hz), ← hcoe] at h2
    exact (coe_injective h2).symm
  have hit : ∀ k y, Ψ ((Rhat lam n m)^[k] y) = (Rhat mu n m)^[k] (Ψ y) := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hΨ, ih, ← iterate_succ_apply' (Rhat mu n m)]
  have hwb : ((F x : ℂ) : Sph) ∈ basin mu n m := by
    rw [hcoe]
    have h1 : Tendsto (fun k => (Rhat lam n m)^[k] (x : Sph)) atTop (𝓝 ∞) := hx
    have h2 := (Ψ.continuous.tendsto ∞).comp h1
    rw [h0] at h2
    exact h2.congr fun k => hit k x
  have hnc : F x ∉ Crit mu n m := by
    intro hc
    have h1 : ((F x : ℂ) : Sph) ∈ frontier (basin mu n m) := frontier_Bas_subset hmu hn hm (hG' _ hc)
    rw [(isOpen_basin hmu hn hm).frontier_eq] at h1; exact h1.2 hwb
  have hd : deriv (R mu n m) (F x) ≠ 0 := fun h => hnc ((deriv_eq_zero_iff (by omega) (hne x hx0)).1 h)
  have hRa : AnalyticAt ℂ (R mu n m) (F x) := analytic_R (hne x hx0)
  let r : ℂ → ℂ := hRa.hasStrictDerivAt.localInverse _ _ _ hd
  have hra : AnalyticAt ℂ r (R mu n m (F x)) := hRa.analyticAt_localInverse hd
  have hrr : ∀ᶠ w in 𝓝 (F x), r (R mu n m w) = w := (hRa.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).eventually_left_inverse
  have h3 : AnalyticAt ℂ (fun z => r (F (R lam n m z))) x := by
    refine AnalyticAt.comp (g := r) (f := fun z => F (R lam n m z)) ?_ (AnalyticAt.comp (g := F) (f := R lam n m) h (analytic_R hx0))
    rw [← hconj x hx0]; exact hra
  refine h3.congr ?_
  filter_upwards [hFc.continuousAt.eventually hrr, isOpen_ne.mem_nhds hx0] with z hz1 hz2
  rw [← hconj z hz2, hz1]

include hlam hmu hn hm D D' hG' hΨ hB in
/-- **`Ψ` is holomorphic on the basin of `∞`**, which is the Fatou set of an MS map: near every point `≠ ∞` in the coordinate `z`, and near `∞` in the coordinate `1/z`. -/
theorem conj_holo : Ψ ∞ = ∞ ∧ (∀ x : ℂ, Ψ x ≠ ∞) ∧ (∀ x : ℂ, (x : Sph) ∈ basin lam n m → AnalyticAt ℂ (fun z : ℂ => low (Ψ z)) x) ∧
    AnalyticAt ℂ (fun z : ℂ => low (rcp (Ψ (rcp z)))) 0 := by
  have h0 := conj_infty D D' Ψ hB
  have hinf : ∀ x : ℂ, Ψ x ≠ ∞ := fun x h => coe_ne_infty x (Ψ.injective (h.trans h0.symm))
  obtain ⟨ρ, hρ⟩ := analytic_large hn D D' Ψ hB
  have pull := fun {x : ℂ} => analytic_pull hmu hn hm hG' Ψ hΨ h0 (x := x)
  -- near `0`
  have hRinf : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), Rhat lam n m z ∈ nbInf ρ := by
    refine ((Rhat_continuous (n := n) (m := m) hlam (by omega) hm).comp continuous_coe).continuousAt.eventually ?_
    change ∀ᶠ y in 𝓝 (Rhat lam n m ((0 : ℂ) : Sph)), y ∈ nbInf ρ
    rw [Rhat_zero]; exact (isOpen_nbInf ρ).mem_nhds (infty_mem_nbInf ρ)
  have hbas : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), (z : Sph) ∈ basin lam n m := by
    refine continuous_coe.continuousAt.eventually ((isOpen_basin hlam hn hm).mem_nhds ?_)
    rw [← R_mem_basin, Rhat_zero]; exact infty_mem_basin
  have hzero : AnalyticAt ℂ (fun z : ℂ => low (Ψ z)) 0 := by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ (cont_low Ψ h0).continuousAt
    filter_upwards [hRinf.filter_mono nhdsWithin_le_nhds, hbas.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h1 h2 h3
    have h3 : z ≠ 0 := h3
    rw [Rhat_coe h3, coe_mem_nbInf] at h1
    exact (pull h3 h2 (hρ _ h1)).differentiableAt
  have key : ∀ (k : ℕ) (x : ℂ), (x : Sph) ∈ basin lam n m → (Rhat lam n m)^[k] (x : Sph) ∈ nbInf ρ → AnalyticAt ℂ (fun z : ℂ => low (Ψ z)) x := by
    intro k
    induction k with
    | zero => intro x _ h; exact hρ x (coe_mem_nbInf.1 h)
    | succ k ih =>
      intro x hx h
      by_cases hx0 : x = 0
      · subst hx0; exact hzero
      · rw [iterate_succ_apply, Rhat_coe hx0] at h
        exact pull hx0 hx (ih _ (by rw [← Rhat_coe hx0]; exact (R_mem_basin _).2 hx) h)
  refine ⟨h0, hinf, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := ((mem_basin_iff _).1 hx ρ).exists
    exact key k x hx hk
  · have hr : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), Ψ (rcp (z : Sph)) ∈ nbInf 0 ∧ rcp (z : Sph) ∈ nbInf ρ := by
      have hc : Continuous fun z : ℂ => rcp (z : Sph) := rcp.continuous.comp continuous_coe
      have e0 : rcp ((0 : ℂ) : Sph) = ∞ := rcp_zero
      refine Eventually.and ((Ψ.continuous.comp hc).continuousAt.eventually ?_) (hc.continuousAt.eventually ?_)
      · change ∀ᶠ y in 𝓝 (Ψ (rcp ((0 : ℂ) : Sph))), y ∈ nbInf 0
        rw [e0, h0]; exact (isOpen_nbInf 0).mem_nhds (infty_mem_nbInf 0)
      · change ∀ᶠ y in 𝓝 (rcp ((0 : ℂ) : Sph)), y ∈ nbInf ρ
        rw [e0]; exact (isOpen_nbInf ρ).mem_nhds (infty_mem_nbInf ρ)
    have hrz : ∀ y ∈ nbInf 0, rcp y ≠ ∞ := by
      intro y hy h
      have : y = ((0 : ℂ) : Sph) := rcp.injective (h.trans rcp_zero.symm)
      rw [this, coe_mem_nbInf, norm_zero] at hy; exact lt_irrefl _ hy
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [hr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ⟨h1, h2⟩ h3
      have h3 : z ≠ 0 := h3
      rw [rcp_coe h3] at h1 h2
      have h4 : AnalyticAt ℂ (fun z : ℂ => low (Ψ (z : Sph))) z⁻¹ := hρ _ (coe_mem_nbInf.1 h2)
      have h5 : low (Ψ ((z⁻¹ : ℂ) : Sph)) ≠ 0 := by
        rw [← coe_low (hinf z⁻¹), coe_mem_nbInf] at h1; exact norm_pos_iff.1 h1
      have h6 : AnalyticAt ℂ (fun w : ℂ => (low (Ψ ((w⁻¹ : ℂ) : Sph)))⁻¹) z :=
        (AnalyticAt.comp (g := fun w : ℂ => low (Ψ (w : Sph))) (f := fun w => w⁻¹) h4 (analyticAt_id.inv h3)).inv h5
      refine (h6.congr ?_).differentiableAt
      filter_upwards [isOpen_ne.mem_nhds h3] with w hw
      rw [rcp_coe hw, ← low_rcp, coe_low (hinf _)]
    · obtain ⟨U, hU, hU', hU0⟩ := mem_nhds_iff.1 (hr.mono fun _ h => h.1)
      refine ContinuousOn.continuousAt (s := U) (low_continuousOn ?_ fun z hz => hrz _ (hU hz)) (hU'.mem_nhds hU0)
      exact (rcp.continuous.comp (Ψ.continuous.comp (rcp.continuous.comp continuous_coe))).continuousOn

end

/-- **Proposition 7.5(a)**, complete: MS maps with the same exponents and a common critical angle are conjugate by a homeomorphism `Ψ` of the sphere which is conformal on
the Fatou set (the basin of `∞`, `basin_compl`), hence preserves the orientation. -/
theorem rigidity_a_conformal (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m)
    {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {θ : UnitAddCircle} (hc : gam Φ θ ∈ Crit lam n m) (hc' : gam Φ' θ ∈ Crit mu n m) :
    ∃ Ψ : Sph ≃ₜ Sph, (∀ x, Ψ (Rhat lam n m x) = Rhat mu n m (Ψ x)) ∧ (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u) ∧
      basin lam n m = (Julia lam n m)ᶜ ∧ Ψ ∞ = ∞ ∧ (∀ x : ℂ, Ψ x ≠ ∞) ∧ (∀ x : ℂ, (x : Sph) ∈ basin lam n m → AnalyticAt ℂ (fun z : ℂ => low (Ψ z)) x) ∧
      AnalyticAt ℂ (fun z : ℂ => low (rcp (Ψ (rcp z)))) 0 := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨b, θ₀, T⟩ := D.toDiscCoord.exists_sectors hlam hn hm hS h.crit
  obtain ⟨Ψ, h1, h2⟩ := rigidity_a hS hM hNI hlam hmu hn hm h h' D D' hc hc'
  exact ⟨Ψ, h1, h2, T.basin_compl D.toDiscCoord hlam hn hm hS h.crit hM hNI h.fin, conj_holo hlam hmu hn hm D D' h'.crit Ψ h1 h2⟩

end Gasket
