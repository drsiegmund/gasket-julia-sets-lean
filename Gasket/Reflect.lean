import Gasket.Fatou
import Mathlib.Analysis.Complex.Basic

/-!
# Reflections of the sphere for real `λ`

`refl u` is `z ↦ u z̄`, for `|u| = 1`. For real `λ` and `u^N = 1` it satisfies `R ∘ refl u = refl (uⁿ) ∘ R`, so it preserves the basin of
`∞`, `B`, `T` and `J`. `inv a` is `z ↦ a / z̄`; for `n = m` even and `λ = -aⁿ` it satisfies `R ∘ inv a = refl (-1) ∘ R` and exchanges
`B` and `T`.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology OnePoint

variable {lam : ℂ} {n m : ℕ}

/-- `z ↦ u z̄` on `ℂ` -/
noncomputable def reflC (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph.trans (Homeomorph.mulLeft₀ u (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)))

/-- `z ↦ u z̄` on the sphere -/
noncomputable def refl (u : ℂ) (hu : ‖u‖ = 1) : Sph ≃ₜ Sph := (reflC u hu).onePointCongr

@[simp] theorem refl_coe (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) : refl u hu (z : Sph) = ((u * conj z : ℂ) : Sph) := rfl
@[simp] theorem refl_infty (u : ℂ) (hu : ‖u‖ = 1) : refl u hu ∞ = ∞ := rfl

theorem refl_zero (u : ℂ) (hu : ‖u‖ = 1) : refl u hu ((0 : ℂ) : Sph) = ((0 : ℂ) : Sph) := by
  rw [refl_coe, map_zero, mul_zero]

theorem norm_pow_one {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) : ‖u ^ k‖ = 1 := by rw [norm_pow, hu, one_pow]

theorem refl_refl (u : ℂ) (hu : ‖u‖ = 1) (x : Sph) : refl u hu (refl u hu x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [refl_coe, refl_coe]
    congr 1
    rw [map_mul, Complex.conj_conj, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp

theorem refl_mem_nbInf (u : ℂ) (hu : ‖u‖ = 1) (ρ : ℝ) (x : Sph) : refl u hu x ∈ nbInf ρ ↔ x ∈ nbInf ρ := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rw [refl_coe, coe_mem_nbInf, coe_mem_nbInf, norm_mul, hu, one_mul, Complex.norm_conj]

/-- `R(u z̄) = uⁿ conj(R(z))` for real `λ` and `u^N = 1` -/
theorem Rhat_refl (hl : conj lam = lam) {u : ℂ} (hu : ‖u‖ = 1) (huN : u ^ (n + m) = 1) (x : Sph) :
    Rhat lam n m (refl u hu x) = refl (u ^ n) (norm_pow_one hu n) (Rhat lam n m x) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    by_cases hz : z = 0
    · subst hz; rw [refl_zero, Rhat_zero, refl_infty]
    · have hz' : conj z ≠ 0 := by simpa using hz
      rw [refl_coe, Rhat_coe (mul_ne_zero hu0 hz'), Rhat_coe hz, refl_coe]
      congr 1
      rw [R, R, map_add, map_div₀, map_pow, map_pow, hl, mul_pow, mul_pow]
      have h1 := pow_ne_zero m hz'
      have h2 := pow_ne_zero m hu0
      rw [pow_add] at huN
      field_simp
      linear_combination (-lam) * huN

/-- the basin of `∞` in terms of the sets `{|z| > ρ} ∪ {∞}` -/
theorem mem_basin_iff (x : Sph) : x ∈ basin lam n m ↔ ∀ ρ : ℝ, ∀ᶠ k in atTop, (Rhat lam n m)^[k] x ∈ nbInf ρ := by
  constructor
  · intro h ρ
    exact (show Tendsto _ _ _ from h).eventually ((isOpen_nbInf ρ).mem_nhds (infty_mem_nbInf ρ))
  · intro h
    change Tendsto _ _ _
    intro U hU
    obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.1 hU
    obtain ⟨ρ, -, hρ⟩ := exists_nbInf_subset hV hx
    exact (h ρ).mono fun k hk => hVU (hρ hk)

theorem refl_mem_basin (hl : conj lam = lam) {u : ℂ} (hu : ‖u‖ = 1) (huN : u ^ (n + m) = 1) (x : Sph) :
    refl u hu x ∈ basin lam n m ↔ x ∈ basin lam n m := by
  have key : ∀ k : ℕ, ∃ (w : ℂ) (hw : ‖w‖ = 1), w ^ (n + m) = 1 ∧
      (Rhat lam n m)^[k] (refl u hu x) = refl w hw ((Rhat lam n m)^[k] x) := by
    intro k
    induction k with
    | zero => exact ⟨u, hu, huN, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw, hwN, h⟩ := ih
      refine ⟨w ^ n, norm_pow_one hw n, by rw [← pow_mul, mul_comm, pow_mul, hwN, one_pow], ?_⟩
      rw [iterate_succ_apply', h, Rhat_refl hl hw hwN, iterate_succ_apply']
  rw [mem_basin_iff, mem_basin_iff]
  refine forall_congr' fun ρ => eventually_congr (Eventually.of_forall fun k => ?_)
  obtain ⟨w, hw, -, h⟩ := key k
  rw [h, refl_mem_nbInf]

/-- a homeomorphism of the sphere which preserves the basin preserves `J` and maps components of the basin to such components -/
theorem homeo_Julia {F : Sph ≃ₜ Sph} (hF : ∀ x, F x ∈ basin lam n m ↔ x ∈ basin lam n m) (x : Sph) :
    F x ∈ Julia lam n m ↔ x ∈ Julia lam n m := by
  have h1 : F ⁻¹' basin lam n m = basin lam n m := Set.ext hF
  rw [Julia, ← mem_preimage, F.preimage_frontier, h1]

theorem homeo_component {F : Sph ≃ₜ Sph} (hF : ∀ x, F x ∈ basin lam n m ↔ x ∈ basin lam n m) {a : Sph}
    (ha : a ∈ basin lam n m) (x : Sph) :
    F x ∈ frontier (connectedComponentIn (basin lam n m) (F a)) ↔ x ∈ frontier (connectedComponentIn (basin lam n m) a) := by
  have h1 : F ⁻¹' basin lam n m = basin lam n m := Set.ext hF
  have h2 : F '' basin lam n m = basin lam n m := by
    conv_lhs => rw [← h1]
    exact F.image_preimage _
  have h3 := F.image_connectedComponentIn ha
  rw [h2] at h3
  rw [← h3, ← F.image_frontier, F.injective.mem_set_image]

/-! ### The inversion `z ↦ a / z̄` -/

open Classical in
/-- `z ↦ a / z̄` on the sphere, exchanging `0` and `∞` -/
noncomputable def invFun (a : ℂ) (x : Sph) : Sph :=
  x.elim ((0 : ℂ) : Sph) fun z => if z = 0 then ∞ else ((a / conj z : ℂ) : Sph)

theorem invFun_infty (a : ℂ) : invFun a ∞ = ((0 : ℂ) : Sph) := rfl
theorem invFun_zero (a : ℂ) : invFun a ((0 : ℂ) : Sph) = ∞ := if_pos rfl
theorem invFun_coe (a : ℂ) {z : ℂ} (hz : z ≠ 0) : invFun a (z : Sph) = ((a / conj z : ℂ) : Sph) := if_neg hz

theorem invFun_invFun {a : ℝ} (ha : 0 < a) (x : Sph) : invFun a (invFun a x) = x := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  induction x using OnePoint.rec with
  | infty => rw [invFun_infty, invFun_zero]
  | coe z =>
    by_cases hz : z = 0
    · subst hz; rw [invFun_zero, invFun_infty]
    · have hz' : conj z ≠ 0 := by simpa using hz
      rw [invFun_coe _ hz, invFun_coe _ (div_ne_zero ha' hz')]
      congr 1
      rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      field_simp

theorem invFun_continuous {a : ℝ} (ha : 0 < a) : Continuous (invFun a) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [continuousAt_infty', invFun_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => (a : ℂ) * conj (z⁻¹)) (Bornology.cobounded ℂ) (𝓝 0) := by
      have := ((Complex.continuous_conj.tendsto 0).comp (tendsto_inv₀_cobounded (α := ℂ))).const_mul (a : ℂ)
      simpa using this
    refine ((continuous_coe.tendsto _).comp h1).congr' ?_
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
    simp only [comp_apply]
    rw [invFun_coe _ (norm_pos_iff.1 hz), map_inv₀, div_eq_mul_inv]
  | coe z =>
    rw [continuousAt_coe]
    by_cases hz : z = 0
    · subst hz
      rw [continuousAt_iff_punctured_nhds]
      simp only [comp_apply, invFun_zero]
      have h1 : Tendsto (fun z : ℂ => (a : ℂ) * conj (z⁻¹)) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        simp only [norm_mul, Complex.norm_conj]
        exact ((tendsto_norm_atTop_iff_cobounded.2 tendsto_inv₀_nhdsNE_zero)).const_mul_atTop (norm_pos_iff.2 ha')
      refine (tendsto_coe_cobounded.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 0 := hw
      simp only [comp_apply]
      rw [invFun_coe _ hw', map_inv₀, div_eq_mul_inv]
    · have hz' : conj z ≠ 0 := by simpa using hz
      have h1 : ContinuousAt (fun w : ℂ => (((a : ℂ) / conj w : ℂ) : Sph)) z :=
        continuous_coe.continuousAt.comp (continuousAt_const.div Complex.continuous_conj.continuousAt hz')
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (invFun_coe _ hw).symm

/-- `z ↦ a / z̄` as a homeomorphism -/
noncomputable def inversion (a : ℝ) (ha : 0 < a) : Sph ≃ₜ Sph where
  toFun := invFun a
  invFun := invFun a
  left_inv := invFun_invFun ha
  right_inv := invFun_invFun ha
  continuous_toFun := invFun_continuous ha
  continuous_invFun := invFun_continuous ha

end Gasket
