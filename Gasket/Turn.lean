import Gasket.Classification
import Gasket.SphereConj
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Uniqueness of the Böttcher coordinate; the coordinates of `λ u^N` and of `λ̄` (Lemma 7.3)
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open OnePoint hiding some

variable {lam mu : ℂ} {n m : ℕ}

/-- **Uniqueness of the normalised coordinate** -/
theorem HolCoord.unique {Φ Φ' : ℂ → Sph} (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (D : HolCoord lam n m Φ) (D' : HolCoord lam n m Φ') : EqOn Φ Φ' (Metric.closedBall 0 1) := by
  let f : ℂ → ℂ := fun z => low (rcp (Φ z))
  let g : ℂ → ℂ := fun z => low (rcp (Φ' z))
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hpb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ k ≠ 0, z ^ k ∈ Metric.ball (0 : ℂ) 1 := fun z hz k hk => by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) hk
  have hsub := Metric.ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)
  -- the comparison map `U = Φ'⁻¹ ∘ Φ`
  have hU : ∀ z, ∃ u, z ∈ Metric.ball (0 : ℂ) 1 → u ∈ Metric.ball (0 : ℂ) 1 ∧ Φ' u = Φ z := fun z => by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · have h : Φ z ∈ Bas lam n m := D.img ▸ ⟨z, hz, rfl⟩
      rw [← D'.img] at h
      obtain ⟨u, hu, h⟩ := h; exact ⟨u, fun _ => ⟨hu, h⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose U hU using hU
  have hU00 : U 0 = 0 := D'.inj (hU 0 hb0).1 hb0 ((hU 0 hb0).2.trans (D.zero.trans D'.zero.symm))
  have hU0' : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → U z ≠ 0 := fun z hz h0 h => by
    have h1 := (hU z hz).2
    rw [h, D'.zero, ← D.zero] at h1; exact h0 (D.inj hb0 hz h1).symm
  have hUp : ∀ z ∈ Metric.ball (0 : ℂ) 1, U z ^ n = U (z ^ n) := fun z hz => by
    have hz' := hpb z hz n (by omega)
    refine D'.inj (hpb _ (hU z hz).1 n (by omega)) (hU _ hz').1 ?_
    rw [← D'.conj _ (hsub (hU z hz).1), (hU z hz).2, (hU _ hz').2, D.conj _ (hsub hz)]
  have hUp' : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, U z ^ n ^ k = U (z ^ n ^ k) := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      rw [pow_succ n, pow_mul, ih z hz, hUp _ (hpb z hz _ (pow_ne_zero _ (by omega))), ← pow_mul]
  -- `U` is continuous at `0`
  have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 := nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  have hUt : Tendsto U (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hball, self_mem_nhdsWithin] with z hz h0 using hU0' z hz h0⟩
    -- the complement of the image of `ε ≤ |u| ≤ 1` is a neighbourhood of `∞`
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K : Set ℂ := Metric.closedBall 0 1 \ Metric.ball 0 ε
    have hK : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
    have h1 : IsClosed (Φ' '' K) := (hK.image_of_continuousOn (D'.cont.mono sdiff_subset)).isClosed
    have hBo : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, Φ' u = ∞ → u = 0 := fun u hu h => by
      rcases (mem_cb.1 hu).lt_or_eq with h2 | h2
      · exact D'.inj (mem_b.2 h2) hb0 (h.trans D'.zero.symm)
      · have h3 : Φ' u ∈ frontier (Bas lam n m) := D'.mem_fr h2
        have h4 : (∞ : Sph) ∈ frontier (Bas lam n m) := h ▸ h3
        have h5 : IsOpen (Bas lam n m) := isOpen_Bas hlam hn hm
        rw [h5.frontier_eq] at h4
        exact absurd (mem_connectedComponentIn infty_mem_basin) h4.2
    have h2 : (∞ : Sph) ∉ Φ' '' K := by
      rintro ⟨u, hu, h⟩
      have := hBo u hu.1 h
      exact hu.2 (this ▸ Metric.mem_ball_self hε)
    have h3 : Tendsto Φ (𝓝[≠] 0) (𝓝 ∞) := by
      have := (D.cont.continuousAt (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)).tendsto
      rw [D.zero] at this; exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h3 (h1.isOpen_compl.mem_nhds h2), hball] with z hz hzb
    by_contra h4
    exact hz ⟨U z, ⟨hsub (hU z hzb).1, h4⟩, (hU z hzb).2⟩
  have hUlim : Tendsto (fun z => U z / z) (𝓝[≠] 0) (𝓝 1) := by
    have h3 := ((D'.norm.comp hUt).inv₀ one_ne_zero).mul D.norm
    rw [inv_one, mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [hball, self_mem_nhdsWithin] with z hz hz0
    have hz0 : z ≠ 0 := hz0
    have hUz := hU0' z hz hz0
    have hq : low (rcp (Φ z)) ≠ 0 := fun h => by
      have h5 : Φ z ≠ ∞ := fun h' => hz0 (D.inj hz hb0 (h'.trans D.zero.symm))
      have h6 : low (Φ z) ≠ 0 := fun h' => by
        have : Rhat lam n m (Φ z) = ∞ := by rw [← coe_low h5, h', Rhat_zero]
        rw [D.conj z (hsub hz)] at this
        have h7 := D.inj (hpb z hz n (by omega)) hb0 (this.trans D.zero.symm)
        exact hz0 (pow_eq_zero_iff (by omega) |>.1 h7)
      rw [← coe_low h5, low_rcp] at h; exact inv_ne_zero h6 h
    simp only [comp_apply]
    rw [(hU z hz).2]; generalize low (rcp (Φ z)) = q at hq
    field_simp
  obtain ⟨δ, hδ, hδ1⟩ := eq_one_of_powers hn
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖U z / z - 1‖ < δ := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.1 hUlim) δ hδ
  obtain ⟨r, hr, hr1⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hkey : ∀ z ∈ Metric.ball (0 : ℂ) (min r 1), Φ z = Φ' z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, D.zero, D'.zero]
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (min_le_right _ _) hz
    have h3 : U z / z = 1 := by
      refine hδ1 _ fun k => ?_
      rw [div_pow, hUp' k z hz1]
      refine hr1 ⟨?_, pow_ne_zero _ hz0⟩
      rw [mem_ball_zero_iff, norm_pow]
      have h4 := mem_ball_zero_iff.1 hz
      exact (pow_le_of_le_one (norm_nonneg _) (h4.le.trans (min_le_right _ _)) (pow_ne_zero _ (by omega))).trans_lt (h4.trans_le (min_le_left _ _))
    have h5 : U z = z := by rwa [div_eq_one_iff_eq hz0] at h3
    rw [← (hU z hz1).2, h5]
  have h3 : EqOn f g (Metric.ball 0 1) := by
    refine (D.hol.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (D'.hol.analyticOnNhd Metric.isOpen_ball)
      (convex_ball _ _).isPreconnected hb0 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr one_pos)] with z hz
    change low _ = low _; rw [hkey z hz]
  have hne : ∀ {Ψ : ℂ → Sph}, HolCoord lam n m Ψ → ∀ z ∈ Metric.ball (0 : ℂ) 1, rcp (Ψ z) ≠ ∞ := fun {Ψ} E z hz h => by
    have h1 : Ψ z = ((0 : ℂ) : Sph) := by rw [← rcp_rcp (Ψ z), h, rcp_infty]
    have h2 := E.conj z (hsub hz)
    rw [h1, Rhat_zero] at h2
    have h3 := E.inj hb0 (hpb z hz n (by omega)) (E.zero.trans h2)
    rw [(pow_eq_zero_iff (by omega)).1 h3.symm, E.zero] at h1; exact infty_ne_coe _ h1
  have h4 : EqOn Φ Φ' (Metric.ball 0 1) := fun z hz => by
    have h5 := congrArg ((↑) : ℂ → Sph) (h3 hz)
    simp only [f, g] at h5
    rw [coe_low (hne D z hz), coe_low (hne D' z hz)] at h5
    exact rcp.injective h5
  exact h4.of_subset_closure D.cont D'.cont hsub (by rw [closure_ball _ one_ne_zero])

/-! ### Homeomorphisms of the sphere which carry one basin to the other -/

theorem image_Bas (F : Sph ≃ₜ Sph) (h0 : F ∞ = ∞) (h : ∀ x, F x ∈ basin mu n m ↔ x ∈ basin lam n m) : F '' Bas lam n m = Bas mu n m := by
  rw [Bas, F.image_connectedComponentIn infty_mem_basin, h0]
  congr 1
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (h x).2 hx
  · intro hy; exact ⟨F.symm y, (h _).1 (by rwa [F.apply_symm_apply]), F.apply_symm_apply y⟩

theorem image_fr (F : Sph ≃ₜ Sph) (h0 : F ∞ = ∞) (h : ∀ x, F x ∈ basin mu n m ↔ x ∈ basin lam n m) : F '' frontier (Bas lam n m) = frontier (Bas mu n m) := by
  rw [F.image_frontier, image_Bas F h0 h]

/-- `z ↦ u z` as a homeomorphism -/
noncomputable def rotH (u : ℂ) (hu : u ≠ 0) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ u hu).onePointCongr

theorem rotH_apply (u : ℂ) (hu : u ≠ 0) (x : Sph) : rotH u hu x = rot u x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rfl

section rot
variable {u : ℂ} (hn : 2 ≤ n) (hu : u ^ ((n + m) * (n - 1)) = 1)
include hn hu

theorem unit_u : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one hu (Nat.mul_ne_zero (by omega) (by omega))
theorem unit_ne : u ≠ 0 := norm_ne_zero_iff.1 (by rw [unit_u hn hu]; exact one_ne_zero)

theorem pow_step (k : ℕ) : (u ^ n ^ k) ^ (n + m) = u ^ (n + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (u ^ (n + m)) ^ n = u ^ (n + m) := by
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_mul] at hu
      rw [pow_succ, hu, one_mul]
    rw [pow_succ n, pow_mul, ← pow_mul, mul_comm n, pow_mul, ih, h1]

theorem Rhat_turn (k : ℕ) (x : Sph) : (Rhat (lam * u ^ (n + m)) n m)^[k] (rot u x) = rot (u ^ n ^ k) ((Rhat lam n m)^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', ← pow_step (m := m) hn hu k, pow_succ n, pow_mul]
    have hv0 : u ^ n ^ k ≠ 0 := pow_ne_zero _ (unit_ne hn hu)
    generalize u ^ n ^ k = v at hv0 ⊢
    generalize (Rhat lam n m)^[k] x = y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      by_cases hz : z = 0
      · subst hz; rw [rot_coe, mul_zero, Rhat_zero, Rhat_zero, rot_infty]
      · rw [rot_coe, Rhat_coe (mul_ne_zero hv0 hz), Rhat_coe hz, rot_coe]
        congr 1
        simp only [R]
        rw [mul_pow, mul_pow, pow_add]; field_simp

theorem basin_turn (x : Sph) : rot u x ∈ basin (lam * u ^ (n + m)) n m ↔ x ∈ basin lam n m := by
  rw [mem_basin_iff, mem_basin_iff]
  refine forall_congr' fun ρ => eventually_congr (Eventually.of_forall fun k => ?_)
  rw [Rhat_turn hn hu, rot_mem_nbInf (by rw [norm_pow, unit_u hn hu, one_pow])]

theorem crit_turn {c : ℂ} (h : c ∈ Crit (lam * u ^ (n + m)) n m) : u⁻¹ * c ∈ Crit lam n m := by
  have h : c ^ (n + m) = m * (lam * u ^ (n + m)) / n := h
  have h0 := pow_ne_zero (n + m) (unit_ne hn hu)
  change (_ * _) ^ (n + m) = _
  rw [mul_pow, h, inv_pow]; field_simp

omit hn hu in
theorem crit_turn' {c : ℂ} (h : c ∈ Crit lam n m) : u * c ∈ Crit (lam * u ^ (n + m)) n m := by
  have h : c ^ (n + m) = m * lam / n := h
  change (_ * _) ^ (n + m) = _
  rw [mul_pow, h]; ring

theorem image_turn : rotH u (unit_ne hn hu) '' frontier (Bas lam n m) = frontier (Bas (lam * u ^ (n + m)) n m) ∧ rotH u (unit_ne hn hu) '' Bas lam n m = Bas (lam * u ^ (n + m)) n m := by
  have h : ∀ x, rotH u (unit_ne hn hu) x ∈ basin (lam * u ^ (n + m)) n m ↔ x ∈ basin lam n m := fun x => by rw [rotH_apply]; exact basin_turn hn hu x
  exact ⟨image_fr _ rfl h, image_Bas _ rfl h⟩

theorem IsMS.turn (h : IsMS lam n m) : IsMS (lam * u ^ (n + m)) n m := by
  have hu0 := unit_ne hn hu
  have e : ∀ c : ℂ, (c : Sph) = rot u ((u⁻¹ * c : ℂ) : Sph) := fun c => by rw [rot_coe, mul_inv_cancel_left₀ hu0]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [← (image_turn hn hu).1]
    exact ⟨_, h.crit _ (crit_turn hn hu hc), by rw [rotH_apply]; exact (e c).symm⟩
  · have h1 := h.fin _ (crit_turn hn hu hc)
    have h2 : (range fun k : ℕ => u ^ k).Finite := by
      have hN : 0 < (n + m) * (n - 1) := Nat.mul_pos (by omega) (by omega)
      refine ((finite_lt_nat ((n + m) * (n - 1))).image fun k => u ^ k).subset ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨k % ((n + m) * (n - 1)), Nat.mod_lt _ hN, ?_⟩
      beta_reduce; conv_rhs => rw [← Nat.div_add_mod k ((n + m) * (n - 1)), pow_add, pow_mul, hu, one_pow, one_mul]
    refine (h2.image2 rot h1).subset ?_
    rintro _ ⟨k, rfl⟩
    beta_reduce
    rw [e c, Rhat_turn hn hu]
    exact ⟨_, ⟨_, rfl⟩, _, ⟨k, rfl⟩, rfl⟩

/-- the coordinate of `R_{λ u^N}`, for `u^{N(n-1)} = 1` -/
theorem HolCoord.turn_param {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) : HolCoord (lam * u ^ (n + m)) n m (fun w => rot u (Φ (u * w))) := by
  have hu0 := unit_ne hn hu
  have hu1 := unit_u hn hu
  have hcb : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, u * w ∈ Metric.closedBall (0 : ℂ) 1 := fun w hw => by
    rw [mem_cb, norm_mul, hu1, one_mul]; exact mem_cb.1 hw
  have hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, u * w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_b, norm_mul, hu1, one_mul]; exact mem_b.1 hw
  have him : ∀ {A B : Set ℂ}, (∀ w ∈ A, u * w ∈ B) → (∀ w ∈ B, u⁻¹ * w ∈ A) → (fun w => rot u (Φ (u * w))) '' A = rotH u hu0 '' (Φ '' B) := by
    intro A B h1 h2
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨_, h1 w hw, rfl⟩, rotH_apply _ _ _⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨u⁻¹ * w, h2 w hw, by beta_reduce; rw [mul_inv_cancel_left₀ hu0, rotH_apply]⟩
  have hi1 : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu1, inv_one]
  have hlr : ∀ x : Sph, low (rcp (rot u x)) = u⁻¹ * low (rcp x) := fun x => by
    induction x using OnePoint.rec with
    | infty => rw [rot_infty, rcp_infty, low_coe, mul_zero]
    | coe z => rw [rot_coe, low_rcp, low_rcp, mul_inv]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (rot_continuous hu0).comp_continuousOn (D.cont.comp (continuous_const.mul continuous_id).continuousOn hcb)
  · intro w hw w' hw' h
    beta_reduce at h
    rw [← rotH_apply u hu0, ← rotH_apply u hu0] at h
    exact mul_left_cancel₀ hu0 (D.inj (hb w hw) (hb w' hw') ((rotH u hu0).injective h))
  · rw [mul_zero, D.zero, rot_infty]
  · rw [him hb fun w hw => by rw [mem_b, norm_mul, hi1, one_mul]; exact mem_b.1 hw, D.img, (image_turn hn hu).2]
  · rw [him (B := Metric.sphere 0 1) (fun w hw => by rw [mem_s, norm_mul, hu1, one_mul]; exact mem_s.1 hw)
      fun w hw => by rw [mem_s, norm_mul, hi1, one_mul]; exact mem_s.1 hw, D.bdry, (image_turn hn hu).1]
  · intro w hw
    have h1 := Rhat_turn (lam := lam) hn hu 1 (Φ (u * w))
    rw [iterate_one, iterate_one, pow_one] at h1
    rw [h1, D.conj _ (hcb w hw)]
    -- `u^{n-1}` is an `N`-th root of unity
    have hv : (u ^ (n - 1)) ^ (n + m) = 1 := by rw [← pow_mul, mul_comm]; exact hu
    have hN : n + m ≠ 0 := by omega
    have : NeZero (n + m) := ⟨hN⟩
    obtain ⟨i, -, hi⟩ := (omega_prim hN).eq_pow_of_pow_eq_one hv
    have hrot : ∀ (i : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) 1 → Φ (((omega (n + m))⁻¹) ^ i * z) = rot ((omega (n + m)) ^ i) (Φ z) := by
      have hw1 : ‖(omega (n + m))⁻¹‖ = 1 := by rw [norm_inv, norm_eq_one_of_pow_eq_one (omega_pow_self hN) hN, inv_one]
      intro i z hz
      induction i with
      | zero => rw [pow_zero, pow_zero, one_mul]; generalize Φ z = y; induction y using OnePoint.rec with
        | infty => rfl
        | coe z => rw [rot_coe, one_mul]
      | succ i ih =>
        have h2 : ((omega (n + m))⁻¹) ^ i * z ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_cb, norm_mul, norm_pow, hw1, one_pow, one_mul]; exact mem_cb.1 hz
        rw [pow_succ', mul_assoc, D.rot _ h2, ih, pow_succ' (omega (n + m))]
        generalize Φ z = y; induction y using OnePoint.rec with
        | infty => rfl
        | coe z => rw [rot_coe, rot_coe, rot_coe, mul_assoc]
    have h2 := hrot i ((u * w) ^ n) (mem_cb.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_cb.1 (hcb w hw))))
    rw [inv_pow, show omega (n + m) ^ i = u ^ (n - 1) from hi] at h2
    have h3 : (u ^ (n - 1))⁻¹ * (u * w) ^ n = u * w ^ n := by
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, mul_pow, pow_succ u, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hu0)]
    rw [h3] at h2
    rw [h2]
    generalize Φ ((u * w) ^ n) = y; induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      rw [rot_coe, rot_coe, rot_coe, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · intro w hw
    rw [show u * ((omega (n + m))⁻¹ * w) = (omega (n + m))⁻¹ * (u * w) by ring, D.rot _ (hcb w hw)]
    generalize Φ (u * w) = y; induction y using OnePoint.rec with
    | infty => rfl
    | coe z => rw [rot_coe, rot_coe, rot_coe, rot_coe]; congr 1; ring
  · simp_rw [hlr]
    exact (D.hol.comp (differentiableOn_id.const_mul u) hb).const_mul _
  · simp_rw [hlr]
    have h1 : Tendsto (fun w : ℂ => u * w) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using mul_ne_zero hu0 hw⟩
      have : Tendsto (fun z : ℂ => u * z) (𝓝 0) (𝓝 (u * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    refine (D.norm.comp h1).congr fun w => ?_
    simp only [comp_apply]
    rw [div_mul_eq_div_div, div_eq_mul_inv _ u, mul_comm _ u⁻¹]

end rot

theorem gam_turn_param {Φ : ℂ → Sph} {s : UnitAddCircle} (h : ∀ θ, Φ (ee θ) ≠ ∞) (θ : UnitAddCircle) :
    gam (fun w => rot (ee s) (Φ (ee s * w))) θ = ee s * gam Φ (θ - s) := by
  have h1 : ee s * ee (-θ) = ee (-(θ - s)) := by rw [← ee_add]; congr 1; abel
  change low (rot (ee s) (Φ (ee s * ee (-θ)))) = ee s * low (Φ (ee (-(θ - s))))
  rw [h1, ← coe_low (h (-(θ - s)))]; rfl

/-! ### The mirror image -/

theorem Rhat_mirror (k : ℕ) (x : Sph) : (Rhat (conj lam) n m)^[k] (refl 1 norm_one x) = refl 1 norm_one ((Rhat lam n m)^[k] x) := by
  have step : ∀ x, Rhat (conj lam) n m (refl 1 norm_one x) = refl 1 norm_one (Rhat lam n m x) := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      by_cases hz : z = 0
      · subst hz; rw [refl_zero, Rhat_zero, Rhat_zero, refl_infty]
      · have hz' : conj z ≠ 0 := by simpa using hz
        rw [refl_coe, one_mul, Rhat_coe hz', Rhat_coe hz, refl_coe, one_mul]
        congr 1; simp [R]
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, step, ← iterate_succ_apply' (Rhat lam n m)]

theorem basin_mirror (x : Sph) : refl 1 norm_one x ∈ basin (conj lam) n m ↔ x ∈ basin lam n m := by
  rw [mem_basin_iff, mem_basin_iff]
  refine forall_congr' fun ρ => eventually_congr (Eventually.of_forall fun k => ?_)
  rw [Rhat_mirror, refl_mem_nbInf]

theorem crit_mirror {c : ℂ} : conj c ∈ Crit (conj lam) n m ↔ c ∈ Crit lam n m := by
  change conj c ^ (n + m) = m * conj lam / n ↔ c ^ (n + m) = m * lam / n
  rw [← (starRingEnd ℂ).injective.eq_iff (a := c ^ (n + m))]; simp

theorem IsMS.mirror (h : IsMS lam n m) : IsMS (conj lam) n m := by
  have e : ∀ c : ℂ, (c : Sph) = refl 1 norm_one ((conj c : ℂ) : Sph) := fun c => by rw [refl_coe, one_mul, conj_conj]
  have hc' : ∀ c ∈ Crit (conj lam) n m, conj c ∈ Crit lam n m := fun c hc => crit_mirror.1 (by rwa [conj_conj])
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [← image_fr (refl 1 norm_one) rfl basin_mirror]
    exact ⟨_, h.crit _ (hc' c hc), (e c).symm⟩
  · refine ((h.fin _ (hc' c hc)).image (refl 1 norm_one)).subset ?_
    rintro _ ⟨k, rfl⟩
    beta_reduce
    rw [e c, Rhat_mirror]
    exact ⟨_, ⟨k, rfl⟩, rfl⟩

/-- the coordinate of `R_{λ̄}` -/
theorem HolCoord.mirror {Φ : ℂ → Sph} (hN : n + m ≠ 0) (D : HolCoord lam n m Φ) : HolCoord (conj lam) n m (fun w => refl 1 norm_one (Φ (conj w))) := by
  have hcb : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, conj w ∈ Metric.closedBall (0 : ℂ) 1 := fun w hw => by
    rw [mem_cb, Complex.norm_conj]; exact mem_cb.1 hw
  have hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, conj w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_b, Complex.norm_conj]; exact mem_b.1 hw
  have hs : ∀ w ∈ Metric.sphere (0 : ℂ) 1, conj w ∈ Metric.sphere (0 : ℂ) 1 := fun w hw => by
    rw [mem_s, Complex.norm_conj]; exact mem_s.1 hw
  have him : ∀ {A : Set ℂ}, (∀ w ∈ A, conj w ∈ A) → (fun w => refl 1 norm_one (Φ (conj w))) '' A = refl 1 norm_one '' (Φ '' A) := by
    intro A h1
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨_, h1 w hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨conj w, h1 w hw, by beta_reduce; rw [conj_conj]⟩
  have hlr : ∀ x : Sph, low (rcp (refl 1 norm_one x)) = conj (low (rcp x)) := fun x => by
    induction x using OnePoint.rec with
    | infty => rw [refl_infty, rcp_infty, low_coe, map_zero]
    | coe z => rw [refl_coe, one_mul, low_rcp, low_rcp, map_inv₀]
  have hω : conj (omega (n + m)) = (omega (n + m))⁻¹ :=
    (inv_eq_conj (norm_eq_one_of_pow_eq_one (omega_pow_self hN) hN)).symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (refl 1 norm_one).continuous.comp_continuousOn (D.cont.comp continuous_conj.continuousOn hcb)
  · intro w hw w' hw' h
    exact (starRingEnd ℂ).injective (D.inj (hb w hw) (hb w' hw') ((refl 1 norm_one).injective h))
  · rw [map_zero, D.zero, refl_infty]
  · rw [him hb, D.img, image_Bas _ rfl basin_mirror]
  · rw [him hs, D.bdry, image_fr _ rfl basin_mirror]
  · intro w hw
    have h1 := Rhat_mirror (lam := lam) (n := n) (m := m) 1 (Φ (conj w))
    rw [iterate_one, iterate_one] at h1
    rw [h1, D.conj _ (hcb w hw), map_pow]
  · intro w hw
    have h1 := D.rot (omega (n + m) * (omega (n + m) * conj w)) (by
      have := norm_eq_one_of_pow_eq_one (omega_pow_self hN) hN
      rw [mem_cb, norm_mul, norm_mul, this, one_mul, one_mul]; exact mem_cb.1 (hcb w hw))
    rw [inv_mul_cancel_left₀ (omega_ne_zero _)] at h1
    have h2 := D.rot (omega (n + m) * conj w) (by
      have := norm_eq_one_of_pow_eq_one (omega_pow_self hN) hN
      rw [mem_cb, norm_mul, this, one_mul]; exact mem_cb.1 (hcb w hw))
    rw [inv_mul_cancel_left₀ (omega_ne_zero _)] at h2
    rw [map_mul, ← hω, conj_conj, h2]
    generalize Φ (omega (n + m) * conj w) = y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      rw [rot_coe, refl_coe, refl_coe, rot_coe, one_mul, one_mul, map_mul, hω, mul_inv_cancel_left₀ (omega_ne_zero _)]
  · simp_rw [hlr]
    intro w hw
    have h1 := (D.hol.differentiableAt (Metric.isOpen_ball.mem_nhds (hb w hw)))
    have h2 := h1.conj_conj
    rw [conj_conj] at h2
    exact h2.differentiableWithinAt
  · simp_rw [hlr]
    have h1 : Tendsto (fun w : ℂ => conj w) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using by simpa using hw⟩
      have : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 (conj 0)) := continuous_conj.tendsto 0
      rw [map_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have h2 := (continuous_conj.tendsto (1 : ℂ)).comp (D.norm.comp h1)
    rw [map_one] at h2
    refine h2.congr fun w => ?_
    simp only [comp_apply]; rw [map_div₀, conj_conj]

theorem gam_mirror {Φ : ℂ → Sph} (h : ∀ θ, Φ (ee θ) ≠ ∞) (θ : UnitAddCircle) : gam (fun w => refl 1 norm_one (Φ (conj w))) θ = conj (gam Φ (-θ)) := by
  have h1 : conj (ee (-θ)) = ee (-(-θ)) := by rw [← inv_eq_conj (ee_norm _), ← ee_neg]
  change low (refl 1 norm_one (Φ (conj (ee (-θ))))) = conj (low (Φ (ee (-(-θ)))))
  rw [h1, ← coe_low (h _), refl_coe, one_mul]; rfl

theorem HolCoord.coe_ne (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) (θ : UnitAddCircle) : Φ (ee θ) ≠ ∞ := fun h =>
  infty_notMem_frontier hlam hn hm (h ▸ D.toDiscCoord.mem_fr (ee_norm θ))

end Gasket
