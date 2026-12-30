import Gasket.Rays
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Lemmas 2.1(a) and 2.4: the coordinate on the closed disc

From Böttcher's theorem in its global form, Carathéodory's continuity theorem, hypothesis (G) and the local connectivity of `β`
we obtain `DiscCoord`. The symmetry `Φ(ω⁻¹z) = ω Φ(z)` is proved here from the normalisation of the Böttcher coordinate.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-! ### `z ↦ 1/z` on the sphere -/

/-- `z ↦ 1/z` -/
noncomputable def rcp : Sph ≃ₜ Sph := (refl 1 norm_one).trans (inversion 1 one_pos)

theorem rcp_infty : rcp ∞ = ((0 : ℂ) : Sph) := rfl

theorem rcp_coe {z : ℂ} (hz : z ≠ 0) : rcp (z : Sph) = ((z⁻¹ : ℂ) : Sph) := by
  have h : (1 : ℂ) * conj z ≠ 0 := by simpa using hz
  change invFun ((1 : ℝ) : ℂ) ((1 * conj z : ℂ) : Sph) = _
  rw [invFun_coe _ h]; congr 1; simp

theorem rcp_zero : rcp ((0 : ℂ) : Sph) = ∞ := by
  change invFun ((1 : ℝ) : ℂ) ((1 * conj 0 : ℂ) : Sph) = _
  rw [map_zero, mul_zero, invFun_zero]

theorem rcp_rcp (x : Sph) : rcp (rcp x) = x := by
  induction x using OnePoint.rec with
  | infty => rw [rcp_infty, rcp_zero]
  | coe z =>
    by_cases hz : z = 0
    · rw [hz, rcp_zero, rcp_infty]
    · rw [rcp_coe hz, rcp_coe (inv_ne_zero hz), inv_inv]

theorem rcp_mul {u : ℂ} (hu : u ≠ 0) (z : ℂ) : rcp ((u * z : ℂ) : Sph) = rot u⁻¹ (rcp (z : Sph)) := by
  by_cases hz : z = 0
  · rw [hz, mul_zero, rcp_zero, rot_infty]
  · rw [rcp_coe hz, rcp_coe (mul_ne_zero hu hz), rot_coe, mul_inv]

/-! ### Rotations preserve `B` -/

theorem rot_continuous {u : ℂ} (hu : u ≠ 0) : Continuous (rot u) := by
  have h : rot u = (Homeomorph.mulLeft₀ u hu).onePointCongr := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rfl
  rw [h]; exact Homeomorph.continuous _

theorem rot_mem_basin {u : ℂ} (hN : n + m ≠ 0) (hu : u ^ (n + m) = 1) {x : Sph} (hx : x ∈ basin lam n m) : rot u x ∈ basin lam n m := by
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hN] at hu; exact zero_ne_one hu
  have h1 : ∀ k : ℕ, ∃ v : ℂ, ‖v‖ = 1 ∧ (Rhat lam n m)^[k] (rot u x) = rot v ((Rhat lam n m)^[k] x) := fun k =>
    ⟨u ^ n ^ k, by rw [norm_pow, norm_eq_one_of_pow_eq_one hu hN, one_pow], Rhat_rot_iterate hu0 hu k x⟩
  rw [mem_basin_iff] at hx ⊢
  refine fun ρ => (hx ρ).mono fun k hk => ?_
  obtain ⟨v, hv, h⟩ := h1 k
  rw [h]
  generalize (Rhat lam n m)^[k] x = y at hk ⊢
  induction y using OnePoint.rec with
  | infty => exact infty_mem_nbInf ρ
  | coe z => rw [rot_coe, coe_mem_nbInf, norm_mul, hv, one_mul]; exact coe_mem_nbInf.1 hk

theorem rot_mem_Bas {u : ℂ} (hN : n + m ≠ 0) (hu : u ^ (n + m) = 1) {x : Sph} (hx : x ∈ Bas lam n m) : rot u x ∈ Bas lam n m := by
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hN] at hu; exact zero_ne_one hu
  have h1 : IsPreconnected (rot u '' Bas lam n m) := isPreconnected_connectedComponentIn.image _ (rot_continuous hu0).continuousOn
  exact h1.subset_connectedComponentIn ⟨∞, mem_connectedComponentIn infty_mem_basin, rfl⟩
    (by rintro _ ⟨y, hy, rfl⟩; exact rot_mem_basin hN hu (connectedComponentIn_subset _ _ hy)) ⟨x, hx, rfl⟩

/-! ### The Böttcher coordinate of `R` -/

theorem ratMap_eq (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) : ratMap (X ^ (n + m) + C lam) (X ^ m) = Rhat lam n m := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [Rhat_zero]
      change (if eval 0 (X ^ m : ℂ[X]) = 0 then _ else _) = _
      rw [if_pos (by rw [eval_pow, eval_X, zero_pow (by omega)])]
    · rw [Rhat_coe hz]
      have h1 := pow_ne_zero m hz
      change (if eval z (X ^ m : ℂ[X]) = 0 then _ else _) = _
      rw [if_neg (by rwa [eval_pow, eval_X])]
      congr 1
      rw [eval_add, eval_pow, eval_pow, eval_X, eval_C, R, pow_add]; field_simp

/-- the critical points of `P/Q` with `P = X^N + λ`, `Q = X^m` -/
theorem crit_of_eval (hn1 : 1 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc0 : c ≠ 0)
    (hc2 : (derivative (X ^ (n + m) + C lam) * X ^ m - (X ^ (n + m) + C lam) * derivative (X ^ m) : ℂ[X]).eval c = 0) :
    c ∈ Crit lam n m := by
  simp only [derivative_add, derivative_X_pow, derivative_C, add_zero, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C,
    eval_natCast, map_natCast] at hc2
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  change c ^ (n + m) = m * lam / n
  rw [eq_div_iff hn0]
  have e1 : c * c ^ (n + m - 1) = c ^ (n + m) := by rw [← pow_succ']; congr 1; omega
  have e2 : c * c ^ (m - 1) = c ^ m := by rw [← pow_succ']; congr 1; omega
  have e3 : (((n + m : ℕ) : ℂ) * (c * c ^ (n + m - 1)) - (c ^ (n + m) + lam) * m) * c ^ m = 0 := by
    calc _ = ((n + m : ℕ) : ℂ) * (c * c ^ (n + m - 1)) * c ^ m - (c ^ (n + m) + lam) * (m * (c * c ^ (m - 1))) := by rw [e2]; ring
      _ = c * (((n + m : ℕ) : ℂ) * c ^ (n + m - 1) * c ^ m - (c ^ (n + m) + lam) * (m * c ^ (m - 1))) := by ring
      _ = 0 := by rw [hc2, mul_zero]
  have e4 := (mul_eq_zero.1 e3).resolve_right (pow_ne_zero m hc0)
  rw [e1] at e4; push_cast at e4; linear_combination e4

theorem coprime_PQ (hlam : lam ≠ 0) : IsCoprime (X ^ (n + m) + C lam : ℂ[X]) (X ^ m) := by
  refine ⟨C lam⁻¹, -(C lam⁻¹ * X ^ n), ?_⟩
  have : (C lam⁻¹ * C lam : ℂ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hlam, C_1]
  rw [pow_add]; linear_combination this

theorem poly_facts (hn : 1 ≤ n) (m : ℕ) : (X ^ (n + m) + C lam : ℂ[X]).Monic ∧
    (X ^ (n + m) + C lam : ℂ[X]).natDegree = (X ^ m : ℂ[X]).natDegree + n :=
  ⟨monic_X_pow_add_C lam (by omega), by rw [natDegree_X_pow_add_C, natDegree_X_pow, add_comm]⟩

theorem critSet_sub (hn : 1 ≤ n) (hm : 1 ≤ m) : ∀ c ∈ critSet (X ^ (n + m) + C lam) (X ^ m),
    c = ∞ ∨ ∃ a : ℂ, c = a ∧ (a = 0 ∨ a ∈ Crit lam n m) := by
  rintro c (h | ⟨a, rfl, h⟩)
  · exact Or.inl h
  · by_cases h0 : a = 0
    · exact Or.inr ⟨a, rfl, Or.inl h0⟩
    · exact Or.inr ⟨a, rfl, Or.inr (crit_of_eval hn hm h0 h)⟩

/-- **Lemma 2.1(a)**: the inverse Böttcher coordinate `f(z) = 1/φ⁻¹(1/z)` on the unit disc. -/
theorem boettcher_disc' (hB : Boettcher) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∉ Bas lam n m) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧ InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧
      Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1) ∧ (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (rcp (f z)) = rcp (f (z ^ n)) := by
  have hn1 : 1 ≤ n := by omega
  have hrat := ratMap_eq hlam hn1 hm
  have himm : immBasin (ratMap (X ^ (n + m) + C lam) (X ^ m)) = Bas lam n m := by rw [hrat]; rfl
  have hmon : (X ^ (n + m) + C lam : ℂ[X]).Monic := monic_X_pow_add_C lam (by omega)
  have hcop := coprime_PQ (n := n) (m := m) hlam
  have hdeg : (X ^ (n + m) + C lam : ℂ[X]).natDegree = (X ^ m : ℂ[X]).natDegree + n := by
    rw [natDegree_X_pow_add_C, natDegree_X_pow, add_comm]
  rcases hB _ _ n hn hmon (monic_X_pow m) hcop hdeg with ⟨ψ, h1, h2, h3, h4, h5⟩ | ⟨c, hc1, hc2, hc3⟩
  swap
  · exfalso
    rw [himm] at hc1
    rw [hrat] at hc3
    have hc0 : c ≠ 0 := by rintro rfl; exact hc3 1 Rhat_zero
    have hcr : c ∈ Crit lam n m := crit_of_eval hn1 hm hc0 hc2
    exact hG c hcr hc1
  rw [himm] at h3
  rw [hrat] at h5
  have hne : ∀ w, 1 < ‖w‖ → ψ w ≠ 0 := fun w hw h => by
    have := h5 w hw; rw [h, Rhat_zero] at this; exact infty_ne_coe _ this
  let f : ℂ → ℂ := fun z => if z = 0 then 0 else (ψ z⁻¹)⁻¹
  have hf0 : f 0 = 0 := if_pos rfl
  have hf : ∀ z, z ≠ 0 → f z = (ψ z⁻¹)⁻¹ := fun z hz => if_neg hz
  have hinv : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 1 < ‖z⁻¹‖ := fun z hz h0 => by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 (mem_ball_zero_iff.1 hz)
  have hrf : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → rcp (f z) = (ψ z⁻¹ : Sph) := fun z hz h0 => by
    rw [hf z h0, rcp_coe (inv_ne_zero (hne _ (hinv z hz h0))), inv_inv]
  have hlim : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1) := by
    have h6 := ((h4.comp tendsto_inv₀_nhdsNE_zero).inv₀ one_ne_zero)
    rw [inv_one] at h6
    refine h6.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    change (ψ z⁻¹ / z⁻¹)⁻¹ = f z / z
    rw [hf z hz, inv_div, div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have hcont : ContinuousAt f 0 := by
    rw [continuousAt_iff_punctured_nhds, hf0]
    have h7 : Tendsto (fun z : ℂ => f z / z * z) (𝓝[≠] 0) (𝓝 (1 * 0)) :=
      hlim.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at h7
    exact h7.congr' (eventually_nhdsWithin_of_forall fun z hz => div_mul_cancel₀ _ hz)
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨f, ?_, ?_, hf0, hlim, ?_, ?_⟩
  · refine (differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds 0 one_pos)).1 ⟨?_, hcont⟩
    rintro z ⟨hz, h0⟩
    have h0' : z ≠ 0 := h0
    have h8 : DifferentiableAt ℂ (fun z => (ψ z⁻¹)⁻¹) z :=
      (((h1.differentiableAt (hopen.mem_nhds (hinv z hz h0'))).comp z (differentiableAt_inv h0')).inv (hne _ (hinv z hz h0')))
    have h9 : f =ᶠ[𝓝 z] fun z => (ψ z⁻¹)⁻¹ := by filter_upwards [isOpen_ne.mem_nhds h0'] with y hy using hf y hy
    exact (h8.congr_of_eventuallyEq h9).differentiableWithinAt
  · intro z hz w hw h
    by_cases hz0 : z = 0 <;> by_cases hw0 : w = 0
    · rw [hz0, hw0]
    · rw [hz0, hf0, hf w hw0] at h; exact absurd h.symm (inv_ne_zero (hne _ (hinv w hw hw0)))
    · rw [hw0, hf0, hf z hz0] at h; exact absurd h (inv_ne_zero (hne _ (hinv z hz hz0)))
    · rw [hf z hz0, hf w hw0] at h
      exact inv_injective (h2 (hinv z hz hz0) (hinv w hw hw0) (inv_injective h))
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases h0 : z = 0
      · change rcp (f z) ∈ _
        rw [h0, hf0, rcp_zero]; exact mem_connectedComponentIn infty_mem_basin
      · change rcp (f z) ∈ _
        rw [hrf z hz h0]; exact (h3 ▸ (⟨_, hinv z hz h0, rfl⟩ : (ψ z⁻¹ : Sph) ∈ (fun w => (ψ w : Sph)) '' {w | 1 < ‖w‖})
          : (ψ z⁻¹ : Sph) ∈ Bas lam n m \ {∞}).1
    · intro hx
      by_cases hx0 : x = ∞
      · exact ⟨0, Metric.mem_ball_self one_pos, by change rcp (f 0) = _; rw [hf0, rcp_zero, hx0]⟩
      · have : x ∈ (fun w => (ψ w : Sph)) '' {w | 1 < ‖w‖} := h3 ▸ ⟨hx, hx0⟩
        obtain ⟨w, hw, rfl⟩ := this
        have hw' : 1 < ‖w‖ := hw
        have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw')
        have hwb : w⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw'
        exact ⟨w⁻¹, hwb, by change rcp (f w⁻¹) = _; rw [hrf _ hwb (inv_ne_zero hw0), inv_inv]⟩
  · intro z hz
    by_cases h0 : z = 0
    · rw [h0, zero_pow (by omega), hf0, rcp_zero, Rhat_infty]
    · have hzn : z ^ n ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) (by omega)
      rw [hrf z hz h0, hrf _ hzn (pow_ne_zero _ h0), h5 _ (hinv z hz h0), inv_pow]

theorem notMem_Bas_of_frontier (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {x : Sph} (hx : x ∈ frontier (Bas lam n m)) : x ∉ Bas lam n m := by
  rw [(isOpen_Bas hlam hn hm).frontier_eq] at hx; exact hx.2

theorem boettcher_disc (hB : Boettcher) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧ InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧
      Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1) ∧ (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (rcp (f z)) = rcp (f (z ^ n)) :=
  boettcher_disc' hB hlam hn hm fun c hc => notMem_Bas_of_frontier hlam hn hm (hG c hc)

/-! ### The symmetry -/

/-- A number all of whose `n^k`-th powers stay near `1` is `1`. -/
theorem eq_one_of_powers (hn : 2 ≤ n) : ∃ δ > (0 : ℝ), ∀ x : ℂ, (∀ k : ℕ, ‖x ^ n ^ k - 1‖ < δ) → x = 1 := by
  have h1 := (hasDerivAt_pow n (1 : ℂ)).isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ x : ℂ, ‖x - 1‖ < δ → 3 / 2 * ‖x - 1‖ ≤ ‖x ^ n - 1‖ := by
    intro x hx
    have h4 := h2 (y := x) (by rwa [dist_eq_norm])
    simp only [one_pow, mul_one, smul_eq_mul] at h4
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h5 : ‖(x - 1) * (n : ℂ)‖ ≤ ‖x ^ n - 1 - (x - 1) * n‖ + ‖x ^ n - 1‖ := by
      calc _ = ‖(x ^ n - 1) - (x ^ n - 1 - (x - 1) * n)‖ := by congr 1; ring
        _ ≤ _ := by rw [add_comm]; exact norm_sub_le _ _
    rw [norm_mul, norm_natCast] at h5
    nlinarith [norm_nonneg (x - 1)]
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have h4 : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖x - 1‖ ≤ ‖x ^ n ^ k - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := h3 _ (hx k)
      rw [pow_succ n, pow_mul]
      calc _ = 3 / 2 * ((3 / 2 : ℝ) ^ k * ‖x - 1‖) := by ring
        _ ≤ 3 / 2 * ‖x ^ n ^ k - 1‖ := by gcongr
        _ ≤ _ := this
  by_contra hne
  have h5 : 0 < ‖x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (δ / ‖x - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ h5] at hk
  linarith [h4 k, hx k]

theorem open_image {f : ℂ → ℂ} (h1 : DifferentiableOn ℂ f (Metric.ball 0 1)) (h2 : InjOn f (Metric.ball 0 1)) :
    ∀ s ⊆ Metric.ball (0 : ℂ) 1, IsOpen s → IsOpen (f '' s) := by
  refine ((h1.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected).resolve_left ?_
  rintro ⟨w, hw⟩
  have ha : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hb : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have := h2 ha hb ((hw _ ha).trans (hw _ hb).symm)
  norm_num at this

/-- **(2.3)**: the coordinate commutes with the rotations, by the normalisation at `∞`. -/
theorem coord_symm (hn : 2 ≤ n) (hm : 1 ≤ m) {f : ℂ → ℂ} (h1 : DifferentiableOn ℂ f (Metric.ball 0 1))
    (h2 : InjOn f (Metric.ball 0 1)) (h0 : f 0 = 0) (hlim : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1))
    (himg : (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m)
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (rcp (f z)) = rcp (f (z ^ n))) {ω : ℂ} (hω : ω ^ (n + m) = 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f (ω⁻¹ * z) = ω⁻¹ * f z := by
  have hN : n + m ≠ 0 := by omega
  let Z : Set ℂ := {x | x ^ (n + m) = 1}
  have hZf : Z.Finite := by
    refine ((X ^ (n + m) - C 1 : ℂ[X]).roots.toFinset.finite_toSet).subset fun x hx => ?_
    have hx' : x ^ (n + m) = 1 := hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero (by omega) 1), IsRoot, eval_sub, eval_pow, eval_X, eval_C, hx',
      sub_self]
  have hZ0 : ∀ x ∈ Z, x ≠ 0 := by rintro x hx rfl; exact zero_ne_one ((zero_pow hN).symm.trans hx)
  have hZi : ∀ x ∈ Z, x⁻¹ ∈ Z := fun x hx => by change (x⁻¹) ^ _ = 1; rw [inv_pow, show x ^ (n + m) = 1 from hx, inv_one]
  have hZp : ∀ x ∈ Z, ∀ k : ℕ, x ^ k ∈ Z := fun x hx k => by
    change (x ^ k) ^ _ = 1; rw [← pow_mul, mul_comm, pow_mul, show x ^ (n + m) = 1 from hx, one_pow]
  have hZn : ∀ x ∈ Z, ‖x⁻¹‖ = 1 := fun x hx => norm_eq_one_of_pow_eq_one (hZi x hx) hN
  have hZb : ∀ x ∈ Z, ∀ z ∈ Metric.ball (0 : ℂ) 1, x⁻¹ * z ∈ Metric.ball (0 : ℂ) 1 := fun x hx z hz => by
    rw [mem_ball_zero_iff, norm_mul, hZn x hx, one_mul]; exact mem_ball_zero_iff.1 hz
  have hpb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ k ≠ 0, z ^ k ∈ Metric.ball (0 : ℂ) 1 := fun z hz k hk => by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) hk
  have hrinj : ∀ a b : ℂ, rcp (a : Sph) = rcp (b : Sph) → a = b := fun a b h => coe_injective (rcp.injective h)
  -- the comparison map
  have hU : ∀ x : ℂ, ∀ z : ℂ, ∃ u, x ∈ Z → z ∈ Metric.ball (0 : ℂ) 1 → u ∈ Metric.ball (0 : ℂ) 1 ∧ f u = x * f (x⁻¹ * z) := by
    intro x z
    by_cases hx : x ∈ Z
    · by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · have h3 : rcp ((x * f (x⁻¹ * z) : ℂ) : Sph) ∈ Bas lam n m := by
          rw [rcp_mul (hZ0 x hx)]
          exact rot_mem_Bas hN (hZi x hx) (himg ▸ ⟨_, hZb x hx z hz, rfl⟩)
        rw [← himg] at h3
        obtain ⟨u, hu, h4⟩ := h3
        exact ⟨u, fun _ _ => ⟨hu, hrinj _ _ h4⟩⟩
      · exact ⟨0, fun _ h => absurd h hz⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose U hU using hU
  have hUpow : ∀ x ∈ Z, ∀ z ∈ Metric.ball (0 : ℂ) 1, U x z ^ n = U (x ^ n) (z ^ n) := by
    intro x hx z hz
    obtain ⟨a1, a2⟩ := hU x z hx hz
    obtain ⟨b1, b2⟩ := hU (x ^ n) (z ^ n) (hZp x hx n) (hpb z hz n (by omega))
    refine h2 (hpb _ a1 n (by omega)) b1 (hrinj _ _ ?_)
    rw [← hconj _ a1, a2, b2, rcp_mul (hZ0 x hx), Rhat_rot (inv_ne_zero (hZ0 x hx)) (hZi x hx), hconj _ (hZb x hx z hz),
      rcp_mul (pow_ne_zero n (hZ0 x hx)), mul_pow, inv_pow]
  have hUpow' : ∀ k : ℕ, ∀ x ∈ Z, ∀ z ∈ Metric.ball (0 : ℂ) 1, U x z ^ n ^ k = U (x ^ n ^ k) (z ^ n ^ k) := by
    intro k
    induction k with
    | zero => intro x _ z _; simp
    | succ k ih =>
      intro x hx z hz
      rw [pow_succ n, pow_mul, ih x hx z hz, hUpow _ (hZp x hx _) _ (hpb z hz _ (pow_ne_zero _ (by omega))), ← pow_mul, ← pow_mul]
  have hcont : ContinuousAt f 0 := (h1.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have hmulx : ∀ x ∈ Z, Tendsto (fun z => x⁻¹ * z) (𝓝[≠] 0) (𝓝[≠] 0) := fun x hx => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun z hz => mul_ne_zero (inv_ne_zero (hZ0 x hx)) hz)
    have : Tendsto (fun z : ℂ => x⁻¹ * z) (𝓝 0) (𝓝 (x⁻¹ * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 := nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  have hU0 : ∀ x ∈ Z, Tendsto (U x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    intro x hx
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have h3 : IsOpen (f '' (Metric.ball 0 (min ε 1))) :=
        open_image h1 h2 _ (Metric.ball_subset_ball (min_le_right _ _)) Metric.isOpen_ball
      have h4 : Tendsto (fun z => x * f (x⁻¹ * z)) (𝓝[≠] 0) (𝓝 (x * f 0)) :=
        ((hcont.tendsto.comp ((hmulx x hx).mono_right nhdsWithin_le_nhds))).const_mul x
      have h5 : x * f 0 ∈ f '' (Metric.ball 0 (min ε 1)) := by
        rw [h0, mul_zero]; exact ⟨0, Metric.mem_ball_self (lt_min hε one_pos), h0⟩
      filter_upwards [h4 (h3.mem_nhds h5), hball] with z hz hzb
      obtain ⟨u, hu, h6⟩ := hz
      obtain ⟨a1, a2⟩ := hU x z hx hzb
      rw [h2 a1 (Metric.ball_subset_ball (min_le_right _ _) hu) (a2.trans h6.symm)]
      exact Metric.ball_subset_ball (min_le_left _ _) hu
    · filter_upwards [hball, self_mem_nhdsWithin] with z hz hz0 h
      obtain ⟨a1, a2⟩ := hU x z hx hz
      have h : U x z = 0 := h
      rw [h, h0, eq_comm, mul_eq_zero] at a2
      have a3 := h2 (hZb x hx z hz) (Metric.mem_ball_self one_pos) ((a2.resolve_left (hZ0 x hx)).trans h0.symm)
      exact mul_ne_zero (inv_ne_zero (hZ0 x hx)) hz0 a3
  have hUlim : ∀ x ∈ Z, Tendsto (fun z => U x z / z) (𝓝[≠] 0) (𝓝 1) := by
    intro x hx
    have h3 := ((hlim.comp (hU0 x hx)).inv₀ one_ne_zero).mul (hlim.comp (hmulx x hx))
    rw [inv_one, mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [hball, self_mem_nhdsWithin, (hU0 x hx) self_mem_nhdsWithin] with z hz hz0 hUz
    obtain ⟨a1, a2⟩ := hU x z hx hz
    have hUz : U x z ≠ 0 := hUz
    have hz0 : z ≠ 0 := hz0
    have hx0 := hZ0 x hx
    have hfz : f (x⁻¹ * z) ≠ 0 := fun h => mul_ne_zero (inv_ne_zero hx0) hz0
      (h2 (hZb x hx z hz) (Metric.mem_ball_self one_pos) (h.trans h0.symm))
    simp only [comp_apply]
    rw [a2]; generalize f (x⁻¹ * z) = q at hfz
    field_simp
  obtain ⟨δ, hδ, hδ1⟩ := eq_one_of_powers hn
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x ∈ Z, ‖U x z / z - 1‖ < δ := by
    rw [eventually_all_finite hZf]
    intro x hx
    have := (Metric.tendsto_nhds.1 (hUlim x hx)) δ hδ
    simpa only [dist_eq_norm] using this
  obtain ⟨r, hr, hr1⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hkey : ∀ x ∈ Z, ∀ z ∈ Metric.ball (0 : ℂ) (min r 1), f z = x * f (x⁻¹ * z) := by
    intro x hx z hz
    by_cases hz0 : z = 0
    · rw [hz0, mul_zero, h0, mul_zero]
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (min_le_right _ _) hz
    have h3 : U x z / z = 1 := by
      refine hδ1 _ fun k => ?_
      rw [div_pow, hUpow' k x hx z hz1]
      refine hr1 ⟨?_, pow_ne_zero _ hz0⟩ _ (hZp x hx _)
      rw [mem_ball_zero_iff, norm_pow]
      have h4 := mem_ball_zero_iff.1 hz
      exact (pow_le_of_le_one (norm_nonneg _) (h4.le.trans (min_le_right _ _)) (pow_ne_zero _ (by omega))).trans_lt
        (h4.trans_le (min_le_left _ _))
    have h5 : U x z = z := by rwa [div_eq_one_iff_eq hz0] at h3
    have := (hU x z hx hz1).2; rwa [h5] at this
  have hω0 : ω ≠ 0 := hZ0 ω hω
  have h3 : EqOn f (fun z => ω * f (ω⁻¹ * z)) (Metric.ball 0 1) := by
    refine (h1.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball)
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self one_pos) ?_
    · exact (h1.comp (differentiableOn_id.const_mul _) (hZb ω hω)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr one_pos)] with z hz using hkey ω hω z hz
  intro z hz
  have h4 : f z = ω * f (ω⁻¹ * z) := h3 hz
  rw [h4, inv_mul_cancel_left₀ hω0]

/-! ### The boundary -/

/-- The image `W` of the disc is `B` in the coordinate `1/z`; it is bounded, because `0` is not in the closure of `B`. -/
theorem disc_facts (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {f : ℂ → ℂ} (h1 : DifferentiableOn ℂ f (Metric.ball 0 1)) (h2 : InjOn f (Metric.ball 0 1)) (h0 : f 0 = 0)
    (himg : (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m)
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (rcp (f z)) = rcp (f (z ^ n))) :
    IsOpen (f '' Metric.ball 0 1) ∧ ((↑) '' (f '' Metric.ball 0 1) : Set Sph) = rcp ⁻¹' Bas lam n m ∧
      (∀ z : ℂ, z ∈ frontier (f '' Metric.ball 0 1) ↔ rcp (z : Sph) ∈ frontier (Bas lam n m)) ∧
      ((0 : ℂ) : Sph) ∉ closure (Bas lam n m) ∧ Bornology.IsBounded (f '' Metric.ball 0 1) := by
  set W := f '' Metric.ball 0 1 with hW
  have hWo : IsOpen W := open_image h1 h2 _ subset_rfl Metric.isOpen_ball
  have hWB : ((↑) '' W : Set Sph) = rcp ⁻¹' Bas lam n m := by
    rw [← himg]; ext x; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, h⟩; exact ⟨f z, ⟨z, hz, rfl⟩, rcp.injective h⟩
  have hWf : ∀ z : ℂ, z ∈ frontier W ↔ rcp (z : Sph) ∈ frontier (Bas lam n m) := by
    intro z
    have e1 := isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage continuous_coe ((↑) '' W : Set Sph)
    rw [preimage_image_eq _ coe_injective, hWB, ← rcp.preimage_frontier] at e1
    rw [← e1]; rfl
  -- `0` is not in the closure of `B`
  have hdisj : Disjoint (Trap lam n m) (Bas lam n m) := by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    have h3 : ((0 : ℂ) : Sph) ∈ Bas lam n m := by
      have : Bas lam n m = Trap lam n m := (connectedComponentIn_eq hx2).trans (connectedComponentIn_eq hx1).symm
      rw [this]; exact mem_connectedComponentIn zero_mem_basin
    rw [← himg] at h3
    obtain ⟨z, hz, h4⟩ := h3
    have := hconj z hz
    change rcp (f z) = _ at h4
    rw [h4, Rhat_zero, ← rcp_zero] at this
    have h5 : (0 : ℂ) = f (z ^ n) := coe_injective (rcp.injective this)
    have hz' := mem_b.1 hz
    have h6 := h2 (Metric.mem_ball_self one_pos) (mem_b.2 (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz' (by omega))) (h0.trans h5)
    have h7 : z = 0 := pow_eq_zero_iff (by omega) |>.1 h6.symm
    rw [h7, h0, rcp_zero] at h4; exact infty_ne_coe _ h4
  have h0cl : ((0 : ℂ) : Sph) ∉ closure (Bas lam n m) := fun h => by
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h _ (isOpen_Trap hlam hn hm) (mem_connectedComponentIn zero_mem_basin)
    exact (Set.disjoint_left.1 hdisj) hy1 hy2
  have hbd : Bornology.IsBounded W := by
    have h3 : IsOpen (rcp ⁻¹' (closure (Bas lam n m))ᶜ) := isClosed_closure.isOpen_compl.preimage rcp.continuous
    obtain ⟨ρ, -, hρ⟩ := exists_nbInf_subset h3 (by change rcp ∞ ∈ (closure (Bas lam n m))ᶜ; rw [rcp_infty]; exact h0cl)
    refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ρ) |>.subset fun w hw => ?_
    rw [mem_closedBall_zero_iff]; by_contra h4
    have h5 : (w : Sph) ∈ rcp ⁻¹' Bas lam n m := hWB ▸ ⟨w, hw, rfl⟩
    exact hρ (coe_mem_nbInf.2 (not_le.1 h4)) (subset_closure h5)
  exact ⟨hWo, hWB, hWf, h0cl, hbd⟩

/-- A continuous extension of the coordinate to the closed disc gives `DiscCoord`. -/
theorem discCoord_of_ext' (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {f : ℂ → ℂ} (h1 : DifferentiableOn ℂ f (Metric.ball 0 1)) (h2 : InjOn f (Metric.ball 0 1)) (h0 : f 0 = 0)
    (himg : (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m)
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (rcp (f z)) = rcp (f (z ^ n)))
    (hlim : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1)) {F : ℂ → ℂ} (hF : ContinuousOn F (Metric.closedBall 0 1))
    (hFf : EqOn F f (Metric.ball 0 1)) : DiscCoord lam n m (fun z => rcp (F z)) := by
  have hN : n + m ≠ 0 := by omega
  obtain ⟨hWo, hWB, hWf, h0cl, hbd⟩ := disc_facts hlam hn hm h1 h2 h0 himg hconj
  set W := f '' Metric.ball 0 1 with hW
  have hΦc : ContinuousOn (fun z => rcp (F z : Sph)) (Metric.closedBall 0 1) :=
    rcp.continuous.comp_continuousOn (continuous_coe.comp_continuousOn hF)
  have hcl : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball 0 1) := by rw [closure_ball _ one_ne_zero]
  have hFW : F '' Metric.ball 0 1 = W := hFf.image_eq
  have hsph : F '' Metric.sphere 0 1 = frontier W := by
    apply subset_antisymm
    · rintro _ ⟨ζ, hζ, rfl⟩
      have hζc : ζ ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hζ
      rw [hWo.frontier_eq]
      have hcw := ((hF ζ hζc).mono Metric.ball_subset_closedBall).mem_closure_image (hcl hζc)
      rw [hFW] at hcw
      refine ⟨hcw, ?_⟩
      rintro ⟨z₀, hz₀, h3⟩
      -- points near `ζ` are mapped into the image of a small disc around `z₀`
      have hne : ζ ≠ z₀ := by rintro rfl; rw [mem_s] at hζ; rw [mem_b] at hz₀; linarith
      obtain ⟨A, A', hA, hA', hζA, hzA, hd⟩ := t2_separation hne
      have h4 : IsOpen (f '' (A' ∩ Metric.ball 0 1)) := open_image h1 h2 _ inter_subset_right (hA'.inter Metric.isOpen_ball)
      have h5 : ∀ᶠ z in 𝓝[Metric.ball 0 1] ζ, F z ∈ f '' (A' ∩ Metric.ball 0 1) :=
        ((hF ζ hζc).mono Metric.ball_subset_closedBall) (h4.mem_nhds (h3 ▸ ⟨z₀, ⟨hzA, hz₀⟩, rfl⟩))
      have : NeBot (𝓝[Metric.ball 0 1] ζ) := mem_closure_iff_nhdsWithin_neBot.1 (hcl hζc)
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := ((h5.and (mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hζA))).and self_mem_nhdsWithin).exists
      obtain ⟨z', ⟨hz'A, hz'b⟩, h6⟩ := hz1
      rw [hFf hz3] at h6
      exact Set.disjoint_left.1 hd hz2 (h2 hz'b hz3 h6 ▸ hz'A)
    · intro y hy
      rw [hWo.frontier_eq] at hy
      have h3 : closure W ⊆ F '' Metric.closedBall 0 1 :=
        closure_minimal (hFW ▸ image_mono Metric.ball_subset_closedBall) ((isCompact_closedBall _ _).image_of_continuousOn hF).isClosed
      obtain ⟨z, hz, rfl⟩ := h3 hy.1
      refine ⟨z, ?_, rfl⟩
      rw [mem_s]
      refine le_antisymm (mem_cb.1 hz) (not_lt.1 fun h => hy.2 (hFW ▸ ⟨z, mem_b.2 h, rfl⟩))
  refine ⟨hΦc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw h
    have := coe_injective (rcp.injective h)
    rw [hFf hz, hFf hw] at this; exact h2 hz hw this
  · rw [hFf (Metric.mem_ball_self one_pos), h0, rcp_zero]
  · rw [← himg]; exact image_congr fun z hz => by rw [hFf hz]
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact (hWf _).1 (hsph ▸ ⟨z, hz, rfl⟩)
    · intro hx
      have h4 : rcp x ≠ ∞ := fun h => by
        have : x = ((0 : ℂ) : Sph) := by rw [← rcp_rcp x, h, rcp_infty]
        exact h0cl (this ▸ frontier_subset_closure hx)
      induction hy : rcp x using OnePoint.rec with
      | infty => exact absurd hy h4
      | coe y =>
        have h5 : rcp (y : Sph) = x := by rw [← hy, rcp_rcp]
        have h6 : y ∈ F '' Metric.sphere 0 1 := hsph ▸ (hWf y).2 (h5 ▸ hx)
        obtain ⟨z, hz, rfl⟩ := h6
        exact ⟨z, hz, h5⟩
  · have hmap : MapsTo (fun z : ℂ => z ^ n) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz => by
      rw [mem_cb, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_cb.1 hz)
    refine (show EqOn (fun z => Rhat lam n m (rcp (F z))) (fun z => rcp (F (z ^ n))) (Metric.ball 0 1) from fun z hz => ?_).of_subset_closure
      ((Rhat_continuous hlam (by omega) hm).comp_continuousOn hΦc) (hΦc.comp (continuous_pow n).continuousOn hmap)
      Metric.ball_subset_closedBall hcl
    have hzn : z ^ n ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_b, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_b.1 hz) (by omega)
    change Rhat lam n m (rcp (F z)) = rcp (F (z ^ n))
    rw [hFf hz, hFf hzn, hconj z hz]
  · have hω := omega_pow_self hN
    have hω0 := omega_ne_zero (n + m)
    have hωn : ‖(omega (n + m))⁻¹‖ = 1 := by rw [norm_inv, norm_eq_one_of_pow_eq_one hω hN, inv_one]
    have hmap : MapsTo (fun z : ℂ => (omega (n + m))⁻¹ * z) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz => by
      rw [mem_cb, norm_mul, hωn, one_mul]; exact mem_cb.1 hz
    refine (show EqOn (fun z => rcp (F ((omega (n + m))⁻¹ * z))) (fun z => rot (omega (n + m)) (rcp (F z))) (Metric.ball 0 1) from
      fun z hz => ?_).of_subset_closure (hΦc.comp (continuous_const.mul continuous_id).continuousOn hmap)
      ((rot_continuous hω0).comp_continuousOn hΦc) Metric.ball_subset_closedBall hcl
    have hzn : (omega (n + m))⁻¹ * z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_b, norm_mul, hωn, one_mul]; exact mem_b.1 hz
    change rcp (F _) = rot _ (rcp (F z))
    rw [hFf hz, hFf hzn, coord_symm hn hm h1 h2 h0 hlim himg hconj hω z hz, rcp_mul (inv_ne_zero hω0), inv_inv]

theorem discCoord_of_ext (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {f : ℂ → ℂ} (h1 : DifferentiableOn ℂ f (Metric.ball 0 1)) (h2 : InjOn f (Metric.ball 0 1)) (h0 : f 0 = 0)
    (himg : (fun z => rcp (f z)) '' Metric.ball 0 1 = Bas lam n m)
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (rcp (f z)) = rcp (f (z ^ n)))
    (hlim : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1)) {F : ℂ → ℂ} (hF : ContinuousOn F (Metric.closedBall 0 1))
    (hFf : EqOn F f (Metric.ball 0 1)) : ∃ Φ, DiscCoord lam n m Φ :=
  ⟨_, discCoord_of_ext' hlam hn hm h1 h2 h0 himg hconj hlim hF hFf⟩

/-- **Lemmas 2.1(a) and 2.4** when no free critical point lies in `B` -/
theorem exists_discCoord_ext (hB : Boettcher) (hC : Caratheodory) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∉ Bas lam n m) (hL : LocallyConnectedSpace (frontier (Bas lam n m))) :
    ∃ f F : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1) ∧ EqOn F f (Metric.ball 0 1) ∧
      DiscCoord lam n m (fun z => rcp (F z)) := by
  obtain ⟨f, h1, h2, h0, hlim, himg, hconj⟩ := boettcher_disc' hB hlam hn hm hG
  obtain ⟨hWo, hWB, hWf, h0cl, hbd⟩ := disc_facts hlam hn hm h1 h2 h0 himg hconj
  set W := f '' Metric.ball 0 1 with hW
  have hLW : LocallyConnectedSpace (frontier W) := by
    let e : frontier W → frontier (Bas lam n m) := fun z => ⟨rcp (z : ℂ), (hWf z).1 z.2⟩
    have he : IsEmbedding e := by
      have h3 : IsEmbedding fun z : frontier W => rcp ((z : ℂ) : Sph) :=
        rcp.isEmbedding.comp (isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal)
      exact h3.codRestrict _ _
    have hs : Surjective e := by
      rintro ⟨x, hx⟩
      have h4 : rcp x ≠ ∞ := fun h => by
        have : x = ((0 : ℂ) : Sph) := by rw [← rcp_rcp x, h, rcp_infty]
        exact h0cl (this ▸ frontier_subset_closure hx)
      induction hy : rcp x using OnePoint.rec with
      | infty => exact absurd hy h4
      | coe y => 
        have h5 : rcp (y : Sph) = x := by rw [← hy, rcp_rcp]
        exact ⟨⟨y, (hWf y).2 (h5 ▸ hx)⟩, Subtype.ext h5⟩
    exact (⟨he, by rw [hs.range_eq]; exact isOpen_univ⟩ : IsOpenEmbedding e).locallyConnectedSpace
  obtain ⟨F, hF, hFf⟩ := hC f h1 h2 hbd hLW
  exact ⟨f, F, h1, hlim, hFf, discCoord_of_ext' hlam hn hm h1 h2 h0 himg hconj hlim hF hFf⟩

/-- **Lemmas 2.1(a) and 2.4** -/
theorem exists_discCoord (hB : Boettcher) (hC : Caratheodory) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (hL : LocallyConnectedSpace (frontier (Bas lam n m))) :
    ∃ Φ, DiscCoord lam n m Φ := by
  obtain ⟨f, F, -, -, -, h⟩ := exists_discCoord_ext hB hC hlam hn hm (fun c hc => notMem_Bas_of_frontier hlam hn hm (hG c hc)) hL
  exact ⟨_, h⟩

end Gasket
