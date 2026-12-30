import Gasket.Textbook

/-!
# The rational map `P/Q` near `∞`

General facts about `ratMap P Q` for monic coprime polynomials with `deg P = deg Q + n`, `n ≥ 2`: it is continuous on the sphere,
`P(z)/Q(z) = zⁿ (1 + O(1/z))` at `∞`, and the basin of `∞` is open.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

/-- the hypotheses on `P/Q` which are common to the theorems of `Textbook` -/
structure RatData (P Q : ℂ[X]) (n : ℕ) : Prop where
  hn : 2 ≤ n
  hP : P.Monic
  hQ : Q.Monic
  hco : IsCoprime P Q
  hdeg : P.natDegree = Q.natDegree + n

variable {P Q : ℂ[X]} {n : ℕ}

theorem ratMap_infty : ratMap P Q ∞ = ∞ := rfl

theorem ratMap_coe {z : ℂ} (h : Q.eval z ≠ 0) : ratMap P Q (z : Sph) = ((P.eval z / Q.eval z : ℂ) : Sph) := if_neg h

theorem ratMap_pole {z : ℂ} (h : Q.eval z = 0) : ratMap P Q (z : Sph) = ∞ := if_pos h

theorem ratMap_ne_infty {z : ℂ} (h : ratMap P Q (z : Sph) ≠ ∞) : Q.eval z ≠ 0 := fun h0 => h (ratMap_pole h0)

theorem ratMap_iter_infty (k : ℕ) : (ratMap P Q)^[k] ∞ = ∞ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, ratMap_infty]

theorem ratMap_eq_coe {z t : ℂ} : ratMap P Q (z : Sph) = (t : Sph) ↔ Q.eval z ≠ 0 ∧ P.eval z = t * Q.eval z := by
  constructor
  · intro h
    have h0 : Q.eval z ≠ 0 := ratMap_ne_infty (h ▸ coe_ne_infty t)
    rw [ratMap_coe h0] at h
    exact ⟨h0, (div_eq_iff h0).1 (coe_injective h)⟩
  · rintro ⟨h0, h⟩
    rw [ratMap_coe h0, (div_eq_iff h0).2 h]

/-- a polynomial of degree at most `k` is `O(z^k)` -/
theorem poly_bound (p : ℂ[X]) {k : ℕ} (hk : p.natDegree ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖p.eval z‖ ≤ C * ‖z‖ ^ k := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z hz => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz ?_) (norm_nonneg _)
  rw [Finset.mem_range] at hi; omega

/-- a polynomial of degree less than `k` is `O(z^k / z)` -/
theorem poly_bound_lt (p : ℂ[X]) {k : ℕ} (hk : p.degree < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ * ‖p.eval z‖ ≤ C * ‖z‖ ^ k := by
  by_cases h0 : p = 0
  · exact ⟨0, le_rfl, fun z _ => by simp [h0]⟩
  have h1 : p.natDegree < k := (natDegree_lt_iff_degree_lt h0).2 hk
  obtain ⟨C, hC, h⟩ := poly_bound p (k := k - 1) (by omega)
  refine ⟨C, hC, fun z hz => ?_⟩
  calc ‖z‖ * ‖p.eval z‖ ≤ ‖z‖ * (C * ‖z‖ ^ (k - 1)) := mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)
    _ = C * ‖z‖ ^ (k - 1 + 1) := by ring
    _ = C * ‖z‖ ^ k := by rw [Nat.sub_add_cancel (by omega)]

/-- a monic polynomial has no zeros near `∞`, and `|Q(z)| ≥ |z|^e/2` there -/
theorem monic_lower (hQ : Q.Monic) : ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, K ≤ ‖z‖ → ‖z‖ ^ Q.natDegree / 2 ≤ ‖Q.eval z‖ := by
  have hd : (Q - X ^ Q.natDegree).degree < ((Q.natDegree : ℕ) : WithBot ℕ) := by
    have := degree_sub_lt_left (p := Q) (q := X ^ Q.natDegree) (by rw [degree_X_pow, degree_eq_natDegree hQ.ne_zero]) hQ.ne_zero
      (by rw [hQ.leadingCoeff, (monic_X_pow _).leadingCoeff])
    rwa [degree_eq_natDegree hQ.ne_zero] at this
  obtain ⟨C, hC, h⟩ := poly_bound_lt _ hd
  refine ⟨2 * C + 1, by linarith, fun z hz => ?_⟩
  have h1 : 1 ≤ ‖z‖ := by linarith
  have h2 := h z h1
  rw [eval_sub, eval_pow, eval_X] at h2
  have h3 : ‖z ^ Q.natDegree‖ - ‖Q.eval z - z ^ Q.natDegree‖ ≤ ‖Q.eval z‖ := by
    have := norm_sub_norm_le (z ^ Q.natDegree) (-(Q.eval z - z ^ Q.natDegree))
    rw [norm_neg, sub_neg_eq_add, add_sub_cancel] at this; exact this
  rw [norm_pow] at h3
  have h4 : ‖Q.eval z - z ^ Q.natDegree‖ ≤ ‖z‖ ^ Q.natDegree / 2 := by
    have h5 : 0 ≤ ‖z‖ ^ Q.natDegree := by positivity
    have h6 : 2 * C * ‖Q.eval z - z ^ Q.natDegree‖ ≤ ‖z‖ * ‖Q.eval z - z ^ Q.natDegree‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    by_cases hC0 : C = 0
    · subst hC0
      have : ‖Q.eval z - z ^ Q.natDegree‖ ≤ ‖z‖ * ‖Q.eval z - z ^ Q.natDegree‖ := le_mul_of_one_le_left (norm_nonneg _) h1
      linarith
    · have hC' : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have : C * (2 * ‖Q.eval z - z ^ Q.natDegree‖) ≤ C * ‖z‖ ^ Q.natDegree := by linarith
      have := le_of_mul_le_mul_left this hC'
      linarith
  linarith

namespace RatData

variable (D : RatData P Q n)
include D

/-- **`P(z)/Q(z) = zⁿ (1 + O(1/z))`** -/
theorem near_infty : ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧ ∀ z : ℂ, K ≤ ‖z‖ → Q.eval z ≠ 0 ∧ ‖P.eval z / (Q.eval z * z ^ n) - 1‖ ≤ C / ‖z‖ := by
  have hmon : (Q * X ^ n).Monic := D.hQ.mul (monic_X_pow n)
  have hdeg : (Q * X ^ n).natDegree = P.natDegree := by rw [D.hQ.natDegree_mul (monic_X_pow n), natDegree_X_pow, D.hdeg]
  have hd : (P - Q * X ^ n).degree < ((P.natDegree : ℕ) : WithBot ℕ) := by
    have := degree_sub_lt_left (p := P) (q := Q * X ^ n)
      (by rw [degree_eq_natDegree D.hP.ne_zero, degree_eq_natDegree hmon.ne_zero, hdeg]) D.hP.ne_zero
      (by rw [D.hP.leadingCoeff, hmon.leadingCoeff])
    rwa [degree_eq_natDegree D.hP.ne_zero] at this
  obtain ⟨C, hC, h⟩ := poly_bound_lt _ hd
  obtain ⟨K, hK, hl⟩ := monic_lower D.hQ
  refine ⟨K, 2 * C, hK, by linarith, fun z hz => ?_⟩
  have h1 : 1 ≤ ‖z‖ := hK.trans hz
  have hz0 : 0 < ‖z‖ := by linarith
  have h2 := h z h1
  have h3 := hl z hz
  have h4 : 0 < ‖Q.eval z‖ := lt_of_lt_of_le (by positivity) h3
  have h5 : Q.eval z ≠ 0 := norm_pos_iff.1 h4
  have h6 : z ≠ 0 := norm_pos_iff.1 hz0
  refine ⟨h5, ?_⟩
  have h7 : P.eval z / (Q.eval z * z ^ n) - 1 = (P - Q * X ^ n).eval z / (Q.eval z * z ^ n) := by
    rw [eval_sub, eval_mul, eval_pow, eval_X]; field_simp
  rw [h7, norm_div, norm_mul, norm_pow, div_le_div_iff₀ (by positivity) hz0]
  calc ‖(P - Q * X ^ n).eval z‖ * ‖z‖ = ‖z‖ * ‖(P - Q * X ^ n).eval z‖ := mul_comm _ _
    _ ≤ C * ‖z‖ ^ P.natDegree := h2
    _ = 2 * C * (‖z‖ ^ Q.natDegree / 2 * ‖z‖ ^ n) := by rw [D.hdeg, pow_add]; ring
    _ ≤ 2 * C * (‖Q.eval z‖ * ‖z‖ ^ n) := by gcongr

/-- escape: near `∞` the absolute value is at least doubled -/
theorem escape : ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, K ≤ ‖z‖ → Q.eval z ≠ 0 ∧ 2 * ‖z‖ ≤ ‖P.eval z / Q.eval z‖ := by
  obtain ⟨K, C, hK, hC, h⟩ := D.near_infty
  refine ⟨max K (max (2 * C) 4), hK.trans (le_max_left _ _), fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := h z ((le_max_left _ _).trans hz)
  have h3 : 2 * C ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have h4 : 4 ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨h1, ?_⟩
  have h5 : C / ‖z‖ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have h6 : 1 / 2 ≤ ‖P.eval z / (Q.eval z * z ^ n)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (P.eval z / (Q.eval z * z ^ n))
    rw [norm_one, norm_sub_rev] at this; linarith
  have h7 : P.eval z / Q.eval z = P.eval z / (Q.eval z * z ^ n) * z ^ n := by field_simp
  rw [h7, norm_mul, norm_pow]
  have h8 : ‖z‖ ^ 2 ≤ ‖z‖ ^ n := pow_le_pow_right₀ (by linarith) D.hn
  nlinarith

/-- the solutions `z` of `P(z) = t Q(z)` are bounded if `t` is -/
theorem root_bound (M : ℝ) : ∃ B : ℝ, ∀ z t : ℂ, ‖t‖ ≤ M → P.eval z = t * Q.eval z → ‖z‖ ≤ B := by
  obtain ⟨K, hK, h⟩ := D.escape
  refine ⟨max K M, fun z t ht hz => ?_⟩
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  obtain ⟨h1, h2⟩ := h z hcon.1.le
  rw [(div_eq_iff h1).2 hz] at h2
  linarith [hcon.2]

/-- a solution of `P(z) = t Q(z)` is not a pole -/
theorem Q_ne_zero {z t : ℂ} (h : P.eval z = t * Q.eval z) : Q.eval z ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := D.hco
  have := congrArg (Polynomial.eval z) hab
  rw [eval_add, eval_mul, eval_mul, h, h0, eval_one] at this
  simp at this

theorem ratMap_continuous : Continuous (ratMap P Q) := by
  rw [continuous_iff_continuousAt]
  -- the neighbourhoods of `∞`
  have hinf : ∀ {l : Filter ℂ} {f : ℂ → Sph}, (∀ ρ : ℝ, 0 < ρ → ∀ᶠ z in l, f z ∈ nbInf ρ) → Tendsto f l (𝓝 ∞) := by
    intro l f h
    rw [tendsto_nhds]
    intro U hU hmem
    obtain ⟨ρ, hρ, hs⟩ := exists_nbInf_subset hU hmem
    filter_upwards [h ρ hρ] with z hz using hs hz
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [continuousAt_infty', ratMap_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine hinf fun ρ hρ => ?_
    obtain ⟨K, hK, h⟩ := D.escape
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop (max K ρ)] with z hz
    obtain ⟨h1, h2⟩ := h z ((le_max_left _ _).trans hz)
    simp only [comp_apply]
    rw [ratMap_coe h1, coe_mem_nbInf]
    have := (le_max_right K ρ).trans hz
    linarith
  | coe z =>
    rw [continuousAt_coe]
    by_cases hz : Q.eval z = 0
    · rw [ContinuousAt, comp_apply, ratMap_pole hz]
      refine hinf fun ρ hρ => ?_
      have hPz : P.eval z ≠ 0 := by
        intro h0
        exact D.Q_ne_zero (z := z) (t := 0) (by rw [h0, zero_mul]) hz
      have h1 : ∀ᶠ w in 𝓝 z, ρ * ‖Q.eval w‖ < ‖P.eval w‖ := by
        refine (continuous_const.mul Q.continuous.norm).continuousAt.eventually_lt P.continuous.norm.continuousAt ?_
        change ρ * ‖Q.eval z‖ < ‖P.eval z‖
        rw [hz, norm_zero, mul_zero]; exact norm_pos_iff.2 hPz
      filter_upwards [h1] with w hw
      simp only [comp_apply]
      by_cases hw0 : Q.eval w = 0
      · rw [ratMap_pole hw0]; exact infty_mem_nbInf ρ
      · rw [ratMap_coe hw0, coe_mem_nbInf, norm_div, lt_div_iff₀ (norm_pos_iff.2 hw0)]; exact hw
    · have h1 : ContinuousAt (fun w : ℂ => ((P.eval w / Q.eval w : ℂ) : Sph)) z :=
        continuous_coe.continuousAt.comp (P.continuous.continuousAt.div Q.continuous.continuousAt hz)
      refine h1.congr ?_
      filter_upwards [Q.continuous.continuousAt.eventually_ne hz] with w hw
      exact (ratMap_coe hw).symm

end RatData

/-- the basin of `∞` -/
def ratBasin (P Q : ℂ[X]) : Set Sph := {x | Tendsto (fun k => (ratMap P Q)^[k] x) atTop (𝓝 ∞)}

theorem infty_mem_ratBasin : ∞ ∈ ratBasin P Q := by
  change Tendsto _ _ _
  simp only [ratMap_iter_infty]; exact tendsto_const_nhds

theorem ratMap_mem_ratBasin (x : Sph) : ratMap P Q x ∈ ratBasin P Q ↔ x ∈ ratBasin P Q := by
  change Tendsto (fun k => (ratMap P Q)^[k] (ratMap P Q x)) atTop (𝓝 ∞) ↔ Tendsto _ _ _
  simp only [← iterate_succ_apply]
  exact tendsto_add_atTop_iff_nat (f := fun k => (ratMap P Q)^[k] x) 1

theorem ratMap_iter_mem_ratBasin (k : ℕ) (x : Sph) : (ratMap P Q)^[k] x ∈ ratBasin P Q ↔ x ∈ ratBasin P Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ratMap_mem_ratBasin, ih]

/-- a neighbourhood of `∞` which is mapped into itself, on which the orbits escape -/
theorem RatData.exists_trap (D : RatData P Q n) : ∃ K : ℝ, 1 ≤ K ∧ nbInf K ⊆ ratBasin P Q ∧ (∀ x ∈ nbInf K, ratMap P Q x ∈ nbInf K) := by
  obtain ⟨K, hK, h⟩ := D.escape
  have hstep : ∀ z : ℂ, K < ‖z‖ → ∃ w : ℂ, ratMap P Q (z : Sph) = (w : Sph) ∧ 2 * ‖z‖ ≤ ‖w‖ := by
    intro z hz
    obtain ⟨h1, h2⟩ := h z hz.le
    exact ⟨_, ratMap_coe h1, h2⟩
  refine ⟨K, hK, ?_, ?_⟩
  · intro x hx
    induction x using OnePoint.rec with
    | infty => exact infty_mem_ratBasin
    | coe z =>
      have hz := coe_mem_nbInf.1 hx
      have key : ∀ k : ℕ, ∃ w : ℂ, (ratMap P Q)^[k] (z : Sph) = (w : Sph) ∧ K < ‖w‖ ∧ (k : ℝ) ≤ ‖w‖ := by
        intro k
        induction k with
        | zero => exact ⟨z, rfl, hz, by simp⟩
        | succ k ih =>
          obtain ⟨w, h1, h2, h3⟩ := ih
          obtain ⟨w', h4, h5⟩ := hstep w h2
          exact ⟨w', by rw [iterate_succ_apply', h1, h4], by linarith, by push_cast; linarith⟩
      choose w hw1 hw2 hw3 using key
      change Tendsto _ _ _
      simp only [hw1]
      refine tendsto_coe_cobounded.comp ?_
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono hw3 tendsto_natCast_atTop_atTop
  · intro x hx
    induction x using OnePoint.rec with
    | infty => exact infty_mem_nbInf K
    | coe z =>
      have hz := coe_mem_nbInf.1 hx
      obtain ⟨w', h4, h5⟩ := hstep z hz
      rw [h4, coe_mem_nbInf]; linarith

theorem RatData.isOpen_ratBasin (D : RatData P Q n) : IsOpen (ratBasin P Q) := by
  obtain ⟨K, -, hK, -⟩ := D.exists_trap
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx' : Tendsto (fun k => (ratMap P Q)^[k] x) atTop (𝓝 ∞) := hx
  obtain ⟨k, hk⟩ := (hx'.eventually ((isOpen_nbInf K).mem_nhds (infty_mem_nbInf _))).exists
  refine mem_of_superset (((isOpen_nbInf _).preimage (D.ratMap_continuous.iterate k)).mem_nhds hk) fun y hy => ?_
  exact (ratMap_iter_mem_ratBasin k y).1 (hK hy)

end Gasket
