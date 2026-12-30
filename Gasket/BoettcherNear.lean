import Gasket.Continuation
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Böttcher's theorem near `∞`

In the coordinate `ζ = log w` the inverse of the Böttcher coordinate is `g(ζ) = exp(ζ + E(ζ))` with a small function `E`. With
`P/Q = zⁿ exp(Λ(log z))` near `∞`, the equation `P(g(ζ))/Q(g(ζ)) = g(nζ)` becomes `E(nζ) = n E(ζ) + Λ(ζ + E(ζ))`. It is solved by iteration.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

/-- a bounded holomorphic function in a half-plane is a contraction further inside -/
theorem contr_RH {r M d : ℝ} (hd : 0 < d) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (RH r)) (hM : ∀ z ∈ RH r, ‖f z‖ ≤ M) {a b : ℂ}
    (ha : a ∈ RH (r + d)) (hb : b ∈ RH (r + d)) : ‖f a - f b‖ ≤ M / d * ‖a - b‖ := by
  have hsub : ∀ z ∈ RH (r + d), closedBall z d ⊆ RH r := by
    intro z hz w hw
    rw [mem_closedBall, dist_eq] at hw
    have := (abs_le.1 ((abs_re_le_norm (w - z)).trans hw)).1
    rw [mem_RH] at hz ⊢; rw [sub_re] at this; linarith
  refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := f) (s := RH (r + d)) ?_ ?_ (convex_RH _) hb ha
  · intro z hz
    exact (hf z (hsub z hz (mem_closedBall_self hd.le))).differentiableAt ((isOpen_RH r).mem_nhds (hsub z hz (mem_closedBall_self hd.le)))
  · intro z hz
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hd (DifferentiableOn.diffContOnCl ?_) fun w hw => hM _ (hsub z hz (sphere_subset_closedBall hw))
    rw [closure_ball _ hd.ne']; exact hf.mono (hsub z hz)

/-- the function `Λ` -/
theorem exists_Lam (D : RatData P Q n) : ∃ (R C : ℝ) (Λ : ℂ → ℂ), 0 < R ∧ 0 ≤ C ∧ DifferentiableOn ℂ Λ (RH R) ∧ (∀ z ∈ RH R, ‖Λ z‖ ≤ 1 / 2) ∧
    (∀ z ∈ RH R, ‖Λ z‖ ≤ C * Real.exp (-z.re)) ∧ (∀ z (k : ℤ), Λ (z + k * (2 * Real.pi * I)) = Λ z) ∧
    ∀ z ∈ RH R, Q.eval (exp z) ≠ 0 ∧ P.eval (exp z) = Q.eval (exp z) * exp (n * z + Λ z) := by
  obtain ⟨K, C, hK, hC, h⟩ := D.near_infty
  set u : ℂ → ℂ := fun z => P.eval (exp z) / (Q.eval (exp z) * exp z ^ n) with hu
  obtain ⟨R, hR0, hR1, hR2⟩ : ∃ R : ℝ, 0 < R ∧ K ≤ Real.exp R ∧ C * Real.exp (-R) ≤ 1 / 4 := by
    refine ⟨max 1 (max K (4 * C)), lt_max_of_lt_left one_pos, ?_, ?_⟩
    · have := Real.add_one_le_exp (max 1 (max K (4 * C)))
      linarith [(le_max_left K (4 * C)).trans (le_max_right 1 _)]
    · have h1 := Real.add_one_le_exp (max 1 (max K (4 * C)))
      have h2 := (le_max_right K (4 * C)).trans (le_max_right 1 _)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hsmall : ∀ z ∈ RH R, Q.eval (exp z) ≠ 0 ∧ ‖u z - 1‖ ≤ C * Real.exp (-z.re) ∧ ‖u z - 1‖ ≤ 1 / 4 := by
    intro z hz
    have h1 : K ≤ ‖exp z‖ := by rw [norm_exp]; exact hR1.trans (Real.exp_le_exp.2 (le_of_lt hz))
    obtain ⟨h2, h3⟩ := h _ h1
    have h4 : ‖u z - 1‖ ≤ C * Real.exp (-z.re) := by rw [Real.exp_neg, ← div_eq_mul_inv, ← norm_exp]; exact h3
    refine ⟨h2, h4, h4.trans (le_trans ?_ hR2)⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [mem_RH] at hz; linarith)) hC
  have hslit : ∀ z ∈ RH R, u z ∈ slitPlane := by
    intro z hz
    apply Complex.mem_slitPlane_of_norm_lt_one (z := u z - 1) (by linarith [(hsmall z hz).2.2]) |> fun h => by simpa using h
  have hlog : ∀ z ∈ RH R, ‖log (u z)‖ ≤ 3 / 2 * ‖u z - 1‖ := by
    intro z hz
    have := Complex.norm_log_one_add_half_le_self (z := u z - 1) (by linarith [(hsmall z hz).2.2])
    rwa [add_sub_cancel] at this
  refine ⟨R, 3 / 2 * C, fun z => log (u z), hR0, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 : DifferentiableAt ℂ u z := by
      refine DifferentiableAt.div ?_ ?_ (mul_ne_zero (hsmall z hz).1 (pow_ne_zero _ (exp_ne_zero _)))
      · exact P.differentiableAt.comp z differentiableAt_exp
      · exact (Q.differentiableAt.comp z differentiableAt_exp).mul (differentiableAt_exp.pow n)
    exact (h1.clog (hslit z hz)).differentiableWithinAt
  · intro z hz; linarith [hlog z hz, (hsmall z hz).2.2]
  · intro z hz; linarith [hlog z hz, (hsmall z hz).2.1]
  · intro z k
    have : exp (z + k * (2 * Real.pi * I)) = exp z := by rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    simp only [hu, this]
  · intro z hz
    refine ⟨(hsmall z hz).1, ?_⟩
    have h1 := (hsmall z hz).1
    have h2 := exp_ne_zero z
    rw [exp_add, exp_log (slitPlane_ne_zero (hslit z hz)), hu, exp_nat_mul]
    field_simp

/-- **Böttcher's functional equation near `∞`**, in the coordinate `log` -/
theorem exists_E (D : RatData P Q n) : ∃ (R : ℝ) (E : ℂ → ℂ), 0 < R ∧ DifferentiableOn ℂ E (RH R) ∧ (∀ z ∈ RH R, ‖E z‖ ≤ 1) ∧
    (∀ z (k : ℤ), E (z + k * (2 * Real.pi * I)) = E z) ∧ (∀ ε > 0, ∃ T, R ≤ T ∧ ∀ z ∈ RH T, ‖E z‖ ≤ ε) ∧
    ∀ z ∈ RH R, P.eval (exp (z + E z)) = exp (n * z + E (n * z)) * Q.eval (exp (z + E z)) := by
  obtain ⟨R, C, Λ, hR, hC, hd, hb, hdec, hper, heq⟩ := exists_Lam D
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast D.hn
  have hn0 : (n : ℂ) ≠ 0 := by have := D.hn; exact_mod_cast (by omega : n ≠ 0)
  have hnn : ‖(n : ℂ)‖ = n := by simp
  set E : ℕ → ℂ → ℂ := fun k => Nat.rec (fun _ => 0) (fun _ f z => (f (n * z) - Λ (z + f z)) / n) k with hE
  have E0 : ∀ z, E 0 z = 0 := fun z => rfl
  have ES : ∀ k z, E (k + 1) z = (E k (n * z) - Λ (z + E k z)) / n := fun k z => rfl
  have hmul : ∀ z ∈ RH (R + 2), (n : ℂ) * z ∈ RH (R + 2) := by
    intro z hz
    rw [mem_RH] at hz ⊢
    rw [show ((n : ℂ) * z).re = n * z.re by simp]; nlinarith
  have hsh : ∀ z ∈ RH (R + 2), ∀ w : ℂ, ‖w‖ ≤ 1 → z + w ∈ RH (R + 1) := by
    intro z hz w hw
    have := (abs_le.1 ((abs_re_le_norm w).trans hw)).1
    rw [mem_RH] at hz ⊢; rw [add_re]; linarith
  have hdiv : ∀ a b x y : ℝ, a ≤ x → b ≤ y → 0 ≤ x + y → (a + b) / n ≤ (x + y) / 2 := by
    intro a b x y h1 h2 h3
    calc (a + b) / n ≤ (x + y) / n := by gcongr
      _ ≤ (x + y) / 2 := by gcongr
  have hEb : ∀ k, ∀ z ∈ RH (R + 2), ‖E k z‖ ≤ 1 := by
    intro k
    induction k with
    | zero => intro z _; rw [E0]; simp
    | succ k ih =>
      intro z hz
      rw [ES, norm_div, hnn]
      have h1 := hb _ (RH_subset (by linarith) (hsh z hz _ (ih z hz)))
      calc _ ≤ (‖E k (n * z)‖ + ‖Λ (z + E k z)‖) / n := by gcongr; exact norm_sub_le _ _
        _ ≤ (1 + 1 / 2) / 2 := hdiv _ _ _ _ (ih _ (hmul z hz)) h1 (by norm_num)
        _ ≤ 1 := by norm_num
  have hEd : ∀ k, DifferentiableOn ℂ (E k) (RH (R + 2)) := by
    intro k
    induction k with
    | zero => exact differentiableOn_const 0
    | succ k ih =>
      have h1 : DifferentiableOn ℂ (fun z => E k (n * z)) (RH (R + 2)) := ih.comp (by fun_prop) hmul
      have h2 : DifferentiableOn ℂ (fun z => Λ (z + E k z)) (RH (R + 2)) :=
        hd.comp (differentiableOn_id.add ih) fun z hz => RH_subset (by linarith) (hsh z hz _ (hEb k z hz))
      exact (h1.sub h2).div_const _
  have hEp : ∀ k z (j : ℤ), E k (z + j * (2 * Real.pi * I)) = E k z := by
    intro k
    induction k with
    | zero => intro z j; rfl
    | succ k ih =>
      intro z j
      have h1 : (n : ℂ) * (z + j * (2 * Real.pi * I)) = n * z + ((n * j : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
      have h2 : z + j * (2 * Real.pi * I) + E k z = z + E k z + j * (2 * Real.pi * I) := by ring
      rw [ES, ES, h1, ih, ih, h2, hper]
  have hdiff : ∀ k, ∀ z ∈ RH (R + 2), dist (E k z) (E (k + 1) z) ≤ 1 * (3 / 4) ^ k := by
    intro k
    induction k with
    | zero => intro z hz; rw [E0, dist_zero_left]; simpa using hEb 1 z hz
    | succ k ih =>
      intro z hz
      have h1 : E (k + 1) z - E (k + 1 + 1) z = ((E k (n * z) - E (k + 1) (n * z)) - (Λ (z + E k z) - Λ (z + E (k + 1) z))) / n := by
        rw [ES (k + 1), ES k]; ring
      have h2 : ‖Λ (z + E k z) - Λ (z + E (k + 1) z)‖ ≤ 1 / 2 * (1 * (3 / 4) ^ k) := by
        have := contr_RH one_pos hd hb (hsh z hz _ (hEb k z hz)) (hsh z hz _ (hEb (k + 1) z hz))
        rw [add_sub_add_left_eq_sub, div_one, ← dist_eq_norm (E k z)] at this
        linarith [ih z hz]
      have h3 := ih _ (hmul z hz)
      rw [dist_eq_norm] at h3
      rw [dist_eq_norm, h1, norm_div, hnn]
      have h4 : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
      calc _ ≤ (‖E k (n * z) - E (k + 1) (n * z)‖ + ‖Λ (z + E k z) - Λ (z + E (k + 1) z)‖) / n := by gcongr; exact norm_sub_le _ _
        _ ≤ (1 * (3 / 4) ^ k + 1 / 2 * (1 * (3 / 4) ^ k)) / 2 := hdiv _ _ _ _ h3 h2 (by positivity)
        _ = 1 * (3 / 4) ^ (k + 1) := by rw [pow_succ]; ring
  have hlim : ∀ z, ∃ a, z ∈ RH (R + 2) → Tendsto (fun k => E k z) atTop (𝓝 a) := by
    intro z
    by_cases hz : z ∈ RH (R + 2)
    · obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (3 / 4) 1 (by norm_num) fun k => hdiff k z hz)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hz⟩
  -- the limit is defined everywhere, in such a way that it is periodic
  choose a₀ ha₀ using hlim
  classical
  set F : ℂ → ℂ := fun z => limUnder atTop fun k => E k z with hF
  have hlimF : ∀ z ∈ RH (R + 2), Tendsto (fun k => E k z) atTop (𝓝 (F z)) := fun z hz => by
    have h1 : F z = a₀ z := (ha₀ z hz).limUnder_eq
    rw [h1]; exact ha₀ z hz
  have hunif : TendstoUniformlyOn E F atTop (RH (R + 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun k : ℕ => 1 * (3 / 4 : ℝ) ^ k / (1 - 3 / 4)) atTop (𝓝 (1 * 0 / (1 - 3 / 4))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 1).div_const _
    rw [mul_zero, zero_div] at h1
    filter_upwards [h1.eventually_lt_const hε] with k hk z hz
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto (3 / 4) 1 (by norm_num) (fun k => hdiff k z hz) (hlimF z hz) k).trans_lt hk
  have hFd : DifferentiableOn ℂ F (RH (R + 2)) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hEd) (isOpen_RH _)
  have hFb : ∀ z ∈ RH (R + 2), ‖F z‖ ≤ 1 := fun z hz => le_of_tendsto (hlimF z hz).norm (Eventually.of_forall fun k => hEb k z hz)
  have hFe : ∀ z ∈ RH (R + 2), F z = (F (n * z) - Λ (z + F z)) / n := by
    intro z hz
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlimF z hz)) ?_
    have hc : ContinuousAt Λ (z + F z) :=
      ((hd _ (RH_subset (by linarith) (hsh z hz _ (hFb z hz)))).differentiableAt
        ((isOpen_RH R).mem_nhds (RH_subset (by linarith) (hsh z hz _ (hFb z hz))))).continuousAt
    exact ((hlimF _ (hmul z hz)).sub (hc.tendsto.comp (tendsto_const_nhds.add (hlimF z hz)))).div_const _
  refine ⟨R + 2, F, by linarith, hFd, hFb, fun z k => ?_, ?_, ?_⟩
  · simp only [hF, hEp]
  · intro ε hε
    obtain ⟨T, hT1, hT2⟩ : ∃ T : ℝ, R + 2 ≤ T ∧ ∀ z ∈ RH T, ‖Λ (z + F z)‖ ≤ ε / 2 := by
      refine ⟨max (R + 2) (1 + 2 * C / ε), le_max_left _ _, fun z hz => ?_⟩
      have hz1 : z ∈ RH (R + 2) := RH_subset (le_max_left _ _) hz
      have hz2 : 1 + 2 * C / ε < z.re := lt_of_le_of_lt (le_max_right _ _) hz
      have h1 := hdec _ (RH_subset (by linarith) (hsh z hz1 _ (hFb z hz1)))
      have h2 : z.re - 1 ≤ (z + F z).re := by
        have := (abs_le.1 ((abs_re_le_norm (F z)).trans (hFb z hz1))).1
        rw [add_re]; linarith
      have h3 : 2 * C / ε ≤ Real.exp (z + F z).re := by linarith [Real.add_one_le_exp (z + F z).re]
      refine h1.trans ?_
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ hε] at h3; linarith
    have hT3 : ∀ z ∈ RH T, (n : ℂ) * z ∈ RH T := by
      intro z hz
      rw [mem_RH] at hz ⊢
      rw [show ((n : ℂ) * z).re = n * z.re by simp]; nlinarith
    have key : ∀ j : ℕ, ∀ z ∈ RH T, ‖F z‖ ≤ (1 / 2) ^ j + ε / 2 := by
      intro j
      induction j with
      | zero => intro z hz; have := hFb z (RH_subset hT1 hz); rw [pow_zero]; linarith
      | succ j ih =>
        intro z hz
        rw [hFe z (RH_subset hT1 hz), norm_div, hnn]
        have h4 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
        calc _ ≤ (‖F (n * z)‖ + ‖Λ (z + F z)‖) / n := by gcongr; exact norm_sub_le _ _
          _ ≤ (((1 / 2) ^ j + ε / 2) + ε / 2) / 2 := hdiv _ _ _ _ (ih _ (hT3 z hz)) (hT2 z hz) (by positivity)
          _ = (1 / 2) ^ (j + 1) + ε / 2 := by rw [pow_succ]; ring
    refine ⟨T, hT1, fun z hz => ?_⟩
    have h1 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j + ε / 2) atTop (𝓝 (0 + ε / 2)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).add_const _
    have := ge_of_tendsto h1 (Eventually.of_forall fun j => key j z hz)
    linarith
  · intro z hz
    obtain ⟨h1, h2⟩ := heq _ (RH_subset (by linarith) (hsh z hz _ (hFb z hz)))
    rw [h2, mul_comm]
    congr 2
    have := hFe z hz
    rw [eq_div_iff hn0] at this
    linear_combination this

end Gasket
