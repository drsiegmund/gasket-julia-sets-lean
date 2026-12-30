import Gasket.InverseBranch
import Gasket.PathDisc

/-!
# Postcritically finite maps have no indifferent cycles

`noIndifferent : NoIndifferent`. Let `z` be a periodic point with multiplier `m`, `0 < |m| ≤ 1`. In a disc which contains `z`, a point of the basin of `∞`, and
no point of the critical orbits except possibly `z`, all inverse branches along the cycle exist. Their derivatives at `z` do not tend to `0`; this contradicts
`shrink_seq`. The proof also excludes attracting cycles, and it needs neither the linearisation nor the theory of parabolic points.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

theorem wron_ne_zero (D : RatData P Q n) : wron P Q ≠ 0 := by
  intro h
  have h1 : derivative P * Q = P * derivative Q := sub_eq_zero.1 h
  have h2 : P ∣ derivative P := D.hco.dvd_of_dvd_mul_right ⟨_, h1⟩
  have hn := D.hn
  have hd := D.hdeg
  have h3 : derivative P = 0 := by
    by_contra h0
    have h4 := natDegree_le_of_dvd h2 h0
    have h5 := natDegree_derivative_lt (p := P) (by omega)
    omega
  have h6 := natDegree_eq_zero_of_derivative_eq_zero h3
  omega

/-- the critical orbits -/
def critOrbits (P Q : ℂ[X]) : Set Sph := {y | ∃ c ∈ critSet P Q, ∃ k : ℕ, y = (ratMap P Q)^[k] c}

theorem mem_critSet {c : ℂ} (h : (wron P Q).eval c = 0) : (c : Sph) ∈ critSet P Q := Or.inr ⟨c, rfl, h⟩

theorem critSet_finite (D : RatData P Q n) : (critSet P Q).Finite := by
  refine (finite_singleton _).union (((wron P Q).roots.toFinset.finite_toSet.image fun a : ℂ => (a : Sph)).subset ?_)
  rintro _ ⟨a, rfl, ha⟩
  refine ⟨a, ?_, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (wron_ne_zero D)]; exact ha

theorem critOrbits_finite (D : RatData P Q n) (hfin : ∀ c ∈ critSet P Q, (range fun k => (ratMap P Q)^[k] c).Finite) : (critOrbits P Q).Finite := by
  refine ((critSet_finite D).biUnion hfin).subset ?_
  rintro y ⟨c, hc, k, rfl⟩
  exact mem_iUnion₂.2 ⟨c, hc, k, rfl⟩

/-- **One step**: a branch `g` of `f^{-i} ∘ h` and a local solution of `f ∘ g₀ = g` give a branch of `f^{-(i+1)} ∘ h` -/
theorem branch_step (D : RatData P Q n) {h g g₀ : ℂ → ℂ} {i : ℕ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hbr : ∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[i] (g s : Sph) = (h s : Sph)) (hav : ∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → (h s : Sph) ∉ critOrbits P Q)
    {ε : ℝ} (hε : 0 < ε) (hg₀ : DifferentiableOn ℂ g₀ (ball 0 ε)) (heq : ∀ s ∈ ball (0 : ℂ) ε, P.eval (g₀ s) = g s * Q.eval (g₀ s)) :
    ∃ G, DifferentiableOn ℂ G (ball 0 1) ∧ G =ᶠ[𝓝 0] g₀ ∧ (∀ s ∈ ball (0 : ℂ) 1, P.eval (G s) = g s * Q.eval (G s)) ∧
      ∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[i + 1] (G s : Sph) = (h s : Sph) := by
  have hm : ∀ {c t : ℂ}, P.eval c = t * Q.eval c → ratMap P Q (c : Sph) = (t : Sph) := fun h => ratMap_eq_coe.2 ⟨D.Q_ne_zero h, h⟩
  obtain ⟨G, h1, h2, h3⟩ := lift_sol D hg hε hg₀ heq fun s hs hs0 c hc hW => hav s hs hs0 ⟨c, mem_critSet hW, i + 1, by
    rw [iterate_succ_apply, hm hc, hbr s hs]⟩
  exact ⟨G, h1, h2, h3, fun s hs => by rw [iterate_succ_apply, hm (h3 s hs), hbr s hs]⟩

/-- the local solution near a point which is not critical -/
theorem local_solution {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {a : ℂ} (hQ : Q.eval a ≠ 0) (hW : (wron P Q).eval a ≠ 0)
    (ha : P.eval a / Q.eval a = g 0) : ∃ ε > 0, ∃ g₀ : ℂ → ℂ, DifferentiableOn ℂ g₀ (ball 0 ε) ∧ g₀ 0 = a ∧
      ∀ s ∈ ball (0 : ℂ) ε, P.eval (g₀ s) = g s * Q.eval (g₀ s) := by
  obtain ⟨O, hO, haO, hOQ, hinj, N, hN, haN, φ, hφd, hφO, hφ⟩ := local_inverse hQ hW
  rw [ha] at haN
  have hc : ContinuousAt g 0 := ((hg 0 (mem_ball_self one_pos)).differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.eventually_mem (hN.mem_nhds haN)).and (ball_mem_nhds (0 : ℂ) one_pos))
  refine ⟨ε, hε, φ ∘ g, hφd.comp (hg.mono fun s hs => (hb s hs).2) fun s hs => (hb s hs).1, ?_, fun s hs => ?_⟩
  · refine hinj (hφO haN) haO ?_
    change _ / _ = _ / _
    rw [hφ _ haN, ha]
  · exact (div_eq_iff (hOQ _ (hφO (hb s hs).1))).1 (hφ _ (hb s hs).1)

/-- **Postcritically finite maps have no indifferent cycles.** -/
theorem noIndifferent : NoIndifferent := by
  intro P Q n hn hP hQ hco hdeg hfin z k hk hz
  have D : RatData P Q n := ⟨hn, hP, hQ, hco, hdeg⟩
  set f := ratMap P Q with hf
  by_contra hcon
  rw [not_or, not_lt] at hcon
  obtain ⟨hm0, hm1⟩ := hcon
  -- the orbit of `z`
  have hfin' : ∀ i, f^[i] (z : Sph) ≠ ∞ := by
    intro i hi
    have h1 : f^[k * (i + 1)] (z : Sph) = (z : Sph) := by rw [iterate_mul]; exact iterate_fixed hz _
    have h2 : k * (i + 1) = (k * (i + 1) - i) + i := by
      have : i + 1 ≤ k * (i + 1) := Nat.le_mul_of_pos_left _ hk
      omega
    rw [h2, iterate_add_apply, hi, hf, ratMap_iter_infty] at h1
    exact infty_ne_coe z h1
  have hx : ∀ i, ∃ x : ℂ, f^[i] (z : Sph) = (x : Sph) := fun i => (ne_infty_iff_exists.1 (hfin' i)).imp fun _ h => h.symm
  choose x hx using hx
  have hx0 : x 0 = z := (coe_injective (hx 0)).symm
  have hstep : ∀ i, Q.eval (x i) ≠ 0 ∧ P.eval (x i) = x (i + 1) * Q.eval (x i) := by
    intro i; rw [← ratMap_eq_coe, ← hx i, ← hx (i + 1), iterate_succ_apply']
  -- the iterates near `z`
  set F : ℂ → ℂ := fun w => (wron P Q).eval w / Q.eval w ^ 2 with hF
  have hloc : ∀ i, ∃ φ : ℂ → ℂ, (∀ᶠ w : ℂ in 𝓝 z, f^[i] (w : Sph) = (φ w : Sph)) ∧ φ z = x i ∧ HasDerivAt φ (∏ l ∈ Finset.range i, F (x l)) z := by
    intro i
    induction i with
    | zero => exact ⟨id, Eventually.of_forall fun _ => rfl, hx0.symm, by simpa using hasDerivAt_id z⟩
    | succ i ih =>
      obtain ⟨φ, h1, h2, h3⟩ := ih
      have h4 : HasDerivAt (fun w => P.eval w / Q.eval w) (F (x i)) (φ z) := by rw [h2]; exact (hasStrictDerivAt_quot (hstep i).1).hasDerivAt
      refine ⟨(fun w => P.eval w / Q.eval w) ∘ φ, ?_, ?_, ?_⟩
      · filter_upwards [h1, (Q.continuous.continuousAt.comp h3.continuousAt).eventually_ne (y := (0 : ℂ)) (by change Q.eval (φ z) ≠ 0; rw [h2]; exact (hstep i).1)] with w a1 a2
        rw [iterate_succ_apply', a1]; exact ratMap_coe a2
      · change P.eval (φ z) / Q.eval (φ z) = _
        rw [h2]; exact (div_eq_iff (hstep i).1).2 (hstep i).2
      · rw [Finset.prod_range_succ, mul_comm]; exact h4.comp z h3
  obtain ⟨φ, hφ1, hφ2, hφ3⟩ := hloc k
  have hxk : x k = z := coe_injective ((hx k).symm.trans hz)
  rw [hxk] at hφ2
  set m := ∏ l ∈ Finset.range k, F (x l) with hm
  have hmul : multiplier f k z = m := by
    refine (hφ3.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hφ1] with w hw
    rw [hw]; rfl
  rw [hmul] at hm0 hm1
  have hxper : ∀ i, x (i + k) = x i := by
    intro i; apply coe_injective; rw [← hx, ← hx, iterate_add_apply, hz]
  have hW : ∀ i, (wron P Q).eval (x i) ≠ 0 := by
    intro i
    have h1 : ∀ l < k, (wron P Q).eval (x l) ≠ 0 := by
      intro l hl h0
      exact Finset.prod_ne_zero_iff.1 hm0 l (Finset.mem_range.2 hl) (by rw [hF]; simp [h0])
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i k with h | h
      · exact h1 i h
      · rw [← Nat.sub_add_cancel h, hxper]; exact ih _ (by omega)
  have hφj : ∀ j, ∃ ψ : ℂ → ℂ, (∀ᶠ w : ℂ in 𝓝 z, f^[k * j] (w : Sph) = (ψ w : Sph)) ∧ ψ z = z ∧ HasDerivAt ψ (m ^ j) z := by
    intro j
    induction j with
    | zero => exact ⟨id, Eventually.of_forall fun _ => rfl, rfl, by simpa using hasDerivAt_id z⟩
    | succ j ih =>
      obtain ⟨ψ, h1, h2, h3⟩ := ih
      refine ⟨φ ∘ ψ, ?_, by rw [comp_apply, h2, hφ2], ?_⟩
      · have h4 : Tendsto ψ (𝓝 z) (𝓝 z) := by have := h3.continuousAt.tendsto; rwa [h2] at this
        filter_upwards [h1, h4.eventually hφ1] with w a1 a2
        rw [mul_add, mul_one, add_comm, iterate_add_apply, a1, a2]; rfl
      · rw [pow_succ']; exact HasDerivAt.comp z (by rw [h2]; exact hφ3) h3
  -- the disc
  obtain ⟨K, hK, hKb, -⟩ := D.exists_trap_ge ‖z‖
  have hAf := critOrbits_finite D hfin
  have hAf' : ((fun a : ℂ => (a : Sph)) ⁻¹' critOrbits P Q).Finite := hAf.preimage coe_injective.injOn
  obtain ⟨y, hyK, hyA⟩ : ∃ y : ℂ, K < ‖y‖ ∧ (y : Sph) ∉ critOrbits P Q := by
    obtain ⟨R, hR⟩ := hAf'.isBounded.subset_closedBall 0
    have h0 : 0 ≤ K := (norm_nonneg _).trans hK
    have h1 : ‖(((max K R) + 1 : ℝ) : ℂ)‖ = max K R + 1 := by rw [norm_real, Real.norm_of_nonneg (by linarith [le_max_left K R])]
    refine ⟨((max K R + 1 : ℝ) : ℂ), by rw [h1]; linarith [le_max_left K R], fun h => ?_⟩
    have := mem_closedBall_zero_iff.1 (hR h)
    rw [h1] at this; linarith [le_max_right K R]
  have hyb : (y : Sph) ∈ ratBasin P Q := hKb (coe_mem_nbInf.2 hyK)
  obtain ⟨h, M, hd, hM, h0, hd0, hav, s₀, hs₀, hy⟩ := exists_pathDisc hAf' (z := z) (y := y) (by rintro rfl; linarith) hyA
  -- the inverse branches along the cycle
  have hbranch : ∀ i a, f^[i] (x a : Sph) = (z : Sph) → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ s ∈ ball (0 : ℂ) 1, f^[i] (g s : Sph) = (h s : Sph)) ∧ g 0 = x a := by
    intro i
    induction i with
    | zero => intro a ha; exact ⟨h, hd, fun _ _ => rfl, h0.trans (coe_injective ha).symm⟩
    | succ i ih =>
      intro a ha
      rw [iterate_succ_apply, hf, ratMap_eq_coe.2 (hstep a)] at ha
      obtain ⟨g, g1, g2, g3⟩ := ih (a + 1) ha
      obtain ⟨ε, hε, g₀, e1, e2, e3⟩ := local_solution (P := P) (Q := Q) g1 (hstep a).1 (hW a) (by rw [g3]; exact (div_eq_iff (hstep a).1).2 (hstep a).2)
      obtain ⟨G, G1, G2, -, G4⟩ := branch_step D g1 g2 (fun s hs hs0 => hav s hs hs0) hε e1 e3
      exact ⟨G, G1, G4, by rw [G2.self_of_nhds, e2]⟩
  have hcyc : ∀ j, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ s ∈ ball (0 : ℂ) 1, f^[k * j] (g s : Sph) = (h s : Sph)) ∧ g 0 = z := by
    intro j
    obtain ⟨g, g1, g2, g3⟩ := hbranch (k * j) 0 (by rw [hx0, iterate_mul]; exact iterate_fixed hz j)
    exact ⟨g, g1, g2, g3.trans hx0⟩
  choose g g1 g2 g3 using hcyc
  -- their derivatives at `0`
  have hder : ∀ j, ‖deriv h 0‖ ≤ ‖deriv (g j) 0‖ := by
    intro j
    obtain ⟨ψ, a1, a2, a3⟩ := hφj j
    have hg : HasDerivAt (g j) (deriv (g j) 0) 0 := ((g1 j 0 (mem_ball_self one_pos)).differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
    have h1 : HasDerivAt (ψ ∘ g j) (m ^ j * deriv (g j) 0) 0 := HasDerivAt.comp 0 (by rw [g3]; exact a3) hg
    have h2 : h =ᶠ[𝓝 0] ψ ∘ g j := by
      have h3 : Tendsto (g j) (𝓝 0) (𝓝 z) := by have := hg.continuousAt.tendsto; rwa [g3] at this
      filter_upwards [h3.eventually a1, ball_mem_nhds (0 : ℂ) one_pos] with s b1 b2
      exact coe_injective ((g2 j s b2).symm.trans b1)
    rw [(h1.congr_of_eventuallyEq h2).deriv, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hm1)
  have hpos : 0 < ‖deriv h 0‖ := norm_pos_iff.2 hd0
  obtain ⟨j, hj⟩ := (shrink_seq D hM (k := fun j => k * j) (tendsto_id.const_mul_atTop' (by omega)) g1 g2 hs₀ (fun j => subset_closure (by
    rw [← ratMap_iter_mem_ratBasin (k * j)]
    have := g2 j s₀ hs₀
    rw [hy] at this
    rw [this]; exact hyb)) (r := 1 / 2) (by norm_num) (ε := ‖deriv h 0‖ / 4) (by positivity)).exists
  have h5 : ‖deriv (fun s => g j s - g j 0) 0‖ ≤ ‖deriv h 0‖ / 4 / (1 / 2) := by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) (DifferentiableOn.diffContOnCl ?_) fun s hs =>
      (hj s (sphere_subset_closedBall hs) 0 (mem_closedBall_self (by norm_num))).le
    rw [closure_ball _ (by norm_num)]
    exact ((g1 j).mono (closedBall_subset_ball (by norm_num))).sub_const _
  rw [deriv_sub_const] at h5
  linarith [hder j]

end Gasket
