import Gasket.Continuation
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Inverse branches of the iterates of a rational map

* `lift_sol`: a solution `g` of `P(g) = h Q(g)` near `0` can be continued to the unit disc, if `h` has critical values of `P/Q` at most at `0`.
* `shrink_seq`: if `f^{k_j} ∘ g_j = h` in the unit disc with a bounded function `h` and `k_j → ∞`, and if `g_j(s₀)` is in the closure of the basin of `∞`,
  then the diameters of the images of the smaller discs under `g_j` tend to `0`. The proof is a normal family argument: a limit function which is not constant
  would have a value in the basin of `∞`, where the iterates tend to `∞`.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

theorem exp_neg_mem_ball {r : ℝ} {z : ℂ} : exp (-z) ∈ ball (0 : ℂ) (Real.exp (-r)) ↔ z ∈ RH r := by
  rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_exp, neg_re, mem_RH, neg_lt_neg_iff]

/-- **Continuation of an inverse branch to the unit disc** -/
theorem lift_sol (D : RatData P Q n) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {ε : ℝ} (hε : 0 < ε) {g₀ : ℂ → ℂ}
    (hg₀ : DifferentiableOn ℂ g₀ (ball 0 ε)) (heq : ∀ s ∈ ball (0 : ℂ) ε, P.eval (g₀ s) = h s * Q.eval (g₀ s))
    (hcv : ∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → ∀ c, P.eval c = h s * Q.eval c → (wron P Q).eval c ≠ 0) :
    ∃ G, DifferentiableOn ℂ G (ball 0 1) ∧ G =ᶠ[𝓝 0] g₀ ∧ ∀ s ∈ ball (0 : ℂ) 1, P.eval (G s) = h s * Q.eval (G s) := by
  obtain ⟨R₀, hR0, hR1⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ Real.exp (-R₀) ≤ ε := by
    refine ⟨max 1 (-Real.log ε), lt_max_of_lt_left one_pos, ?_⟩
    rw [← Real.le_log_iff_exp_le hε]; linarith [le_max_right 1 (-Real.log ε)]
  have m1 : ∀ {z}, z ∈ RH 0 → exp (-z) ∈ ball (0 : ℂ) 1 := by
    intro z hz; have := exp_neg_mem_ball.2 hz; rwa [neg_zero, Real.exp_zero] at this
  have m2 : ∀ {z}, z ∈ RH R₀ → exp (-z) ∈ ball (0 : ℂ) ε := fun hz => ball_subset_ball hR1 (exp_neg_mem_ball.2 hz)
  set k : ℂ → ℂ := fun z => h (exp (-z)) with hk
  have hkd : DifferentiableOn ℂ k (RH 0) := hh.comp (by fun_prop) fun z hz => m1 hz
  have hg1 : DifferentiableOn ℂ (fun z => g₀ (exp (-z))) (RH R₀) := hg₀.comp (by fun_prop) fun z hz => m2 hz
  have hexp : ∀ z : ℂ, exp (-(z + 2 * Real.pi * I)) = exp (-z) := by
    intro z; rw [neg_add, exp_add, exp_neg (2 * Real.pi * I), exp_two_pi_mul_I, inv_one, mul_one]
  have hs : ∀ s, MapsTo (fun z : ℂ => z + 2 * Real.pi * I) (RH s) (RH s) := by intro s w hw; rw [mem_RH] at hw ⊢; simpa using hw
  -- the properties of every extension
  have props : ∀ r, 0 ≤ r → ∀ g, DifferentiableOn ℂ g (RH r) → EqOn g (fun z => g₀ (exp (-z))) (RH R₀) →
      (∀ z ∈ RH r, g (z + 2 * Real.pi * I) = g z) ∧ ∀ z ∈ RH r, P.eval (g z) = k z * Q.eval (g z) := by
    intro r hr g hg he
    constructor
    · intro z hz
      refine ident_RH (f := fun z => g (z + 2 * Real.pi * I)) (s := R₀) (hg.comp (by fun_prop) (hs r)) hg (fun w hw => ?_) hz
      change g _ = _
      rw [he (hs R₀ hw), he hw]; simp only [hexp]
    · intro z hz
      refine ident_RH (s := R₀) (P.differentiable.comp_differentiableOn hg) ((hkd.mono (RH_subset hr)).mul (Q.differentiable.comp_differentiableOn hg))
        (fun w hw => ?_) hz
      change P.eval (g w) = k w * Q.eval (g w)
      rw [he hw]; exact heq _ (m2 hw)
  obtain ⟨g, hg, he⟩ := extend hR0 hg1 fun r hr hrR g hg he => by
    obtain ⟨hp, hq⟩ := props r hr.le g hg he
    refine glue hg hp fun z₀ hz₀ => ?_
    have hz0 : z₀ ∈ RH 0 := by rw [mem_RH, hz₀]; exact hr
    have hk' : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ k z := by
      filter_upwards [(isOpen_RH 0).mem_nhds hz0] with z hz using (hkd z hz).differentiableAt ((isOpen_RH 0).mem_nhds hz)
    obtain ⟨L, hL⟩ := exists_cluster D (mem_closure_RH hz₀) hk'.self_of_nhds.continuousAt hq
    refine local_ext D (isOpen_RH r) (convex_RH r) hg hk' hq hL ?_
    obtain ⟨U, hU1, hU2⟩ := mapClusterPt_iff_ultrafilter.1 hL
    refine hcv _ (m1 hz0) (exp_ne_zero _) L ?_
    refine tendsto_nhds_unique ((P.continuous.tendsto L).comp hU2)
      (((hk'.self_of_nhds.continuousAt.tendsto.mono_left (hU1.trans nhdsWithin_le_nhds)).mul ((Q.continuous.tendsto L).comp hU2)).congr' ?_)
    filter_upwards [hU1 self_mem_nhdsWithin] with z hz using (hq z hz).symm
  obtain ⟨hp, hq⟩ := props 0 le_rfl g hg he
  classical
  set G : ℂ → ℂ := fun s => if s = 0 then g₀ 0 else g (log s⁻¹) with hG
  have hinv : ∀ {s : ℂ}, s ≠ 0 → exp (-log s⁻¹) = s := by intro s hs; rw [exp_neg, exp_log (inv_ne_zero hs), inv_inv]
  have hlog : ∀ {s : ℂ} {r : ℝ}, s ≠ 0 → ‖s‖ < Real.exp (-r) → log s⁻¹ ∈ RH r := by
    intro s r hs0 hs1
    rw [← exp_neg_mem_ball, hinv hs0, mem_ball_zero_iff]; exact hs1
  have hlog0 : ∀ {s : ℂ}, s ≠ 0 → s ∈ ball (0 : ℂ) 1 → log s⁻¹ ∈ RH 0 := by
    intro s hs0 hs1; exact hlog hs0 (by rw [neg_zero, Real.exp_zero]; exact mem_ball_zero_iff.1 hs1)
  have hnear : G =ᶠ[𝓝 0] g₀ := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos (-R₀))] with s hs1
    by_cases hs0 : s = 0
    · rw [hG]; simp [hs0]
    · change ite _ _ _ = _
      rw [if_neg hs0, he (hlog hs0 (mem_ball_zero_iff.1 hs1))]
      simp only [hinv hs0]
  refine ⟨G, ?_, hnear, ?_⟩
  · intro s hs1
    apply DifferentiableAt.differentiableWithinAt
    by_cases hs0 : s = 0
    · subst hs0
      exact ((hg₀ 0 (mem_ball_self hε)).differentiableAt (ball_mem_nhds 0 hε)).congr_of_eventuallyEq hnear
    · have h1 : 1 < ‖s⁻¹‖ := by
        rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hs0)).2 (mem_ball_zero_iff.1 hs1)
      have h2 := (differentiableAt_comp_log hg hp h1).comp s (differentiableAt_inv hs0)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hs0] with t ht using if_neg ht
  · intro s hs1
    by_cases hs0 : s = 0
    · subst hs0
      have : G 0 = g₀ 0 := if_pos rfl
      rw [this]; exact heq 0 (mem_ball_self hε)
    · have : G s = g (log s⁻¹) := if_neg hs0
      rw [this, hq _ (hlog0 hs0 hs1)]; simp only [hk, hinv hs0]

/-- bounded holomorphic functions in the unit disc are uniformly Lipschitz continuous in smaller discs -/
theorem lip_ball {B r : ℝ} (hr : r < 1) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hB : ∀ s ∈ ball (0 : ℂ) 1, ‖g s‖ ≤ B)
    {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) r) (hb : b ∈ closedBall (0 : ℂ) r) : ‖g a - g b‖ ≤ B / ((1 - r) / 2) * ‖a - b‖ := by
  have hd : 0 < (1 - r) / 2 := by linarith
  have hsub : ∀ z ∈ closedBall (0 : ℂ) r, closedBall z ((1 - r) / 2) ⊆ ball 0 1 := by
    intro z hz w hw
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq] at hw
    rw [mem_ball_zero_iff]
    have := norm_add_le (w - z) z
    rw [sub_add_cancel] at this; linarith
  refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := g) (s := closedBall 0 r) ?_ ?_ (convex_closedBall _ _) hb ha
  · intro z hz
    exact (hg z (hsub z hz (mem_closedBall_self hd.le))).differentiableAt (isOpen_ball.mem_nhds (hsub z hz (mem_closedBall_self hd.le)))
  · intro z hz
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hd (DifferentiableOn.diffContOnCl ?_) fun w hw => hB _ (hsub z hz (sphere_subset_closedBall hw))
    rw [closure_ball _ hd.ne']; exact hg.mono (hsub z hz)

/-- **Montel's theorem** for bounded sequences in the unit disc, along an ultrafilter -/
theorem montel {B : ℝ} {g : ℕ → ℂ → ℂ} (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) (hB : ∀ j, ∀ s ∈ ball (0 : ℂ) 1, ‖g j s‖ ≤ B)
    (U : Ultrafilter ℕ) : ∃ G, DifferentiableOn ℂ G (ball 0 1) ∧ ∀ s ∈ ball (0 : ℂ) 1, Tendsto (fun j => g j s) U (𝓝 (G s)) := by
  have hlim : ∀ s : ℂ, ∃ a, s ∈ ball (0 : ℂ) 1 → Tendsto (fun j => g j s) U (𝓝 a) := by
    intro s
    by_cases hs : s ∈ ball (0 : ℂ) 1
    · obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (U.map fun j => g j s)
        (by rw [Ultrafilter.coe_map, le_principal_iff]; exact mem_map.2 (univ_mem' fun j => mem_closedBall_zero_iff.2 (hB j s hs)))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose G hG using hlim
  refine ⟨G, ?_, hG⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 (mem_ball_self one_pos))
  have hloc : TendstoLocallyUniformlyOn g G U (ball 0 1) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε s hs
    obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 hs)
    set L := B / ((1 - r) / 2) with hL
    have hL0 : 0 ≤ L := div_nonneg hB0 (by linarith)
    have hrpos : (0 : ℝ) < r := (norm_nonneg _).trans_lt hr1
    refine ⟨ball 0 r ∩ ball s (ε / (4 * (L + 1))), mem_nhdsWithin_of_mem_nhds
      (inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr1)) (ball_mem_nhds _ (by positivity))), ?_⟩
    have hsr : s ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 hr1.le
    have hlipG : ∀ t ∈ closedBall (0 : ℂ) r, ‖G t - G s‖ ≤ L * ‖t - s‖ := by
      intro t ht
      have ht1 : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr2 ht
      exact le_of_tendsto ((hG t ht1).sub (hG s hs)).norm (Eventually.of_forall fun j => lip_ball hr2 (hg j) (hB j) ht hsr)
    filter_upwards [Metric.tendsto_nhds.1 (hG s hs) (ε / 2) (by linarith)] with j hj t ht
    have ht' : t ∈ closedBall (0 : ℂ) r := ball_subset_closedBall ht.1
    have h1 := lip_ball hr2 (hg j) (hB j) hsr ht'
    have h2 := hlipG t ht'
    have h3 : L * ‖t - s‖ ≤ ε / 4 := by
      have h4 : ‖t - s‖ < ε / (4 * (L + 1)) := by rw [← dist_eq]; exact ht.2
      calc L * ‖t - s‖ ≤ (L + 1) * (ε / (4 * (L + 1))) := by gcongr; linarith
        _ = ε / 4 := by field_simp
    rw [norm_sub_rev s t, ← hL] at h1
    rw [dist_eq] at hj ⊢
    have h5 : G t - g j t = (G t - G s) + (-(g j s - G s)) + (g j s - g j t) := by ring
    rw [h5]
    have h6 := norm_add₃_le (a := G t - G s) (b := -(g j s - G s)) (c := g j s - g j t)
    rw [norm_neg] at h6
    linarith
  exact hloc.differentiableOn (Eventually.of_forall hg) isOpen_ball

/-- a trap of arbitrary size -/
theorem RatData.exists_trap_ge (D : RatData P Q n) (M : ℝ) :
    ∃ K : ℝ, M ≤ K ∧ nbInf K ⊆ ratBasin P Q ∧ ∀ k : ℕ, ∀ x ∈ nbInf K, (ratMap P Q)^[k] x ∈ nbInf K := by
  obtain ⟨K₀, h0, h⟩ := D.escape
  obtain ⟨K₁, h1, hb, -⟩ := D.exists_trap
  refine ⟨max M (max K₀ K₁), le_max_left _ _, ?_, ?_⟩
  · intro x hx
    apply hb
    induction x using OnePoint.rec with
    | infty => exact infty_mem_nbInf _
    | coe z => rw [coe_mem_nbInf] at hx ⊢; exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
  · intro k
    induction k with
    | zero => exact fun x hx => hx
    | succ k ih =>
      intro x hx
      rw [iterate_succ_apply]
      apply ih
      induction x using OnePoint.rec with
      | infty => exact infty_mem_nbInf _
      | coe z =>
        rw [coe_mem_nbInf] at hx
        have h2 : K₀ ≤ max M (max K₀ K₁) := (le_max_left _ _).trans (le_max_right _ _)
        obtain ⟨h3, h4⟩ := h z (h2.trans hx.le)
        rw [ratMap_coe h3, coe_mem_nbInf]; linarith

/-- inverse branches of a bounded function are uniformly bounded -/
theorem branch_bound (D : RatData P Q n) (M : ℝ) : ∃ B : ℝ, ∀ (z t : ℂ) (k : ℕ), ‖t‖ ≤ M → (ratMap P Q)^[k] (z : Sph) = (t : Sph) → ‖z‖ ≤ B := by
  obtain ⟨K, hK, -, hinv⟩ := D.exists_trap_ge M
  refine ⟨K, fun z t k ht h => ?_⟩
  by_contra hcon
  have := hinv k (z : Sph) (coe_mem_nbInf.2 (not_le.1 hcon))
  rw [h, coe_mem_nbInf] at this; linarith

/-- **Inverse branches shrink.** -/
theorem shrink_seq (D : RatData P Q n) {h : ℂ → ℂ} {M : ℝ} (hb : ∀ s ∈ ball (0 : ℂ) 1, ‖h s‖ ≤ M) {g : ℕ → ℂ → ℂ} {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hd : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (hbr : ∀ j, ∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[k j] (g j s : Sph) = (h s : Sph)) {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) 1)
    (hcl : ∀ j, (g j s₀ : Sph) ∈ closure (ratBasin P Q)) {r : ℝ} (hr : r < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s ∈ closedBall (0 : ℂ) r, ∀ s' ∈ closedBall (0 : ℂ) r, ‖g j s - g j s'‖ < ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨B, hB⟩ := branch_bound D M
  have hB' : ∀ j, ∀ s ∈ ball (0 : ℂ) 1, ‖g j s‖ ≤ B := fun j s hs => hB _ _ _ (hb s hs) (hbr j s hs)
  set S : Set ℕ := {j | ¬ ∀ s ∈ closedBall (0 : ℂ) r, ∀ s' ∈ closedBall (0 : ℂ) r, ‖g j s - g j s'‖ < ε} with hS
  have hne : (atTop ⊓ 𝓟 S).NeBot := frequently_iff_neBot.1 hcon
  set U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 S) with hU
  have hU1 : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hU2 : ∀ᶠ j in (U : Filter ℕ), ¬ ∀ s ∈ closedBall (0 : ℂ) r, ∀ s' ∈ closedBall (0 : ℂ) r, ‖g j s - g j s'‖ < ε :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)
  obtain ⟨G, hGd, hG⟩ := montel hd hB' U
  -- the limit function is not constant
  have hnc : ¬ ∃ w, ∀ z ∈ ball (0 : ℂ) 1, G z = w := by
    rintro ⟨w, hw⟩
    have h1 : ∀ j, ∃ p : ℂ × ℂ, (¬ ∀ s ∈ closedBall (0 : ℂ) r, ∀ s' ∈ closedBall (0 : ℂ) r, ‖g j s - g j s'‖ < ε) →
        p.1 ∈ closedBall (0 : ℂ) r ∧ p.2 ∈ closedBall (0 : ℂ) r ∧ ε ≤ ‖g j p.1 - g j p.2‖ := by
      intro j
      by_cases h : ∀ s ∈ closedBall (0 : ℂ) r, ∀ s' ∈ closedBall (0 : ℂ) r, ‖g j s - g j s'‖ < ε
      · exact ⟨0, fun h' => absurd h h'⟩
      · push Not at h
        obtain ⟨s, hs, s', hs', h⟩ := h
        exact ⟨(s, s'), fun _ => ⟨hs, hs', h⟩⟩
    choose p hp using h1
    have hp' : ∀ᶠ j in (U : Filter ℕ), p j ∈ closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r ∧ ε ≤ ‖g j (p j).1 - g j (p j).2‖ := by
      filter_upwards [hU2] with j hj using ⟨⟨(hp j hj).1, (hp j hj).2.1⟩, (hp j hj).2.2⟩
    obtain ⟨⟨a, b⟩, ⟨ha, hb'⟩, hab⟩ := ((isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) r)).ultrafilter_le_nhds (U.map p)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact mem_map.2 (hp'.mono fun j hj => hj.1))
    have hab' : Tendsto p U (𝓝 (a, b)) := hab
    have ha1 : a ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr ha
    have hb1 : b ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr hb'
    have hmove : ∀ {q : ℕ → ℂ} {c : ℂ}, Tendsto q U (𝓝 c) → c ∈ closedBall (0 : ℂ) r → (∀ᶠ j in (U : Filter ℕ), q j ∈ closedBall (0 : ℂ) r) →
        Tendsto (fun j => g j (q j)) U (𝓝 (G c)) := by
      intro q c hq hc hqr
      have h2 : Tendsto (fun j => g j (q j) - g j c) U (𝓝 0) := by
        have h3 : Tendsto (fun j => B / ((1 - r) / 2) * ‖q j - c‖) U (𝓝 (B / ((1 - r) / 2) * ‖c - c‖)) := (hq.sub_const c).norm.const_mul _
        rw [sub_self, norm_zero, mul_zero] at h3
        exact squeeze_zero_norm' (hqr.mono fun j hj => lip_ball hr (hd j) (hB' j) hj hc) h3
      have := h2.add (hG c (closedBall_subset_ball hr hc))
      simpa using this
    have h4 := (hmove ((continuous_fst.tendsto _).comp hab') ha (hp'.mono fun j hj => hj.1.1)).sub
      (hmove ((continuous_snd.tendsto _).comp hab') hb' (hp'.mono fun j hj => hj.1.2))
    rw [hw a ha1, hw b hb1, sub_self] at h4
    have h5 := ge_of_tendsto h4.norm (hp'.mono fun j hj => hj.2)
    rw [norm_zero] at h5; linarith
  -- hence it has a value in the basin
  have hopen := ((hGd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected).resolve_left hnc _ subset_rfl isOpen_ball
  have hGcl : (G s₀ : Sph) ∈ closure (ratBasin P Q) :=
    isClosed_closure.mem_of_tendsto ((continuous_coe.tendsto _).comp (hG s₀ hs₀)) (Eventually.of_forall hcl)
  obtain ⟨-, ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩, hbas⟩ := mem_closure_iff.1 hGcl _ (isOpen_image_coe.2 hopen) ⟨_, ⟨s₀, hs₀, rfl⟩, rfl⟩
  obtain ⟨K, hK, -, hinv⟩ := D.exists_trap_ge M
  have hbas' : Tendsto (fun i => (ratMap P Q)^[i] (G s₁ : Sph)) atTop (𝓝 ∞) := hbas
  obtain ⟨i, hi⟩ := (hbas'.eventually ((isOpen_nbInf K).mem_nhds (infty_mem_nbInf K))).exists
  have h6 : ∀ᶠ j in (U : Filter ℕ), (ratMap P Q)^[i] (g j s₁ : Sph) ∈ nbInf K :=
    (((D.ratMap_continuous.iterate i).tendsto _).comp ((continuous_coe.tendsto _).comp (hG s₁ hs₁))).eventually ((isOpen_nbInf K).mem_nhds hi)
  obtain ⟨j, hj1, hj2⟩ := (h6.and ((hk.mono_left hU1).eventually_ge_atTop i)).exists
  have h7 := hinv (k j - i) _ hj1
  rw [← iterate_add_apply, Nat.sub_add_cancel hj2, hbr j s₁ hs₁, coe_mem_nbInf] at h7
  linarith [hb s₁ hs₁]

end Gasket
