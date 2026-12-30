import Gasket.LocalDegree

/-!
# Mañé's theorem for postcritically finite maps

`mane_pcf` is the statement `Mane` with the additional hypothesis that the critical orbits are finite. This is the only case which is used. The proof is by inverse branches
in the coordinate `w = z + ε s^N`, where `N` is the product of the local degrees at the critical points.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

/-- the local degree at a point of the sphere, `1` at `∞` and at the poles -/
noncomputable def degS (P Q : ℂ[X]) (x : Sph) : ℕ :=
  open Classical in x.elim 1 fun a => if Q.eval a = 0 then 1 else deg1 P Q a

theorem degS_coe {a : ℂ} (h : Q.eval a ≠ 0) : degS P Q (a : Sph) = deg1 P Q a := if_neg h

theorem degS_pos (D : RatData P Q n) (x : Sph) : 0 < degS P Q x := by
  induction x using OnePoint.rec with
  | infty => exact one_pos
  | coe a =>
    by_cases h : Q.eval a = 0
    · rw [show degS P Q (a : Sph) = 1 from if_pos h]; exact one_pos
    · rw [degS_coe h]; exact deg1_pos D h

theorem degS_eq_one (D : RatData P Q n) {x : Sph} (h : x ∉ critSet P Q) : degS P Q x = 1 := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe a =>
    by_cases h0 : Q.eval a = 0
    · exact if_pos h0
    · rw [degS_coe h0]; exact deg1_eq_one D h0 fun hW => h (mem_critSet hW)

/-- if no critical point is in the cycles which end at `z`, the local degrees of the iterates at the preimages of `z` divide a fixed number -/
theorem prod_dvd (D : RatData P Q n) {z : Sph} (hz : ∀ c ∈ critSet P Q, c ∈ omegaSet (ratMap P Q) c → z ∉ omegaSet (ratMap P Q) c) {k : ℕ} {x : Sph}
    (hx : (ratMap P Q)^[k] x = z) : ∏ i ∈ Finset.range k, degS P Q ((ratMap P Q)^[i] x) ∣ ∏ c ∈ (critSet_finite D).toFinset, degS P Q c := by
  classical
  set f := ratMap P Q with hf
  have hinj : Set.InjOn (fun i => f^[i] x) ((Finset.range k).filter fun i => f^[i] x ∈ critSet P Q) := by
    -- a critical point which occurs twice is periodic
    have key : ∀ i j, i < j → j < k → f^[i] x ∈ critSet P Q → f^[i] x ≠ f^[j] x := by
      intro i j hij hjk hc h
      set c := f^[i] x with hcdef
      set p := j - i with hp
      have hper : f^[p] c = c := by rw [hcdef, ← iterate_add_apply, hp, Nat.sub_add_cancel hij.le, ← h]
      have hfreq : ∀ y l, f^[l] c = y → y ∈ omegaSet f c := by
        intro y l hl
        refine mapClusterPt_iff_frequently.2 fun s hs => frequently_atTop.2 fun N => ⟨l + p * N, ?_, ?_⟩
        · have : N ≤ p * N := Nat.le_mul_of_pos_left _ (by omega)
          omega
        · rw [iterate_add_apply, iterate_mul, iterate_fixed hper, hl]; exact mem_of_mem_nhds hs
      refine hz c hc (hfreq c 0 rfl) (hfreq z (k - i) ?_)
      rw [hcdef, ← iterate_add_apply, Nat.sub_add_cancel (by omega), hx]
    intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi hj
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (key i j h1 hj.1 hi.2)
    · exact h1
    · exact absurd h.symm (key j i h1 hi.1 hj.2)
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range k) (fun i => f^[i] x ∈ critSet P Q),
    Finset.prod_eq_one (s := (Finset.range k).filter fun i => ¬ f^[i] x ∈ critSet P Q) fun i hi => degS_eq_one D (Finset.mem_filter.1 hi).2, mul_one]
  rw [← Finset.prod_image (f := degS P Q) (g := fun i => f^[i] x) hinj]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  exact (Set.Finite.mem_toFinset _).2 (Finset.mem_filter.1 hi).2

/-- **All inverse branches exist** in the coordinate `w = z + ε s^N` -/
theorem all_branches (D : RatData P Q n) {z ε : ℂ} {N : ℕ} (hN : 0 < N) (hε : ε ≠ 0)
    (hdvd : ∀ k (x : Sph), (ratMap P Q)^[k] x = (z : Sph) → ∏ i ∈ Finset.range k, degS P Q ((ratMap P Q)^[i] x) ∣ N)
    (hav : ∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → ((z + ε * s ^ N : ℂ) : Sph) ∉ critOrbits P Q) (k : ℕ) :
    ∀ s₁ ∈ ball (0 : ℂ) 1, ∀ x : ℂ, (ratMap P Q)^[k] (x : Sph) = ((z + ε * s₁ ^ N : ℂ) : Sph) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ (∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[k] (G s : Sph) = ((z + ε * s ^ N : ℂ) : Sph)) ∧ G s₁ = x ∧
        ∃ (q : ℕ) (v : ℂ → ℂ), q * ∏ i ∈ Finset.range k, degS P Q ((ratMap P Q)^[i] (G 0 : Sph)) = N ∧ AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
          ∀ᶠ s in 𝓝 0, G s = G 0 + s ^ q * v s := by
  induction k with
  | zero =>
    intro s₁ hs₁ x hx
    exact ⟨fun s => z + ε * s ^ N, by fun_prop, fun _ _ => rfl, (coe_injective hx).symm, N, fun _ => ε, by simp, analyticAt_const, hε,
      Eventually.of_forall fun s => by simp [hN.ne']; ring⟩
  | succ k ih =>
    intro s₁ hs₁ x hx
    rw [iterate_succ_apply] at hx
    have h1 : ratMap P Q (x : Sph) ≠ ∞ := by
      intro h; rw [h, ratMap_iter_infty] at hx; exact infty_ne_coe _ hx
    obtain ⟨t, ht⟩ := ne_infty_iff_exists.1 h1
    rw [← ht] at hx
    obtain ⟨g, g1, g2, g3, q, u, g4, g5, g6, g7⟩ := ih s₁ hs₁ t hx
    have hprod : 0 < ∏ i ∈ Finset.range k, degS P Q ((ratMap P Q)^[i] (g 0 : Sph)) := Finset.prod_pos fun i _ => degS_pos D _
    have hq : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at g4; omega
    have hg0 : (ratMap P Q)^[k] (g 0 : Sph) = (z : Sph) := by rw [g2 0 (mem_ball_self one_pos)]; simp [hN.ne']
    have hsucc : ∀ a : ℂ, P.eval a = g 0 * Q.eval a → ∏ i ∈ Finset.range (k + 1), degS P Q ((ratMap P Q)^[i] (a : Sph)) =
        (∏ i ∈ Finset.range k, degS P Q ((ratMap P Q)^[i] (g 0 : Sph))) * deg1 P Q a := by
      intro a ha
      rw [Finset.prod_range_succ', iterate_zero_apply, degS_coe (D.Q_ne_zero ha)]
      simp only [iterate_succ_apply, ratMap_eq_coe.2 ⟨D.Q_ne_zero ha, ha⟩]
    have hdq : ∀ a, P.eval a = g 0 * Q.eval a → deg1 P Q a ∣ q := by
      intro a ha
      have h2 := hdvd (k + 1) (a : Sph) (by rw [iterate_succ_apply, ratMap_eq_coe.2 ⟨D.Q_ne_zero ha, ha⟩, hg0])
      rw [hsucc a ha, ← g4, mul_comm q] at h2
      exact Nat.dvd_of_mul_dvd_mul_left hprod h2
    have hc := (ratMap_eq_coe.1 ht.symm).2
    rw [← g3] at hc
    obtain ⟨G, G1, G2, G3, G4, v, v1, v2, v3⟩ := all_lifts D (h := fun s => z + ε * s ^ N) hq g1 g2 hav g5 g6 g7 hdq hs₁ hc
    refine ⟨G, G1, G2, G3, q / deg1 P Q (G 0), v, ?_, v1, v2, v3⟩
    rw [hsucc _ G4, mul_comm _ (deg1 P Q (G 0)), ← mul_assoc, Nat.div_mul_cancel (hdq _ G4), g4]

/-- uniformity of a neighbourhood of the diagonal on bounded sets -/
theorem diag_unif {V : Set (Sph × Sph)} (hV : V ∈ 𝓝ˢ (diagonal Sph)) (B : ℝ) :
    ∃ δ > 0, ∀ a b : ℂ, ‖a‖ ≤ B → ‖a - b‖ < δ → ((a : Sph), (b : Sph)) ∈ V := by
  have h1 : ∀ a : ℂ, ∃ r > 0, ∀ x ∈ ball a r, ∀ y ∈ ball a r, ((x : Sph), (y : Sph)) ∈ V := by
    intro a
    have h2 : V ∈ 𝓝 ((a : Sph), (a : Sph)) := mem_nhdsSet_iff_forall.1 hV _ rfl
    have h3 : (fun p : ℂ × ℂ => ((p.1 : Sph), (p.2 : Sph))) ⁻¹' V ∈ 𝓝 (a, a) :=
      ((continuous_coe.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd)).continuousAt h2
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhds_iff.1 h3
    refine ⟨r, hr, fun x hx y hy => ?_⟩
    have h5 : (x, y) ∈ ball (a, a) r := by rw [← ball_prod_same]; exact ⟨hx, hy⟩
    exact h4 h5
  choose r hr hrV using h1
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : ℂ) B) (c := fun a => ball a (r a)) (fun _ => isOpen_ball)
    fun a _ => mem_iUnion.2 ⟨a, mem_ball_self (hr a)⟩
  refine ⟨δ, hδ, fun a b ha hab => ?_⟩
  obtain ⟨i, hi⟩ := h a (mem_closedBall_zero_iff.2 ha)
  exact hrV i _ (hi (mem_ball_self hδ)) _ (hi (by rw [mem_ball, dist_eq, norm_sub_rev]; exact hab))

/-- **Mañé's theorem for postcritically finite maps.** The hypotheses are those of `Mane`, and that the critical orbits are finite. -/
theorem mane_pcf (P Q : ℂ[X]) (n : ℕ) (hn : 2 ≤ n) (hP : P.Monic) (hQ : Q.Monic) (hco : IsCoprime P Q) (hdeg : P.natDegree = Q.natDegree + n)
    (hfin : ∀ c ∈ critSet P Q, (range fun k => (ratMap P Q)^[k] c).Finite)
    (z : ℂ) (hz : (z : Sph) ∈ frontier {x | Tendsto (fun k => (ratMap P Q)^[k] x) atTop (𝓝 ∞)})
    (hrec : ∀ c ∈ critSet P Q, c ∈ omegaSet (ratMap P Q) c → (z : Sph) ∉ omegaSet (ratMap P Q) c) :
    ∃ U ∈ 𝓝 (z : Sph), ∀ V ∈ 𝓝ˢ (diagonal Sph), ∃ k₀, ∀ k ≥ k₀, ∀ C ⊆ (ratMap P Q)^[k] ⁻¹' U, IsPreconnected C → C ×ˢ C ⊆ V := by
  have D : RatData P Q n := ⟨hn, hP, hQ, hco, hdeg⟩
  set f := ratMap P Q with hf
  set N := ∏ c ∈ (critSet_finite D).toFinset, degS P Q c with hNdef
  have hN : 0 < N := Finset.prod_pos fun c _ => degS_pos D c
  have hdvd : ∀ k (x : Sph), f^[k] x = (z : Sph) → ∏ i ∈ Finset.range k, degS P Q (f^[i] x) ∣ N := fun k x hx => prod_dvd D hrec hx
  -- a disc which meets the critical orbits at most in `z`
  obtain ⟨ε, hε, hav'⟩ : ∃ ε > 0, ∀ w ∈ ball z ε, w ≠ z → (w : Sph) ∉ critOrbits P Q := by
    have h1 : ((fun a : ℂ => (a : Sph)) ⁻¹' critOrbits P Q \ {z}).Finite := ((critOrbits_finite D hfin).preimage coe_injective.injOn).sdiff
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl z (fun h => h.2 rfl)
    exact ⟨ε, hε, fun w hw hwz h => h2 hw ⟨h, hwz⟩⟩
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  set h : ℂ → ℂ := fun s => z + ε * s ^ N with hh
  have hnorm : ∀ s, ‖h s - z‖ = ε * ‖s‖ ^ N := by
    intro s; rw [hh]; simp [abs_of_pos hε]
  have hav : ∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → ((z + ε * s ^ N : ℂ) : Sph) ∉ critOrbits P Q := by
    intro s hs hs0
    refine hav' (h s) ?_ fun h0 => ?_
    · rw [mem_ball, dist_eq, hnorm]
      exact mul_lt_of_lt_one_right hε (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hs) hN.ne')
    · have h1 := hnorm s
      rw [h0, sub_self, norm_zero] at h1
      exact (mul_pos hε (pow_pos (norm_pos_iff.2 hs0) N)).ne h1
  have hbr := all_branches D hN hε0 hdvd hav
  have hzcl : (z : Sph) ∈ closure (ratBasin P Q) := frontier_subset_closure hz
  set r₀ := ε * (1 / 2) ^ N with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hhM : ∀ s ∈ ball (0 : ℂ) 1, ‖h s‖ ≤ ‖z‖ + ε := by
    intro s hs
    have h1 := norm_add_le (h s - z) z
    rw [sub_add_cancel, hnorm] at h1
    have : ε * ‖s‖ ^ N ≤ ε := mul_le_of_le_one_right hε.le (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hs).le)
    linarith
  obtain ⟨B, hB⟩ := branch_bound D (‖z‖ + ε)
  refine ⟨(fun a : ℂ => (a : Sph)) '' ball z r₀, (isOpen_image_coe.2 isOpen_ball).mem_nhds ⟨z, mem_ball_self hr₀0, rfl⟩, fun V hV => ?_⟩
  obtain ⟨δ, hδ, hδV⟩ := diag_unif hV B
  by_contra hcon
  push Not at hcon
  -- every component is contained in the image of the disc of radius `1/2` under one branch
  have key : ∀ j : ℕ, ∃ (k : ℕ) (g : ℂ → ℂ), j ≤ k ∧ DifferentiableOn ℂ g (ball 0 1) ∧ (∀ s ∈ ball (0 : ℂ) 1, f^[k] (g s : Sph) = (h s : Sph)) ∧
      ∃ s ∈ closedBall (0 : ℂ) (1 / 2), ∃ s' ∈ closedBall (0 : ℂ) (1 / 2), ((g s : Sph), (g s' : Sph)) ∉ V := by
    intro j
    obtain ⟨k, hk, A, hA, hAc, hAV⟩ := hcon j
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := not_subset.1 hAV
    have hfinite : ∀ x ∈ A, ∃ (a s : ℂ), (a : Sph) = x ∧ ‖s‖ < 1 / 2 ∧ f^[k] (a : Sph) = (h s : Sph) := by
      intro x hx
      obtain ⟨w, hw, hwx⟩ := hA hx
      have hx0 : x ≠ ∞ := by
        rintro rfl; rw [hf, ratMap_iter_infty] at hwx; exact coe_ne_infty _ hwx
      obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 hx0
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((w - z) / ε) hN
      have h1 : h s = w := by rw [hh]; simp only; rw [hs]; field_simp; ring
      refine ⟨a, s, rfl, ?_, by rw [h1]; exact hwx.symm⟩
      rw [mem_ball, dist_eq, ← h1, hnorm, hr₀] at hw
      exact lt_of_pow_lt_pow_left₀ N (by norm_num) (lt_of_mul_lt_mul_left hw hε.le)
    obtain ⟨a, s₁, rfl, hs₁, has⟩ := hfinite x hx
    obtain ⟨g, g1, g2, g3, -⟩ := hbr k s₁ (mem_ball_zero_iff.2 (by linarith)) a has
    have hAsub : A ⊆ (fun s => (g s : Sph)) '' ball 0 (1 / 2) := by
      refine hAc.subset_of_closure_inter_subset ?_ ⟨(a : Sph), hx, s₁, mem_ball_zero_iff.2 hs₁, by simp [g3]⟩ ?_
      · have h1 : (fun s => (g s : Sph)) '' ball 0 (1 / 2) = (fun a : ℂ => (a : Sph)) '' (g '' ball 0 (1 / 2)) := by rw [image_image]
        rw [h1]; refine isOpen_image_coe.2 ?_
        rcases (g1.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | h2
        · exfalso
          have e1 := g2 0 (mem_ball_self one_pos)
          have e2 := g2 (1 / 2) (mem_ball_zero_iff.2 (by norm_num))
          rw [hw _ (mem_ball_self one_pos)] at e1
          rw [hw _ (mem_ball_zero_iff.2 (by norm_num)), e1] at e2
          have e3 := hnorm (1 / 2)
          have e4 : h 0 = h (1 / 2) := coe_injective e2
          rw [← e4, hnorm 0, norm_zero, zero_pow hN.ne', mul_zero] at e3
          have h12 : (0 : ℝ) < ‖(1 / 2 : ℂ)‖ := by norm_num
          have : (0 : ℝ) < ε * ‖(1 / 2 : ℂ)‖ ^ N := by positivity
          linarith
        · exact h2 _ (ball_subset_ball (by norm_num)) isOpen_ball
      · rintro y ⟨hy1, hy2⟩
        have hcl : IsClosed ((fun s => (g s : Sph)) '' closedBall 0 (1 / 2)) :=
          ((isCompact_closedBall _ _).image_of_continuousOn
            (continuous_coe.comp_continuousOn (g1.continuousOn.mono (closedBall_subset_ball (by norm_num))))).isClosed
        obtain ⟨s, hs, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hcl hy1
        obtain ⟨b, s', hb, hs', hbs⟩ := hfinite _ hy2
        refine ⟨s, ?_, rfl⟩
        rw [hb, g2 s (closedBall_subset_ball (by norm_num) hs)] at hbs
        have h3 : ‖s‖ ^ N = ‖s'‖ ^ N := by
          have := hnorm s
          have e4 : h s = h s' := coe_injective hbs
          rw [e4, hnorm s'] at this
          exact (mul_left_cancel₀ hε.ne' this).symm
        rw [mem_ball_zero_iff, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hN.ne').1 h3]; exact hs'
    obtain ⟨s, hs, hsx⟩ := hAsub hx
    obtain ⟨s', hs', hsy⟩ := hAsub hy
    exact ⟨k, g, hk, g1, g2, s, ball_subset_closedBall hs, s', ball_subset_closedBall hs', by
      simp only at hsx hsy; rw [hsx, hsy]; exact hxy⟩
  choose k g hk g1 g2 s hs s' hs' hbad using key
  have hcl : ∀ j, (g j 0 : Sph) ∈ closure (ratBasin P Q) := by
    intro j
    -- the points near `0` with values in the basin
    have h0 : (0 : ℂ) ∈ closure {s ∈ ball (0 : ℂ) 1 | (h s : Sph) ∈ ratBasin P Q} := by
      rw [Metric.mem_closure_iff]
      intro ρ hρ
      set ρ' := min ρ 1 with hρ'
      have hρ0 : 0 < ρ' := lt_min hρ one_pos
      obtain ⟨-, ⟨w, hw, rfl⟩, hwb⟩ := mem_closure_iff.1 hzcl _ (isOpen_image_coe.2 (isOpen_ball (x := z) (ε := ε * ρ' ^ N))) ⟨z, mem_ball_self (by positivity), rfl⟩
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((w - z) / ε) hN
      have h1 : h t = w := by rw [hh]; simp only; rw [ht]; field_simp; ring
      rw [mem_ball, dist_eq, ← h1, hnorm] at hw
      have h2 := lt_of_pow_lt_pow_left₀ N hρ0.le (lt_of_mul_lt_mul_left hw hε.le)
      refine ⟨t, ⟨mem_ball_zero_iff.2 (h2.trans_le (min_le_right _ _)), by rw [h1]; exact hwb⟩, ?_⟩
      rw [dist_eq, zero_sub, norm_neg]; exact h2.trans_le (min_le_left _ _)
    have hc : ContinuousWithinAt (fun s => (g j s : Sph)) {s ∈ ball (0 : ℂ) 1 | (h s : Sph) ∈ ratBasin P Q} 0 :=
      (continuous_coe.continuousAt.comp (((g1 j 0 (mem_ball_self one_pos)).differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt)).continuousWithinAt
    refine closure_mono ?_ (hc.mem_closure_image h0)
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [← ratMap_iter_mem_ratBasin (k j)]
    have := g2 j t ht1
    rw [← hf, this]; exact ht2
  obtain ⟨j, hj⟩ := (shrink_seq D hhM (tendsto_atTop_mono hk tendsto_id) g1 g2 (mem_ball_self one_pos) hcl (r := 1 / 2) (by norm_num) hδ).exists
  refine hbad j (hδV _ _ ?_ (hj _ (hs j) _ (hs' j)))
  exact hB _ _ (k j) (hhM _ (closedBall_subset_ball (by norm_num) (hs j))) (g2 j _ (closedBall_subset_ball (by norm_num) (hs j)))

/-- `Mane` holds -/
theorem mane : Mane := fun P Q n hn hP hQ hco hdeg hfin z hz _ hrec => mane_pcf P Q n hn hP hQ hco hdeg hfin z hz hrec

end Gasket
