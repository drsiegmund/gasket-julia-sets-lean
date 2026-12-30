import Gasket.Gamma
import Gasket.Coord

/-!
# The boundary of `B` is locally connected, from Mañé's theorem

For an MS map the coordinate of `B` extends continuously to the closed disc. The article quotes this (local connectivity of the Julia set
of a subhyperbolic map and Torhorst's theorem, Lemma 2.7). Here it is derived from Mañé's theorem: short pieces of the rays
`s ↦ f(e^{-s}ζ)`, `|ζ| = 1`, have small preimages, hence the rays converge uniformly as `s → 0`.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-- the point with modulus `e^{-s}` on the radius through `ζ` -/
noncomputable def rad (ζ : ℂ) (s : ℝ) : ℂ := (Real.exp (-s) : ℂ) * ζ

theorem rad_cont : Continuous fun p : ℂ × ℝ => rad p.1 p.2 := by unfold rad; fun_prop

theorem norm_rad {ζ : ℂ} (h : ‖ζ‖ = 1) (s : ℝ) : ‖rad ζ s‖ = Real.exp (-s) := by
  rw [rad, norm_mul, h, mul_one, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem rad_ball {ζ : ℂ} (h : ‖ζ‖ = 1) {s : ℝ} (hs : 0 < s) : rad ζ s ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_rad h, Real.exp_lt_one_iff]; linarith

theorem rad_pow (ζ : ℂ) (s : ℝ) (k : ℕ) : rad ζ s ^ k = rad (ζ ^ k) (k * s) := by
  rw [rad, rad, mul_pow, ← ofReal_pow, ← Real.exp_nat_mul]; congr 3; ring

/-- a chain of `j` steps -/
theorem chain {g : ℝ → ℂ} {a b d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → t - s ≤ d → dist (g s) (g t) ≤ η) (j : ℕ) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → t - s ≤ j * d → dist (g s) (g t) ≤ j * η := by
  induction j with
  | zero =>
    intro s _ t _ h1 h2
    have : s = t := by push_cast at h2; linarith
    simp [this]
  | succ j ih =>
    intro s hs t ht h1 h2
    push_cast at h2 ⊢
    by_cases h3 : t - s ≤ d
    · have := h s hs t ht h1 h3
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hη]
    · have h4 : s + d ∈ Icc a b := ⟨by linarith [hs.1], by linarith [ht.2]⟩
      have h5 := h s hs _ h4 (by linarith) (by linarith)
      have h6 := ih _ h4 t ht (by linarith) (by linarith)
      linarith [dist_triangle (g s) (g (s + d)) (g t)]

set_option maxHeartbeats 1000000 in
/-- **Uniform landing.** `K` is the boundary of `f(𝔻)`; the hypothesis `hp` is the conclusion of Mañé's theorem at the points of `K`. -/
theorem landing {f : ℂ → ℂ} (hn : 2 ≤ n) (hf : ContinuousOn f (Metric.ball 0 1)) {K : Set ℂ} (hK : IsCompact K)
    (hnear : ∀ N : Set ℂ, IsOpen N → K ⊆ N → ∃ ρ < 1, ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < ‖z‖ → f z ∈ N)
    (hp : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ η > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ C ⊆ Metric.ball (0 : ℂ) 1, IsPreconnected C →
      (∀ z ∈ C, f (z ^ n ^ k) ∈ U) → ∀ z ∈ C, ∀ w ∈ C, dist (f z) (f w) < η) :
    ∀ ζ : ℂ, ‖ζ‖ = 1 → ∃ y, Tendsto f (𝓝[Metric.ball 0 1] ζ) (𝓝 y) := by
  -- Step 1: a uniform version of `hp` near the boundary
  obtain ⟨ε₀, hε₀, ρ₀, hρ₀, H⟩ : ∃ ε₀ > (0 : ℝ), ∃ ρ₀ < (1 : ℝ), ∀ η > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ C ⊆ Metric.ball (0 : ℂ) 1,
      IsPreconnected C → ∀ p ∈ Metric.ball (0 : ℂ) 1, ρ₀ < ‖p‖ → (∀ z ∈ C, dist (f (z ^ n ^ k)) (f p) < ε₀) →
      ∀ z ∈ C, ∀ w ∈ C, dist (f z) (f w) < η := by
    choose! U hU hUV using hp
    obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => interior (U x)) fun x hx => interior_mem_nhds.2 (hU x hx)
    obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (c := fun x : t => interior (U x)) hK (fun _ => isOpen_interior)
      (fun x hx => by
        obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (ht hx)
        exact mem_iUnion.2 ⟨⟨y, hy⟩, h⟩)
    obtain ⟨ρ, hρ, h1⟩ := hnear _ (Metric.isOpen_thickening (δ := δ / 2) (E := K)) (Metric.self_subset_thickening (by positivity) K)
    refine ⟨δ / 2, by positivity, ρ, hρ, fun η hη => ?_⟩
    choose! k₀ hk₀ using fun x (hx : x ∈ K) => hUV x hx η hη
    refine ⟨t.sup k₀, fun k hk C hC hCc p hp hpρ hCp => ?_⟩
    obtain ⟨x, hxK, hx⟩ := Metric.mem_thickening_iff.1 (h1 p hp hpρ)
    obtain ⟨⟨y, hy⟩, hyx⟩ := hL x hxK
    refine hk₀ y (htK y hy) k ((Finset.le_sup hy).trans hk) C hC hCc fun z hz => interior_subset (hyx ?_)
    rw [Metric.mem_ball]
    linarith [dist_triangle (f (z ^ n ^ k)) (f p) x, hCp z hz]
  -- the version for pieces of rays
  have hn0 : ∀ k : ℕ, (0 : ℝ) < (n ^ k : ℕ) := fun k => by exact_mod_cast pow_pos (by omega : 0 < n) k
  have hζ : ∀ {ζ : ℂ}, ‖ζ‖ = 1 → ∀ k : ℕ, ‖ζ ^ n ^ k‖ = 1 := fun h k => by rw [norm_pow, h, one_pow]
  obtain ⟨c, hc, hcρ⟩ : ∃ c > (0 : ℝ), ∀ s, s ≤ c → ρ₀ < Real.exp (-s) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-s)) (𝓝 0) (𝓝 (Real.exp (-0))) := (Real.continuous_exp.comp continuous_neg).tendsto 0
    rw [neg_zero, Real.exp_zero] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_const_lt hρ₀)
    refine ⟨δ / 2, by positivity, fun s hs => (h2 (y := δ / 2) ?_).trans_le (Real.exp_le_exp.2 (by linarith))⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  have Hr : ∀ η > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ a b q : ℝ, 0 < a → a ≤ b → 0 < q → q ≤ c →
      (∀ s ∈ Icc a b, dist (f (rad (ζ ^ n ^ k) s)) (f (rad (ζ ^ n ^ k) q)) < ε₀) →
      dist (f (rad ζ (a / (n ^ k : ℕ)))) (f (rad ζ (b / (n ^ k : ℕ)))) < η := by
    intro η hη
    obtain ⟨k₀, h1⟩ := H η hη
    refine ⟨k₀, fun k hk ζ h a b q ha hab hq hqc hd => ?_⟩
    refine h1 k hk ((fun s : ℝ => rad ζ (s / (n ^ k : ℕ))) '' Icc a b) ?_ ?_ (rad (ζ ^ n ^ k) q) (rad_ball (hζ h k) hq)
      (by rw [norm_rad (hζ h k)]; exact hcρ q hqc) ?_ _ ⟨a, ⟨le_rfl, hab⟩, rfl⟩ _ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩; exact rad_ball h (div_pos (ha.trans_le hs.1) (hn0 k))
    · refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
      exact rad_cont.comp (continuous_const.prodMk (continuous_id.div_const _))
    · rintro _ ⟨s, hs, rfl⟩
      beta_reduce
      rw [rad_pow, mul_div_cancel₀ _ (hn0 k).ne']; exact hd s hs
  -- Step 2: one block of the rays is short
  obtain ⟨k₀, hk₀⟩ := Hr (ε₀ / 4) (by positivity)
  obtain ⟨k₁, hk₁e⟩ : ∃ k₁, k₁ = k₀ + 1 := ⟨_, rfl⟩
  have hk₁0 : k₁ ≠ 0 := by omega
  have hk₁ := hk₀ k₁ (by omega)
  set L : ℝ := ((n ^ k₁ : ℕ) : ℝ) with hLdef
  have hL0 : 0 < L := hn0 k₁
  obtain ⟨δ₂, hδ₂, hδ₂c, hB⟩ : ∃ δ₂ > (0 : ℝ), δ₂ ≤ c ∧ ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ s ∈ Icc (δ₂ / L) δ₂,
      dist (f (rad ζ s)) (f (rad ζ δ₂)) ≤ ε₀ / 2 := by
    have hKc : IsCompact (Metric.sphere (0 : ℂ) 1 ×ˢ Icc (c / L) c) := (isCompact_sphere _ _).prod isCompact_Icc
    have hcL : 0 < c / L := by positivity
    have huc := hKc.uniformContinuousOn_of_continuous (f := fun p : ℂ × ℝ => f (rad p.1 p.2))
      (hf.comp rad_cont.continuousOn fun p hp => rad_ball (by simpa using hp.1) (hcL.trans_le hp.2.1))
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 huc ε₀ hε₀
    obtain ⟨M, hM⟩ := exists_nat_gt (c / (δ / 2))
    have hM0 : (0 : ℝ) < M := (by positivity : (0 : ℝ) < c / (δ / 2)).trans hM
    obtain ⟨k₂, hk₂⟩ := Hr (ε₀ / 2 / M) (by positivity)
    have hk₂ := hk₂ k₂ le_rfl
    set L₂ : ℝ := ((n ^ k₂ : ℕ) : ℝ) with hL₂def
    have hL₂0 : 0 < L₂ := hn0 k₂
    have hL₂1 : 1 ≤ L₂ := by rw [hL₂def]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
    refine ⟨c / L₂, by positivity, div_le_self hc.le hL₂1, fun ζ h s hs => ?_⟩
    have h2 := chain (g := fun s => f (rad ζ (s / L₂))) (a := c / L) (b := c) (d := δ / 2) (η := ε₀ / 2 / M) (by positivity)
      (by positivity) (fun s hs t ht hst hd => (hk₂ ζ h s t s (hcL.trans_le hs.1) hst (hcL.trans_le hs.1) hs.2 fun u hu => ?_).le) M
      (s * L₂) ?_ c ⟨?_, le_rfl⟩ ?_ ?_
    · beta_reduce at h2
      rw [mul_div_cancel_right₀ _ hL₂0.ne', mul_div_cancel₀ _ hM0.ne'] at h2; exact h2
    · refine h1 (ζ ^ n ^ k₂, u) ⟨by simpa using hζ h k₂, hs.1.trans hu.1, hu.2.trans ht.2⟩ (ζ ^ n ^ k₂, s) ⟨by simpa using hζ h k₂, hs⟩ ?_
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
      exact max_lt hδ (by linarith [hu.2])
    · constructor
      · have := hs.1
        rw [div_div, mul_comm, ← div_div, div_le_iff₀ hL₂0] at this; exact this
      · have := hs.2; rwa [le_div_iff₀ hL₂0] at this
    · refine div_le_self hc.le ?_
      rw [hLdef]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
    · have := hs.2; rwa [le_div_iff₀ hL₂0] at this
    · rw [div_lt_iff₀ (by positivity)] at hM
      have := mul_pos (hcL.trans_le (le_refl (c / L))) hL₂0
      have h3 : 0 ≤ s * L₂ := mul_nonneg ((by positivity : 0 ≤ c / L₂ / L).trans hs.1) hL₂0.le
      linarith
  -- Step 3: the whole tail stays within `ε₀`
  have hT : ∀ j : ℕ, ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ s, δ₂ / L ^ j ≤ s → s ≤ δ₂ → dist (f (rad ζ s)) (f (rad ζ δ₂)) < ε₀ := by
    intro j
    induction j with
    | zero =>
      intro ζ _ s h1 h2
      rw [pow_zero, div_one] at h1
      rw [le_antisymm h2 h1, dist_self]; exact hε₀
    | succ j ih =>
      intro ζ h s h1 h2
      by_cases h3 : δ₂ / L ≤ s
      · linarith [hB ζ h s ⟨h3, h2⟩]
      · push Not at h3
        have hs0 : 0 < s := lt_of_lt_of_le (by positivity) h1
        have h4 := hk₁ ζ h (s * L) δ₂ δ₂ (by positivity) (by rw [lt_div_iff₀ hL0] at h3; exact h3.le) hδ₂ hδ₂c
          fun u hu => ih _ (hζ h k₁) u (le_trans (by
            rw [div_le_iff₀ (by positivity)] at h1 ⊢; rw [pow_succ] at h1; linarith) hu.1) hu.2
        rw [mul_div_cancel_right₀ _ hL0.ne'] at h4
        have hL1 : 1 ≤ L := by rw [hLdef]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
        have h5 := hB ζ h (δ₂ / L) ⟨le_rfl, div_le_self hδ₂.le hL1⟩
        linarith [dist_triangle (f (rad ζ s)) (f (rad ζ (δ₂ / L))) (f (rad ζ δ₂))]
  have hT' : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ s, 0 < s → s ≤ δ₂ → dist (f (rad ζ s)) (f (rad ζ δ₂)) < ε₀ := by
    have hL1 : 1 < L := by rw [hLdef]; exact_mod_cast Nat.one_lt_pow hk₁0 (by omega)
    intro ζ h s h1 h2
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (δ₂ / s) hL1
    refine hT j ζ h s ?_ h2
    rw [div_lt_iff₀ h1] at hj
    rw [div_le_iff₀ (by positivity)]; linarith
  -- Step 4: hence it is as short as we like
  have hC : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ s, 0 < s → s ≤ δ → dist (f (rad ζ s)) (f (rad ζ δ)) < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := Hr ε hε
    refine ⟨δ₂ / (n ^ k : ℕ), div_pos hδ₂ (hn0 k), fun ζ h s h1 h2 => ?_⟩
    have h3 := hk k le_rfl ζ h (s * (n ^ k : ℕ)) δ₂ δ₂ (mul_pos h1 (hn0 k)) ((le_div_iff₀ (hn0 k)).1 h2) hδ₂ hδ₂c
      fun u hu => hT' _ (hζ h k) u ((mul_pos h1 (hn0 k)).trans_le hu.1) hu.2
    rwa [mul_div_cancel_right₀ _ (hn0 k).ne'] at h3
  -- Step 5: the limit
  intro ζ h
  have hne : NeBot (𝓝[Metric.ball 0 1] ζ) := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_ball _ one_ne_zero]; simp [h]
  have hcau : Cauchy (map f (𝓝[Metric.ball 0 1] ζ)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, h1⟩ := hC (ε / 4) (by positivity)
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (h ▸ one_pos)
    have h2 : ContinuousAt (fun z : ℂ => f (rad (z / ‖z‖) δ)) ζ := by
      have h3 : ContinuousAt (fun z : ℂ => rad (z / ‖z‖) δ) ζ :=
        (rad_cont.continuousAt (x := (ζ / ‖ζ‖, δ))).comp (f := fun z : ℂ => (z / (‖z‖ : ℂ), δ)) ((continuousAt_id.div
          (continuous_ofReal.comp continuous_norm).continuousAt (by simpa using hζ0)).prodMk continuousAt_const)
      refine ContinuousAt.comp (g := f) (hf.continuousAt (Metric.isOpen_ball.mem_nhds ?_)) h3
      exact rad_ball (by rw [h]; simpa using h) hδ
    have h4 : ∀ᶠ z in 𝓝[Metric.ball 0 1] ζ, dist (f z) (f (rad ζ δ)) < ε / 2 := by
      have h5 : ∀ᶠ z : ℂ in 𝓝 ζ, Real.exp (-δ) < ‖z‖ := by
        refine continuous_norm.continuousAt.eventually_const_lt ?_
        change _ < ‖ζ‖; rw [h, Real.exp_lt_one_iff]; linarith
      filter_upwards [nhdsWithin_le_nhds h5, nhdsWithin_le_nhds (Metric.tendsto_nhds.1 h2 (ε / 4) (by positivity)),
        self_mem_nhdsWithin] with z hz1 hz2 hz3
      have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz1
      have hzn : ‖z / (‖z‖ : ℂ)‖ = 1 := by rw [norm_div, norm_real, norm_norm, div_self hz0.ne']
      have hz4 : rad (z / ‖z‖) (-Real.log ‖z‖) = z := by
        rw [rad, neg_neg, Real.exp_log hz0, mul_div_cancel₀]; exact_mod_cast hz0.ne'
      have h6 := h1 _ hzn (-Real.log ‖z‖) (by linarith [Real.log_neg hz0 (mem_ball_zero_iff.1 hz3)])
        (by have := Real.log_lt_log (Real.exp_pos (-δ)) hz1; rw [Real.log_exp] at this; linarith)
      rw [hz4] at h6
      have h7 : f (rad (ζ / ‖ζ‖) δ) = f (rad ζ δ) := by rw [h, ofReal_one, div_one]
      rw [h7] at hz2
      linarith [dist_triangle (f z) (f (rad (z / ‖z‖) δ)) (f (rad ζ δ))]
    refine ⟨f '' {z | dist (f z) (f (rad ζ δ)) < ε / 2}, mem_of_superset (image_mem_map h4) subset_rfl, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    have hz : dist (f z) (f (rad ζ δ)) < ε / 2 := hz
    have hw : dist (f w) (f (rad ζ δ)) < ε / 2 := hw
    rw [dist_comm] at hw
    linarith [dist_triangle (f z) (f (rad ζ δ)) (f w)]
  exact cauchy_map_iff_exists_tendsto.1 hcau

/-- the recurrent critical points of an MS map: only `∞` -/
theorem not_recurrent (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hJ : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m)
    (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite) {a : ℂ} (ha : a = 0 ∨ a ∈ Crit lam n m) :
    (a : Sph) ∉ omegaSet (Rhat lam n m) (a : Sph) := by
  intro h
  have hit0 : ∀ k, 1 ≤ k → (Rhat lam n m)^[k] ((0 : ℂ) : Sph) = ∞ := fun k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty]
  have hf : (range fun k => (Rhat lam n m)^[k] (a : Sph)).Finite := by
    rcases ha with rfl | ha
    · refine (toFinite {((0 : ℂ) : Sph), ∞}).subset ?_
      rintro _ ⟨k, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (hit0 _ (by omega))
    · exact hfin a ha
  have hO : ((range fun k => (Rhat lam n m)^[k] (a : Sph)) \ {(a : Sph)})ᶜ ∈ 𝓝 (a : Sph) :=
    (hf.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨k, hk, hk1⟩ := ((mapClusterPt_iff_frequently.1 h _ hO).and_eventually (eventually_ge_atTop 1)).exists
  have hka : (Rhat lam n m)^[k] (a : Sph) = (a : Sph) := by
    by_contra hne; exact hk ⟨⟨k, rfl⟩, hne⟩
  rcases ha with rfl | ha
  · rw [hit0 k hk1] at hka; exact infty_ne_coe _ hka
  · exact lemma_2_8 hlam (by omega) hm hJ ha ha hk1 hka

/-- Mañé's theorem at the points of `β` -/
theorem mane_pt' (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hJc : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m)
    (hM : Mane) (hNI : NoIndifferent) (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite)
    {z : ℂ} (hz : (z : Sph) ∈ frontier (Bas lam n m)) : ∃ U ∈ 𝓝 (z : Sph), ∀ V ∈ 𝓝ˢ (diagonal Sph), ∃ k₀, ∀ k ≥ k₀,
      ∀ C ⊆ (Rhat lam n m)^[k] ⁻¹' U, IsPreconnected C → C ×ˢ C ⊆ V := by
  have hn1 : 1 ≤ n := le_trans one_le_two hn
  have hN : n + m ≠ 0 := (Nat.add_pos_left hn1 m).ne'
  have hrat := ratMap_eq (lam := lam) hlam hn1 hm
  obtain ⟨hmon, hdeg⟩ := poly_facts (lam := lam) hn1 m
  have hcop := coprime_PQ (n := n) (m := m) hlam
  have hcs := critSet_sub (lam := lam) hn1 hm
  have h1 := fun hf => hM _ _ n hn hmon (monic_X_pow m) hcop hdeg hf z
  have h2 := hNI _ _ n hn hmon (monic_X_pow m) hcop hdeg
  rw [hrat] at h1 h2
  have horb : ∀ c ∈ critSet (X ^ (n + m) + C lam) (X ^ m), (range fun k => (Rhat lam n m)^[k] c).Finite := by
    intro c hc
    rcases hcs c hc with rfl | ⟨a, rfl, ha | ha⟩
    · have : (range fun k => (Rhat lam n m)^[k] (∞ : Sph)) ⊆ {(∞ : Sph)} := by
        rintro _ ⟨k, rfl⟩; exact Rhat_iter_infty k
      exact (finite_singleton (∞ : Sph)).subset this
    · refine (toFinite {((0 : ℂ) : Sph), ∞}).subset ?_
      rintro _ ⟨k, rfl⟩
      rw [ha]
      cases k with
      | zero => exact Or.inl rfl
      | succ k => right; change (Rhat lam n m)^[k + 1] _ = _; rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty]
    · exact hfin a ha
  refine h1 horb (frontier_Bas_subset hlam hn hm hz) (fun k q hk hq hper => ?_) (fun c hc hrec => ?_)
  · rcases h2 horb z k hk hper with h3 | h3
    · rw [h3, zero_pow (Nat.one_le_iff_ne_zero.1 hq)]; exact zero_ne_one
    · intro h4
      have h5 := congrArg norm h4
      rw [norm_pow, norm_one] at h5
      exact (one_lt_pow₀ h3 (Nat.one_le_iff_ne_zero.1 hq)).ne' h5
  · rcases hcs c hc with rfl | ⟨a, rfl, ha⟩
    · intro h
      have hO : ({(∞ : Sph)}ᶜ : Set Sph) ∈ 𝓝 (z : Sph) := isOpen_compl_singleton.mem_nhds (coe_ne_infty _)
      obtain ⟨k, hk⟩ := (mapClusterPt_iff_frequently.1 h _ hO).exists
      exact hk (Rhat_iter_infty k)
    · exact absurd hrec (not_recurrent hlam hn hm hJc hfin ha)

theorem mane_pt (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
    (hM : Mane) (hNI : NoIndifferent) (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite)
    {z : ℂ} (hz : (z : Sph) ∈ frontier (Bas lam n m)) : ∃ U ∈ 𝓝 (z : Sph), ∀ V ∈ 𝓝ˢ (diagonal Sph), ∃ k₀, ∀ k ≥ k₀,
      ∀ C ⊆ (Rhat lam n m)^[k] ⁻¹' U, IsPreconnected C → C ×ˢ C ⊆ V :=
  mane_pt' hlam hn hm (fun c hc => frontier_Bas_subset hlam hn hm (hG c hc)) hM hNI hfin hz

/-- closeness in a bounded part of the plane, expressed by a neighbourhood of the diagonal -/
theorem diag_nhds (ρ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ V ∈ 𝓝ˢ (diagonal Sph), ∀ a b : ℂ, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
    (rcp (a : Sph), rcp (b : Sph)) ∈ V → dist a b < η := by
  let Bad : Set (Sph × Sph) := (fun p : ℂ × ℂ => (rcp (p.1 : Sph), rcp (p.2 : Sph))) ''
    ((Metric.closedBall 0 ρ ×ˢ Metric.closedBall 0 ρ) ∩ {p | η ≤ dist p.1 p.2})
  have hBadc : IsClosed Bad := by
    refine (IsCompact.image ?_ ?_).isClosed
    · exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
        (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    · exact (rcp.continuous.comp (continuous_coe.comp continuous_fst)).prodMk (rcp.continuous.comp (continuous_coe.comp continuous_snd))
  refine ⟨Badᶜ, hBadc.isOpen_compl.mem_nhdsSet.2 ?_, fun a b ha hb h => ?_⟩
  · rintro ⟨p, q⟩ hpq ⟨⟨z, w⟩, ⟨-, hzw⟩, h⟩
    have hpq : p = q := hpq
    rw [Prod.mk.injEq] at h
    have h1 : z = w := coe_injective (rcp.injective (h.1.trans (hpq.trans h.2.symm)))
    have hzw : η ≤ dist z w := hzw
    rw [h1, dist_self] at hzw; linarith
  · by_contra h4
    exact h ⟨(a, b), ⟨⟨by simpa using ha, by simpa using hb⟩, not_lt.1 h4⟩, rfl⟩

/-- a disc coordinate which comes from the Böttcher coordinate: it is holomorphic in the open disc and normalised at `∞` -/
structure HolCoord (lam : ℂ) (n m : ℕ) (Φ : ℂ → Sph) : Prop extends DiscCoord lam n m Φ where
  hol : DifferentiableOn ℂ (fun z => low (rcp (Φ z))) (Metric.ball 0 1)
  norm : Tendsto (fun z => low (rcp (Φ z)) / z) (𝓝[≠] 0) (𝓝 1)

/-- **Lemmas 2.1(a) and 2.4 for MS maps**: the coordinate with its boundary values, without Carathéodory's theorem and without the
assumption that `β` is locally connected. -/
theorem exists_holCoord_J (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hJ : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m)
    (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite) : ∃ Φ, HolCoord lam n m Φ := by
  have hJc : ∀ c ∈ Crit lam n m, (c : Sph) ∉ basin lam n m := fun c hc => by
    have := hJ c hc
    rw [Julia, (isOpen_basin hlam hn hm).frontier_eq] at this; exact this.2
  obtain ⟨f, h1, h2, h0, hlim, himg, hconj⟩ := boettcher_disc' hB hlam hn hm fun c hc h => (hJc c hc) (connectedComponentIn_subset _ _ h)
  obtain ⟨hWo, hWB, hWf, h0cl, hbd⟩ := disc_facts hlam hn hm h1 h2 h0 himg hconj
  set W := f '' Metric.ball 0 1 with hW
  have hcl : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball 0 1) := by rw [closure_ball _ one_ne_zero]
  have hpow : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ k : ℕ, z ^ n ^ k ∈ Metric.ball (0 : ℂ) 1 := fun z hz k => by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) (pow_ne_zero _ (by omega))
  have hit : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, (Rhat lam n m)^[k] (rcp (f z)) = rcp (f (z ^ n ^ k)) := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ k ih => intro z hz; rw [iterate_succ_apply', ih z hz, hconj _ (hpow z hz k), ← pow_mul, ← pow_succ]
  obtain ⟨ρ, hρ⟩ := hbd.subset_closedBall 0
  have hlam' : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∃ y, Tendsto f (𝓝[Metric.ball 0 1] ζ) (𝓝 y) := by
    refine landing hn h1.continuousOn (K := frontier W) (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hbd.closure.subset frontier_subset_closure)) ?_ ?_
    · intro N hN hKN
      have hc : IsCompact (closure W \ N) := (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbd.closure).diff hN
      have hopen : ∀ r : Iio (1 : ℝ), IsOpen (f '' Metric.ball 0 r) := fun r =>
        open_image h1 h2 _ (Metric.ball_subset_ball r.2.le) Metric.isOpen_ball
      have : Nonempty (Iio (1 : ℝ)) := ⟨⟨0, mem_Iio.2 one_pos⟩⟩
      obtain ⟨r, hr⟩ := hc.elim_directed_cover (fun r : Iio (1 : ℝ) => f '' Metric.ball 0 r) hopen (by
        rintro w ⟨hw1, hw2⟩
        have hw : w ∈ W := by
          by_contra h; exact hw2 (hKN (by rw [hWo.frontier_eq]; exact ⟨hw1, h⟩))
        obtain ⟨z, hz, rfl⟩ := hw
        obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 hz)
        exact mem_iUnion.2 ⟨⟨r, hr2⟩, z, mem_ball_zero_iff.2 hr1, rfl⟩) (by
        intro a b
        exact ⟨max a b, image_mono (Metric.ball_subset_ball (le_max_left a.1 b.1)), image_mono (Metric.ball_subset_ball (le_max_right a.1 b.1))⟩)
      refine ⟨r, r.2, fun z hz hrz => ?_⟩
      by_contra h
      obtain ⟨w, hw, h3⟩ := hr ⟨subset_closure ⟨z, hz, rfl⟩, h⟩
      have h4 := h2 (Metric.ball_subset_ball r.2.le hw) hz h3
      rw [h4, mem_ball_zero_iff] at hw; exact lt_asymm hw hrz
    · intro x hx
      have hx1 := (hWf x).1 hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        have h3 : (∞ : Sph) ∈ frontier (Bas lam n m) := by rw [← rcp_zero]; exact hx1
        rw [(isOpen_Bas hlam hn hm).frontier_eq] at h3
        exact h3.2 (mem_connectedComponentIn infty_mem_basin)
      rw [rcp_coe hx0] at hx1
      obtain ⟨U, hU, hUV⟩ := mane_pt' hlam hn hm hJ hM hNI hfin hx1
      have hcont : Continuous fun z : ℂ => rcp (z : Sph) := rcp.continuous.comp continuous_coe
      refine ⟨(fun z : ℂ => rcp (z : Sph)) ⁻¹' U, hcont.continuousAt.preimage_mem_nhds (by rw [rcp_coe hx0]; exact hU), fun η hη => ?_⟩
      obtain ⟨V, hV, hVd⟩ := diag_nhds ρ hη
      obtain ⟨k₀, hk₀⟩ := hUV V hV
      refine ⟨k₀, fun k hk C hC hCc hCU z hz w hw => ?_⟩
      refine hVd _ _ (mem_closedBall_zero_iff.1 (hρ ⟨z, hC hz, rfl⟩)) (mem_closedBall_zero_iff.1 (hρ ⟨w, hC hw, rfl⟩)) ?_
      refine hk₀ k hk ((fun z => rcp (f z : Sph)) '' C) ?_ (hCc.image _ (hcont.comp_continuousOn (h1.continuousOn.mono hC)))
        ⟨⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
      rintro _ ⟨y, hy, rfl⟩
      change (Rhat lam n m)^[k] _ ∈ U
      rw [hit k y (hC hy)]; exact hCU y hy
  have hF : ContinuousOn (extendFrom (Metric.ball 0 1) f) (Metric.closedBall 0 1) := continuousOn_extendFrom hcl fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ⟨_, h1.continuousOn z (mem_ball_zero_iff.2 h)⟩
    · exact hlam' z h
  have hFf : EqOn (extendFrom (Metric.ball 0 1) f) f (Metric.ball 0 1) := fun z hz => extendFrom_eq (subset_closure hz) (h1.continuousOn z hz)
  refine ⟨_, discCoord_of_ext' hlam hn hm h1 h2 h0 himg hconj hlim hF hFf, ?_, ?_⟩
  · refine h1.congr fun z hz => ?_
    rw [rcp_rcp, low_coe, hFf hz]
  · refine hlim.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz
    rw [rcp_rcp, low_coe, hFf hz]

/-- the case of MS maps -/
theorem exists_holCoord_ms (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
    (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite) : ∃ Φ, HolCoord lam n m Φ :=
  exists_holCoord_J hB hM hNI hlam hn hm (fun c hc => frontier_Bas_subset hlam hn hm (hG c hc)) hfin

theorem exists_discCoord_ms (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
    (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite) : ∃ Φ, DiscCoord lam n m Φ := by
  obtain ⟨Φ, h⟩ := exists_holCoord_ms hB hM hNI hlam hn hm hG hfin
  exact ⟨Φ, h.toDiscCoord⟩

/-- `β` is locally connected as soon as the coordinate extends continuously to the closed disc. -/
theorem DiscCoord.locallyConnected {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) : LocallyConnectedSpace (frontier (Bas lam n m)) := by
  have hc : Continuous fun θ : UnitAddCircle => Φ (ee θ) := D.cont.comp_continuous ee_cont fun θ => by
    rw [mem_closedBall_zero_iff, ee_norm]
  let q : UnitAddCircle → frontier (Bas lam n m) := fun θ => ⟨Φ (ee θ), D.bdry ▸ ⟨ee θ, by simp [ee_norm], rfl⟩⟩
  have hq : Continuous q := hc.subtype_mk _
  have hs : Surjective q := by
    rintro ⟨x, hx⟩
    rw [← D.bdry] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective ⟨z, hz⟩
    refine ⟨θ, Subtype.ext ?_⟩
    change Φ (ee θ) = Φ z
    rw [show ee θ = z from congrArg Subtype.val ((AddCircle.homeomorphCircle_apply one_ne_zero θ).symm.trans hθ)]
  have h1 : Topology.IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hs
  have h2 : Topology.IsQuotientMap fun s : ℝ => q (s : UnitAddCircle) := h1.comp (QuotientAddGroup.isQuotientMap_mk _)
  have := h2.locallyPathConnectedSpace
  infer_instance

end Gasket
