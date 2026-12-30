import Gasket.Gamma
import Gasket.ManeProof
import Gasket.AreaTools
import Gasket.Koebe

/-!
# Pullbacks of discs under postcritically finite maps

Let `f = P/Q` be postcritically finite. Every point `z` of the Julia set has a disc of radius `ε` whose pullbacks under `f^k` are the images
of the unit disc under holomorphic maps `G` with `f^k(G(s)) = z + ε s^N`. These images are disjoint, and `G` has valence at most `N`.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric MeasureTheory
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

/-- the maps to which the theorems of this file apply -/
structure Pcf (P Q : ℂ[X]) (n : ℕ) : Prop extends RatData P Q n where
  hfin : ∀ c ∈ critSet P Q, (range fun k => (ratMap P Q)^[k] c).Finite
  hrec : ∀ z : ℂ, (z : Sph) ∈ frontier (ratBasin P Q) → ∀ c ∈ critSet P Q, c ∈ omegaSet (ratMap P Q) c → (z : Sph) ∉ omegaSet (ratMap P Q) c

/-- `G` is a branch of `f^{-k}(z + ε s^N)` on the unit disc -/
structure Branch (P Q : ℂ[X]) (z : ℂ) (ε : ℝ) (N k : ℕ) (G : ℂ → ℂ) : Prop where
  d : DifferentiableOn ℂ G (ball 0 1)
  e : ∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[k] (G s : Sph) = ((z + ε * s ^ N : ℂ) : Sph)

/-- `z` has the disc of radius `ε`: there are all branches -/
structure Disc (P Q : ℂ[X]) (z : ℂ) (ε : ℝ) (N : ℕ) : Prop where
  hε : 0 < ε
  hN : 0 < N
  ex : ∀ k, ∀ s₁ ∈ ball (0 : ℂ) 1, ∀ x : ℂ, (ratMap P Q)^[k] (x : Sph) = ((z + ε * s₁ ^ N : ℂ) : Sph) → ∃ G, Branch P Q z ε N k G ∧ G s₁ = x

section exist

variable (D : RatData P Q n)
include D

theorem disc_aux (hfin : ∀ c ∈ critSet P Q, (range fun k => (ratMap P Q)^[k] c).Finite) {z : ℂ} {N : ℕ} (hN : 0 < N)
    (hdvd : ∀ k (x : Sph), (ratMap P Q)^[k] x = (z : Sph) → ∏ i ∈ Finset.range k, degS P Q ((ratMap P Q)^[i] x) ∣ N) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → Disc P Q z ε N := by
  obtain ⟨ε₀, hε₀, hav⟩ : ∃ ε > 0, ∀ w ∈ ball z ε, w ≠ z → (w : Sph) ∉ critOrbits P Q := by
    have h1 : ((fun a : ℂ => (a : Sph)) ⁻¹' critOrbits P Q \ {z}).Finite := ((critOrbits_finite D hfin).preimage coe_injective.injOn).sdiff
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl z (fun h => h.2 rfl)
    exact ⟨ε, hε, fun w hw hwz h => h2 hw ⟨h, hwz⟩⟩
  refine ⟨ε₀, hε₀, fun ε hε hεε => ⟨hε, hN, fun k s₁ hs₁ x hx => ?_⟩⟩
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨G, h1, h2, h3, -⟩ := all_branches D hN hε0 hdvd (fun s hs hs0 => hav _ (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hε.le]
    exact (mul_lt_of_lt_one_right hε (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hs) hN.ne')).trans_le hεε)
    fun h => by simp [hε.ne', hs0] at h) k s₁ hs₁ x hx
  exact ⟨G, ⟨h1, h2⟩, h3⟩

end exist

/-- discs at the points of the Julia set -/
theorem Pcf.exists_disc (D : Pcf P Q n) {z : ℂ} (hz : (z : Sph) ∈ frontier (ratBasin P Q)) :
    ∃ N, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → Disc P Q z ε N :=
  ⟨_, disc_aux D.toRatData D.hfin (Finset.prod_pos fun c _ => degS_pos D.toRatData c) fun _ _ hx => prod_dvd D.toRatData (D.hrec z hz) hx⟩

/-- unbranched discs away from the critical orbits -/
theorem Pcf.exists_disc_one (D : Pcf P Q n) {z : ℂ} (hz : (z : Sph) ∉ critOrbits P Q) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → Disc P Q z ε 1 := by
  refine disc_aux D.toRatData D.hfin one_pos fun k x hx => ?_
  rw [Finset.prod_eq_one]
  intro i hi
  refine degS_eq_one D.toRatData fun hc => hz ⟨_, hc, k - i, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel (Finset.mem_range.1 hi).le, hx]

theorem coe_eq {z w : ℂ} : (z : Sph) = (w : Sph) ↔ z = w := coe_injective.eq_iff

namespace Branch

variable {z : ℂ} {ε : ℝ} {N k : ℕ} {G : ℂ → ℂ}

/-- the image of a smaller disc is mapped onto a disc -/
theorem maps (B : Branch P Q z ε N k G) (hε : 0 < ε) (hN : 0 < N) {r : ℝ} (hr : r ≤ 1) {s : ℂ} (hs : s ∈ ball (0 : ℂ) r) :
    z + ε * s ^ N ∈ ball z (ε * r ^ N) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hε.le]
  gcongr
  exact mem_ball_zero_iff.1 hs

theorem isOpen_image (B : Branch P Q z ε N k G) (hε : 0 < ε) (hN : 0 < N) {U : Set ℂ} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) : IsOpen (G '' U) := by
  rcases (B.d.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | h2
  · exfalso
    have e1 := B.e 0 (mem_ball_self one_pos)
    have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by norm_num)
    have e2 := B.e (1 / 2) h12
    rw [hw _ (mem_ball_self one_pos)] at e1
    rw [hw _ h12, e1, coe_eq] at e2
    have h3 : (ε : ℂ) * (1 / 2) ^ N = 0 := by
      rw [zero_pow hN.ne'] at e2; linear_combination -e2
    have h4 : (ε : ℂ) * (1 / 2) ^ N ≠ 0 := mul_ne_zero (by exact_mod_cast hε.ne') (pow_ne_zero _ (by norm_num))
    exact h4 h3
  · exact h2 _ hU1 hU

/-- **The images are the components of the pullback** of the disc. -/
theorem contains (B : Branch P Q z ε N k G) (D : RatData P Q n) (hε : 0 < ε) (hN : 0 < N) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {A : Set ℂ} (hA : IsPreconnected A)
    (hAf : ∀ x ∈ A, ∃ w ∈ ball z (ε * r ^ N), (ratMap P Q)^[k] (x : Sph) = (w : Sph)) (hne : (A ∩ G '' ball 0 1).Nonempty) : A ⊆ G '' ball 0 r := by
  have hsolve : ∀ {s w : ℂ} {t : ℝ}, 0 ≤ t → s ∈ ball (0 : ℂ) 1 → (ratMap P Q)^[k] (G s : Sph) = (w : Sph) → w ∈ ball z (ε * t ^ N) → s ∈ ball (0 : ℂ) t := by
    intro s w t ht hs h1 h2
    rw [B.e s hs, coe_eq] at h1
    rw [← h1, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hε.le] at h2
    exact mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ N ht (lt_of_mul_lt_mul_left h2 hε.le))
  have hsub : A ⊆ G '' ball 0 1 := by
    refine hA.subset_of_closure_inter_subset (B.isOpen_image hε hN isOpen_ball subset_rfl) hne ?_
    rintro y ⟨hy1, hy2⟩
    obtain ⟨w, hw, hyw⟩ := hAf y hy2
    -- a smaller disc
    obtain ⟨t, ht0, ht1, hwt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ w ∈ ball z (ε * t ^ N) := by
      have h1 : Tendsto (fun t : ℝ => ε * t ^ N) (𝓝[<] 1) (𝓝 (ε * 1 ^ N)) := ((continuous_const.mul (continuous_pow N)).tendsto 1).mono_left nhdsWithin_le_nhds
      have h2 : dist w z < ε * 1 ^ N := (mem_ball.1 hw).trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr N) hε.le)
      obtain ⟨t, h3, h4, h5⟩ := ((h1.eventually (lt_mem_nhds h2)).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos))).exists
      exact ⟨t, h4.le, h5, h3⟩
    have hO : IsOpen {x : ℂ | (ratMap P Q)^[k] (x : Sph) ∈ ((↑) : ℂ → Sph) '' ball z (ε * t ^ N)} :=
      (isOpen_image_coe.2 isOpen_ball).preimage ((D.ratMap_continuous.iterate k).comp continuous_coe)
    have hyO : y ∈ {x : ℂ | (ratMap P Q)^[k] (x : Sph) ∈ ((↑) : ℂ → Sph) '' ball z (ε * t ^ N)} := ⟨w, hwt, hyw.symm⟩
    have h3 : y ∈ closure (G '' ball 0 1 ∩ {x : ℂ | (ratMap P Q)^[k] (x : Sph) ∈ ((↑) : ℂ → Sph) '' ball z (ε * t ^ N)}) := by
      rw [inter_comm]; exact hO.inter_closure ⟨hyO, hy1⟩
    have h4 : IsClosed (G '' closedBall 0 t) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (B.d.continuousOn.mono (closedBall_subset_ball ht1))).isClosed
    refine (image_mono (closedBall_subset_ball ht1)) (closure_minimal ?_ h4 h3)
    rintro _ ⟨⟨s, hs, rfl⟩, w', hw', h5⟩
    exact ⟨s, ball_subset_closedBall (hsolve ht0 hs h5.symm hw'), rfl⟩
  intro x hx
  obtain ⟨s, hs, rfl⟩ := hsub hx
  obtain ⟨w, hw, h1⟩ := hAf _ hx
  exact ⟨s, hsolve hr0.le hs h1 hw, rfl⟩

/-- two images which meet are equal -/
theorem image_eq (B : Branch P Q z ε N k G) (D : RatData P Q n) (hε : 0 < ε) (hN : 0 < N) {G' : ℂ → ℂ} (B' : Branch P Q z ε N k G')
    (hne : (G '' ball 0 1 ∩ G' '' ball 0 1).Nonempty) : G '' ball 0 1 = G' '' ball 0 1 := by
  have h1 : ∀ {G : ℂ → ℂ}, Branch P Q z ε N k G → ∀ x ∈ G '' ball 0 1, ∃ w ∈ ball z (ε * 1 ^ N), (ratMap P Q)^[k] (x : Sph) = (w : Sph) := by
    rintro G B _ ⟨s, hs, rfl⟩
    exact ⟨_, B.maps hε hN le_rfl hs, B.e s hs⟩
  have h2 : ∀ {G : ℂ → ℂ}, Branch P Q z ε N k G → IsPreconnected (G '' ball 0 1) := fun B =>
    (convex_ball _ _).isPreconnected.image _ B.d.continuousOn
  exact subset_antisymm (B'.contains D hε hN one_pos le_rfl (h2 B) (h1 B) hne) (B.contains D hε hN one_pos le_rfl (h2 B') (h1 B') (inter_comm _ _ ▸ hne))

/-- the centre is determined by the image -/
theorem centre (B : Branch P Q z ε N k G) (hε : 0 < ε) (hN : 0 < N) {G' : ℂ → ℂ} (B' : Branch P Q z ε N k G') (h : G' 0 ∈ G '' ball 0 1) : G' 0 = G 0 := by
  obtain ⟨s, hs, h1⟩ := h
  have h2 := B.e s hs
  rw [h1, B'.e 0 (mem_ball_self one_pos), coe_eq, zero_pow hN.ne', mul_zero, add_zero] at h2
  have h3 : (ε : ℂ) * s ^ N = 0 := by linear_combination -h2
  have h4 : s = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hε.ne'))
  rw [← h1, h4]

theorem valence (B : Branch P Q z ε N k G) (hε : 0 < ε) (hN : 0 < N) : ValLe G (ball 0 1) N := by
  intro w
  rcases (ball (0 : ℂ) 1 ∩ G ⁻¹' {w}).eq_empty_or_nonempty with h | ⟨s₀, hs₀, hw⟩
  · rw [h, encard_empty]; exact zero_le
  have h1 : ball (0 : ℂ) 1 ∩ G ⁻¹' {w} ⊆ ((nthRoots N (s₀ ^ N)).toFinset : Set ℂ) := by
    rintro s ⟨hs, hsw⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots hN]
    have h2 := B.e s hs
    have h3 : G s = G s₀ := (hsw : G s = w).trans (hw : G s₀ = w).symm
    rw [h3, B.e s₀ hs₀, coe_eq] at h2
    have h4 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    exact (mul_left_cancel₀ h4 (add_left_cancel h2)).symm
  refine (encard_le_encard h1).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  have h5 : (nthRoots N (s₀ ^ N)).toFinset.card ≤ N := (Multiset.toFinset_card_le _).trans (card_nthRoots N _)
  exact Nat.cast_le.2 h5

/-- an unbranched branch is injective and has no critical points -/
theorem injOn (B : Branch P Q z ε 1 k G) (hε : 0 < ε) : InjOn G (ball 0 1) := by
  intro s hs t ht h
  have h1 := B.e s hs
  rw [h, B.e t ht, coe_eq, pow_one, pow_one] at h1
  exact (mul_left_cancel₀ (by exact_mod_cast hε.ne' : (ε : ℂ) ≠ 0) (add_left_cancel h1)).symm

end Branch

/-- iterates of `P/Q` are holomorphic in the plane outside their poles -/
theorem RatData.iter_analytic (D : RatData P Q n) (k : ℕ) {z : ℂ} (h : (ratMap P Q)^[k] (z : Sph) ≠ ∞) :
    AnalyticAt ℂ (fun w : ℂ => low ((ratMap P Q)^[k] (w : Sph))) z := by
  induction k with
  | zero => exact analyticAt_id
  | succ k ih =>
    rw [iterate_succ_apply'] at h
    have h1 : (ratMap P Q)^[k] (z : Sph) ≠ ∞ := fun e => h (by rw [e, ratMap_infty])
    have h2 : Q.eval (low ((ratMap P Q)^[k] (z : Sph))) ≠ 0 := ratMap_ne_infty (by rwa [coe_low h1])
    have hP : AnalyticAt ℂ (fun w => P.eval w) (low ((ratMap P Q)^[k] (z : Sph))) := P.differentiable.analyticAt _
    have hQ : AnalyticAt ℂ (fun w => Q.eval w) (low ((ratMap P Q)^[k] (z : Sph))) := Q.differentiable.analyticAt _
    refine (AnalyticAt.comp (g := fun w => P.eval w / Q.eval w) (f := fun w : ℂ => low ((ratMap P Q)^[k] (w : Sph))) (hP.div hQ h2) (ih h1)).congr ?_
    have hc : ContinuousAt (fun w : ℂ => (ratMap P Q)^[k] (w : Sph)) z := ((D.ratMap_continuous.iterate k).comp continuous_coe).continuousAt
    have hQc : ContinuousAt (fun w : ℂ => Q.eval (low ((ratMap P Q)^[k] (w : Sph)))) z :=
      ContinuousAt.comp (g := fun w => Q.eval w) (f := fun w : ℂ => low ((ratMap P Q)^[k] (w : Sph))) hQ.continuousAt (ih h1).continuousAt
    filter_upwards [hc.eventually (isOpen_ne.mem_nhds h1), hQc.eventually_ne h2] with w hw1 hw2
    simp only [comp_apply]
    rw [iterate_succ_apply', ← coe_low hw1, ratMap_coe hw2, low_coe, low_coe]

theorem Branch.deriv_ne {z : ℂ} {ε : ℝ} {k : ℕ} {G : ℂ → ℂ} (B : Branch P Q z ε 1 k G) (D : RatData P Q n) (hε : 0 < ε) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) : deriv G s ≠ 0 := by
  intro h0
  have h1 : HasDerivAt G 0 s := h0 ▸ (B.d.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  have h2 := (D.iter_analytic k (z := G s) (by rw [B.e s hs]; exact coe_ne_infty _)).differentiableAt.hasDerivAt
  have h3 := (HasDerivAt.comp s h2 h1)
  rw [mul_zero] at h3
  have h4 : HasDerivAt (fun s : ℂ => z + ε * s ^ 1) ε s := by
    simpa using ((hasDerivAt_id s).const_mul (ε : ℂ)).const_add z
  have h5 : (fun s : ℂ => z + ε * s ^ 1) =ᶠ[𝓝 s] (fun w : ℂ => low ((ratMap P Q)^[k] (w : Sph))) ∘ G := by
    filter_upwards [isOpen_ball.mem_nhds hs] with t ht
    simp only [comp_apply]
    rw [B.e t ht, low_coe]
  have h6 := h4.unique (h3.congr_of_eventuallyEq h5)
  exact hε.ne' (by exact_mod_cast h6)

/-- the fibres of the iterates are finite -/
theorem RatData.fibre_finite (D : RatData P Q n) (k : ℕ) (z : ℂ) : {x : ℂ | (ratMap P Q)^[k] (x : Sph) = z}.Finite := by
  induction k generalizing z with
  | zero => exact (finite_singleton z).subset fun x hx => coe_injective hx
  | succ k ih =>
    have h1 : ({t : ℂ | P.eval t = z * Q.eval t}).Finite := by
      refine ((fibre P Q z).roots.toFinset.finite_toSet).subset fun t ht => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (fibre_spec D z).1, IsRoot, eval_fibre]
      exact sub_eq_zero.2 ht
    refine (h1.biUnion fun t _ => ih t).subset fun x hx => ?_
    have hx : (ratMap P Q)^[k + 1] (x : Sph) = z := hx
    rw [iterate_succ_apply'] at hx
    have h2 : (ratMap P Q)^[k] (x : Sph) ≠ ∞ := fun e => coe_ne_infty z (by rw [← hx, e, ratMap_infty])
    rw [← coe_low h2] at hx
    exact mem_iUnion₂.2 ⟨_, (ratMap_eq_coe.1 hx).2, (coe_low h2).symm⟩

end Gasket
