import Gasket.Pcf
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The Julia set of a postcritically finite map has area zero

Let `z` be off the critical orbits. The points `x` with `f^k(x)` near `z` have finite total area (summed over `k`): by the distortion theorem each
pullback of the disc has at most a constant times the area of the pullback of a small disc `V` in the basin of `∞`, which is chosen so that its
pullbacks are disjoint. By the lemma of Borel and Cantelli almost every orbit in the Julia set converges to the critical orbits,
and there it ends in a repelling cycle after finitely many steps.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric MeasureTheory
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

/-- near a point of the basin the late iterates are large -/
theorem RatData.late_large (D : RatData P Q n) {x : Sph} (hx : x ∈ ratBasin P Q) (M : ℝ) :
    ∃ j₀, ∀ᶠ y in 𝓝 x, ∀ j ≥ j₀, (ratMap P Q)^[j] y ∈ nbInf M := by
  obtain ⟨K, hK, -, hinv⟩ := D.exists_trap_ge M
  have h1 : ∀ᶠ k in atTop, (ratMap P Q)^[k] x ∈ nbInf K :=
    (show Tendsto _ _ _ from hx).eventually ((isOpen_nbInf K).mem_nhds (infty_mem_nbInf K))
  obtain ⟨j₀, hj⟩ := h1.exists
  refine ⟨j₀, ?_⟩
  filter_upwards [(D.ratMap_continuous.iterate j₀).continuousAt.eventually ((isOpen_nbInf K).mem_nhds hj)] with y hy j hjj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjj
  rw [add_comm, iterate_add_apply]
  have h2 := hinv i _ hy
  generalize (ratMap P Q)^[i] ((ratMap P Q)^[j₀] y) = w at h2
  induction w using OnePoint.rec with
  | infty => exact infty_mem_nbInf M
  | coe w => rw [coe_mem_nbInf] at h2 ⊢; linarith

/-- **Wandering discs**: a finite point of the basin has a disc which never returns -/
theorem RatData.wandering (D : RatData P Q n) {y : ℂ} (hy : (y : Sph) ∈ ratBasin P Q) :
    ∃ ρ > 0, ∀ ρ' ≤ ρ, ∀ x ∈ ball y ρ', ∀ j, 1 ≤ j → ∀ w ∈ ball y ρ', (ratMap P Q)^[j] (x : Sph) ≠ (w : Sph) := by
  obtain ⟨j₀, hj₀⟩ := D.late_large hy (‖y‖ + 1)
  have hne : ∀ j, 1 ≤ j → (ratMap P Q)^[j] (y : Sph) ≠ y := by
    intro j hj h
    have h2 : ∀ k, (ratMap P Q)^[j * k] (y : Sph) = y := fun k => by rw [iterate_mul]; exact iterate_fixed h k
    have h3 : Tendsto (fun k => (ratMap P Q)^[j * k] (y : Sph)) atTop (𝓝 ∞) := (show Tendsto _ _ _ from hy).comp (tendsto_id.const_mul_atTop' hj)
    simp only [h2] at h3
    exact coe_ne_infty _ (tendsto_nhds_unique tendsto_const_nhds h3)
  -- the finitely many early iterates
  have hearly : ∀ j, ∃ r > 0, 1 ≤ j → ∀ x ∈ ball y r, ∀ w ∈ ball y r, (ratMap P Q)^[j] (x : Sph) ≠ (w : Sph) := by
    intro j
    by_cases hj : 1 ≤ j
    · have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (y, y), (ratMap P Q)^[j] (p.1 : Sph) ≠ (p.2 : Sph) :=
        (isOpen_ne_fun ((D.ratMap_continuous.iterate j).comp (continuous_coe.comp continuous_fst)) (continuous_coe.comp continuous_snd)).mem_nhds (hne j hj)
      obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
      refine ⟨r, hr, fun _ x hx w hw => h2 (x, w) ?_⟩
      rw [← ball_prod_same]; exact ⟨hx, hw⟩
    · exact ⟨1, one_pos, fun h => absurd h hj⟩
  choose r hr hrj using hearly
  have hlate : ∀ᶠ x : ℂ in 𝓝 y, ∀ j ≥ j₀, (ratMap P Q)^[j] (x : Sph) ∈ nbInf (‖y‖ + 1) := (continuous_coe.tendsto y).eventually hj₀
  obtain ⟨r', hr', h3⟩ := Metric.eventually_nhds_iff_ball.1 hlate
  obtain ⟨r'', hr'', h4⟩ : ∃ r'' > 0, ∀ j < j₀, r'' ≤ r j := by
    rcases Nat.eq_zero_or_pos j₀ with h | h
    · exact ⟨1, one_pos, fun j hj => by omega⟩
    · have hne : (Finset.range j₀).Nonempty := ⟨0, Finset.mem_range.2 h⟩
      refine ⟨(Finset.range j₀).inf' hne r, (Finset.lt_inf'_iff _).2 fun j _ => hr j, fun j hj => Finset.inf'_le _ (Finset.mem_range.2 hj)⟩
  refine ⟨min (min r' r'') 1, by positivity, fun ρ' hρ' x hx j hj w hw he => ?_⟩
  have e1 : ρ' ≤ r' := hρ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ρ' ≤ r'' := hρ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ρ' ≤ 1 := hρ'.trans (min_le_right _ _)
  rcases lt_or_ge j j₀ with h | h
  · exact hrj j hj x (ball_subset_ball (e2.trans (h4 j h)) hx) w (ball_subset_ball (e2.trans (h4 j h)) hw) he
  · have h5 := h3 x (ball_subset_ball e1 hx) j h
    rw [he, coe_mem_nbInf] at h5
    have h6 := norm_le_norm_add_norm_sub' w y
    rw [mem_ball, dist_eq_norm] at hw
    linarith

/-- the area with multiplicity over a smaller disc is bounded by the area of the image of a small disc -/
theorem Branch.area_compare {z : ℂ} {ε : ℝ} {k : ℕ} {G : ℂ → ℂ} (B : Branch P Q z ε 1 k G) (D : RatData P Q n) (hε : 0 < ε) {v : ℂ} {ρ : ℝ}
    (hv : ‖v‖ ≤ 1 / 2) (hρ : 0 < ρ) (hvρ : ball v ρ ⊆ ball 0 1) :
    volume (G '' ball 0 (1 / 2)) ≤ ENNReal.ofReal (KK ^ 8 / ρ ^ 2) * volume (ball (0 : ℂ) (1 / 2)) * volume (G '' ball v ρ) := by
  have hhalf : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hinj := B.injOn hε
  have hval : ValLe G (ball v ρ) 1 := by
    intro w
    refine Set.encard_le_one_iff.2 fun a b ha hb => hinj (hvρ ha.1) (hvρ hb.1) ?_
    exact (ha.2 : G a = w).trans (hb.2 : G b = w).symm
  have h1 := lintegral_image_le isOpen_ball (B.d.mono hhalf) fun _ => 1
  rw [setLIntegral_one] at h1
  have h2 : ∫⁻ s in ball (0 : ℂ) (1 / 2), ‖deriv G s‖ₑ ^ 2 * 1 ≤ ∫⁻ _ in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (KK ^ 8) * ‖deriv G v‖ₑ ^ 2 := by
    refine setLIntegral_mono' measurableSet_ball fun s hs => ?_
    rw [mul_one]
    have h3 := distort B.d hinj (fun s hs => B.deriv_ne D hε hs) (mem_ball_zero_iff.1 hs).le hv
    have h4 : ‖deriv G s‖ ^ 2 ≤ KK ^ 8 * ‖deriv G v‖ ^ 2 := by
      calc ‖deriv G s‖ ^ 2 ≤ (KK ^ 4 * ‖deriv G v‖) ^ 2 := by gcongr
        _ = _ := by ring
    calc ‖deriv G s‖ₑ ^ 2 = ENNReal.ofReal (‖deriv G s‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal (KK ^ 8 * ‖deriv G v‖ ^ 2) := ENNReal.ofReal_le_ofReal h4
      _ = _ := by rw [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans KK_ge) _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [setLIntegral_const] at h2
  have h5 := (area_mean hρ ((B.d.deriv isOpen_ball).mono hvρ)).trans (area_le_mul isOpen_ball (B.d.mono hvρ) hval)
  rw [Nat.cast_one, one_mul] at h5
  have h6 : ‖deriv G v‖ₑ ^ 2 ≤ ENNReal.ofReal (1 / ρ ^ 2) * volume (G '' ball v ρ) := by
    calc ‖deriv G v‖ₑ ^ 2 = ENNReal.ofReal (1 / ρ ^ 2) * (ENNReal.ofReal (ρ ^ 2) * ‖deriv G v‖ₑ ^ 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  refine h1.trans (h2.trans ?_)
  calc ENNReal.ofReal (KK ^ 8) * ‖deriv G v‖ₑ ^ 2 * volume (ball (0 : ℂ) (1 / 2))
      ≤ ENNReal.ofReal (KK ^ 8) * (ENNReal.ofReal (1 / ρ ^ 2) * volume (G '' ball v ρ)) * volume (ball (0 : ℂ) (1 / 2)) := by gcongr
    _ = ENNReal.ofReal (KK ^ 8 / ρ ^ 2) * volume (ball (0 : ℂ) (1 / 2)) * volume (G '' ball v ρ) := by
        rw [div_eq_mul_one_div (KK ^ 8), ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans KK_ge) _)]; ring

/-- a set of the plane, pulled back by an iterate -/
def pull (P Q : ℂ[X]) (k : ℕ) (U : Set ℂ) : Set ℂ := {x : ℂ | (ratMap P Q)^[k] (x : Sph) ∈ ((↑) : ℂ → Sph) '' U}

theorem RatData.isOpen_pull (D : RatData P Q n) (k : ℕ) {U : Set ℂ} (hU : IsOpen U) : IsOpen (pull P Q k U) :=
  (isOpen_image_coe.2 hU).preimage ((D.ratMap_continuous.iterate k).comp continuous_coe)

/-- **The points which come close to `z`** have finite total area. -/
theorem Pcf.sum_area (D : Pcf P Q n) {z : ℂ} (hz : (z : Sph) ∈ frontier (ratBasin P Q)) (hzc : (z : Sph) ∉ critOrbits P Q) :
    ∃ r > 0, ∑' k, volume (pull P Q k (ball z r)) ≠ ⊤ := by
  have DR := D.toRatData
  obtain ⟨ε, hε, hdisc⟩ := D.exists_disc_one hzc
  have hd : Disc P Q z ε 1 := hdisc ε hε le_rfl
  refine ⟨ε / 2, by positivity, ?_⟩
  -- a point of the basin in the disc
  obtain ⟨-, ⟨y, hy, rfl⟩, hyb⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ (isOpen_image_coe.2 (isOpen_ball (x := z) (ε := ε / 4)))
    ⟨z, mem_ball_self (by positivity), rfl⟩
  obtain ⟨ρ₀, hρ₀, hwand⟩ := DR.wandering hyb
  set v : ℂ := (y - z) / ε with hv
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hyv : z + ε * v = y := by rw [hv]; field_simp; ring
  have hv1 : ‖v‖ ≤ 1 / 4 := by
    rw [mem_ball, dist_eq_norm] at hy
    rw [hv, norm_div, norm_real, Real.norm_of_nonneg hε.le, div_le_iff₀ hε]; linarith
  set ρ : ℝ := min (ρ₀ / ε) (1 / 4) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hvρ : ball v ρ ⊆ ball 0 1 := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hs
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' s v
    linarith [min_le_right (ρ₀ / ε) (1 / 4 : ℝ)]
  have hVρ : ∀ s ∈ ball v ρ, z + ε * s ^ 1 ∈ ball y (ε * ρ) := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hs ⊢
    rw [← hyv, pow_one, show z + ε * s - (z + ε * v) = ε * (s - v) by ring, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    exact mul_lt_mul_of_pos_left hs hε
  have hερ : ε * ρ ≤ ρ₀ := by
    calc ε * ρ ≤ ε * (ρ₀ / ε) := mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le
      _ = ρ₀ := by field_simp
  -- the pullbacks of the small disc are disjoint
  set W : ℕ → Set ℂ := fun k => pull P Q k (ball y (ε * ρ)) with hW
  have hWd : Pairwise (Disjoint on W) := by
    have h1 : ∀ i j, i < j → Disjoint (W i) (W j) := by
      intro i j hij
      refine Set.disjoint_left.2 ?_
      rintro x ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
      refine hwand _ hερ a ha (j - i) (by omega) b hb ?_
      rw [ha', hb', ← iterate_add_apply]; congr 2; omega
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact h1 i j h
    · exact (h1 j i h).symm
  obtain ⟨M, hM⟩ := branch_bound DR (‖y‖ + ε * ρ)
  have hWb : ⋃ k, W k ⊆ closedBall 0 M := by
    refine iUnion_subset fun k x hx => ?_
    obtain ⟨a, ha, ha'⟩ := hx
    refine mem_closedBall_zero_iff.2 (hM x a k ?_ ha'.symm)
    have := norm_le_norm_add_norm_sub' a y
    rw [mem_ball, dist_eq_norm] at ha
    linarith
  have hWm : ∀ k, MeasurableSet (W k) := fun k => (DR.isOpen_pull k isOpen_ball).measurableSet
  have hWsum : ∑' k, volume (W k) ≠ ⊤ := by
    rw [← measure_iUnion hWd hWm]
    exact ((measure_mono hWb).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  -- one level
  set C : ENNReal := ENNReal.ofReal (KK ^ 8 / ρ ^ 2) * volume (ball (0 : ℂ) (1 / 2)) with hC
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have key : ∀ k, volume (pull P Q k (ball z (ε / 2))) ≤ C * volume (W k) := by
    intro k
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hG : ∀ x : {x : ℂ | (ratMap P Q)^[k] (x : Sph) = z}, ∃ G, Branch P Q z ε 1 k G ∧ G 0 = x := fun x =>
      hd.ex k 0 h0 x (by rw [show (ratMap P Q)^[k] ((x : ℂ) : Sph) = z from x.2]; simp)
    choose G hG hG0 using hG
    have hfin := (DR.fibre_finite k z).to_subtype
    have hcount : Countable {x : ℂ | (ratMap P Q)^[k] (x : Sph) = z} := Finite.to_countable
    have hcov : pull P Q k (ball z (ε / 2)) ⊆ ⋃ x, G x '' ball 0 (1 / 2) := by
      rintro y' ⟨w, hw, hwy⟩
      have hs1 : (w - z) / ε ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_eq_norm] at hw
        rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hε.le, div_lt_one hε]; linarith
      obtain ⟨G', B', h1⟩ := hd.ex k ((w - z) / ε) hs1 y' (by
        rw [← hwy, coe_eq, pow_one]; field_simp; ring)
      have hx : (ratMap P Q)^[k] (G' 0 : Sph) = z := by rw [B'.e 0 h0]; simp
      refine mem_iUnion.2 ⟨⟨G' 0, hx⟩, ?_⟩
      have h2 : y' ∈ G ⟨G' 0, hx⟩ '' ball 0 1 := by
        rw [(hG ⟨G' 0, hx⟩).image_eq DR hε one_pos B' ⟨G' 0, ⟨0, h0, hG0 _⟩, ⟨0, h0, rfl⟩⟩]
        exact ⟨_, hs1, h1⟩
      refine (hG ⟨G' 0, hx⟩).contains DR hε one_pos (by norm_num) (by norm_num) (A := {y'}) isPreconnected_singleton ?_ ⟨y', rfl, h2⟩ rfl
      rintro _ rfl
      exact ⟨w, by rw [pow_one]; convert hw using 1; ring, hwy.symm⟩
    have hdisj : Pairwise (Disjoint on fun x => G x '' ball v ρ) := by
      intro x x' hne
      refine Set.disjoint_left.2 fun a ha ha' => hne ?_
      have h1 := (hG x).image_eq DR hε one_pos (hG x') ⟨a, image_mono hvρ ha, image_mono hvρ ha'⟩
      have h2 := (hG x).centre hε one_pos (hG x') (h1 ▸ ⟨0, h0, rfl⟩)
      rw [hG0, hG0] at h2
      exact (Subtype.ext h2).symm
    calc volume (pull P Q k (ball z (ε / 2))) ≤ ∑' x, volume (G x '' ball 0 (1 / 2)) := (measure_mono hcov).trans (measure_iUnion_le _)
      _ ≤ ∑' x, C * volume (G x '' ball v ρ) := ENNReal.tsum_le_tsum fun x => (hG x).area_compare DR hε (hv1.trans (by norm_num)) hρ0 hvρ
      _ = C * volume (⋃ x, G x '' ball v ρ) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hdisj fun x => ((hG x).isOpen_image hε one_pos isOpen_ball hvρ).measurableSet]
      _ ≤ C * volume (W k) := by
          gcongr
          refine iUnion_subset fun x => ?_
          rintro _ ⟨s, hs, rfl⟩
          exact ⟨_, hVρ s hs, ((hG x).e s (hvρ hs)).symm⟩
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hCt hWsum) ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum key

/-! ### Orbits which converge to the critical orbits -/

/-- points of the Julia set are not superattracting -/
theorem RatData.multiplier_ne_zero (D : RatData P Q n) {p : ℂ} (hp : (p : Sph) ∈ frontier (ratBasin P Q)) {q : ℕ} (hq : 1 ≤ q)
    (hper : (ratMap P Q)^[q] (p : Sph) = p) : deriv (fun w : ℂ => low ((ratMap P Q)^[q] (w : Sph))) p ≠ 0 := by
  intro h0
  set φ : ℂ → ℂ := fun w => low ((ratMap P Q)^[q] (w : Sph)) with hφ
  have hpn : (ratMap P Q)^[q] (p : Sph) ≠ ∞ := by rw [hper]; exact coe_ne_infty _
  have hφp : φ p = p := by change low _ = p; rw [hper, low_coe]
  have hd : HasDerivAt φ 0 p := h0 ▸ (D.iter_analytic q hpn).differentiableAt.hasDerivAt
  have h1 : ∀ᶠ w in 𝓝 p, ‖φ w - p‖ ≤ 1 / 2 * ‖w - p‖ := by
    have := (hasDerivAt_iff_isLittleO.1 hd).def (show (0 : ℝ) < 1 / 2 by norm_num)
    simpa [hφp] using this
  have h2 : ∀ᶠ w : ℂ in 𝓝 p, (ratMap P Q)^[q] (w : Sph) ≠ ∞ :=
    (((D.ratMap_continuous.iterate q).comp continuous_coe).continuousAt).eventually (isOpen_ne.mem_nhds hpn)
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  obtain ⟨-, ⟨x, hx, rfl⟩, hxb⟩ := mem_closure_iff.1 (frontier_subset_closure hp) _ (isOpen_image_coe.2 (isOpen_ball (x := p) (ε := r)))
    ⟨p, mem_ball_self hr, rfl⟩
  have h4 : ∀ k, ∃ w ∈ ball p r, (ratMap P Q)^[q * k] (x : Sph) = (w : Sph) := by
    intro k
    induction k with
    | zero => exact ⟨x, hx, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw, h5⟩ := ih
      refine ⟨φ w, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm] at hw ⊢
        refine ((h3 w (by rw [mem_ball, dist_eq_norm]; exact hw)).1).trans_lt ?_
        linarith [norm_nonneg (w - p)]
      · rw [Nat.mul_succ, add_comm, iterate_add_apply, h5]
        exact (coe_low (h3 w hw).2).symm
  have h5 : Tendsto (fun k => (ratMap P Q)^[q * k] (x : Sph)) atTop (𝓝 ∞) := (show Tendsto _ _ _ from hxb).comp (tendsto_id.const_mul_atTop' hq)
  obtain ⟨k, hk⟩ := (h5.eventually ((isOpen_nbInf (‖p‖ + r)).mem_nhds (infty_mem_nbInf _))).exists
  obtain ⟨w, hw, h6⟩ := h4 k
  have hk : (ratMap P Q)^[q * k] (x : Sph) ∈ nbInf (‖p‖ + r) := hk
  rw [h6, coe_mem_nbInf] at hk
  have := norm_le_norm_add_norm_sub' w p
  rw [mem_ball, dist_eq_norm] at hw
  linarith

/-- an orbit which converges to a repelling periodic point lands there -/
theorem Pcf.landing (D : Pcf P Q n) {p : ℂ} (hp : (p : Sph) ∈ frontier (ratBasin P Q)) {q : ℕ} (hq : 1 ≤ q)
    (hper : (ratMap P Q)^[q] (p : Sph) = p) {u : ℕ → ℂ} (hu : ∀ j, (ratMap P Q)^[q] (u j : Sph) = u (j + 1)) (hlim : Tendsto u atTop (𝓝 p)) :
    ∃ j, u j = p := by
  have DR := D.toRatData
  set φ : ℂ → ℂ := fun w => low ((ratMap P Q)^[q] (w : Sph)) with hφ
  have hpn : (ratMap P Q)^[q] (p : Sph) ≠ ∞ := by rw [hper]; exact coe_ne_infty _
  have hφp : φ p = p := by change low _ = p; rw [hper, low_coe]
  have h1 : 1 < ‖deriv φ p‖ := by
    have h2 := noIndifferent P Q n D.hn D.hP D.hQ D.hco D.hdeg D.hfin p q hq hper
    exact h2.resolve_left (DR.multiplier_ne_zero hp hq hper)
  obtain ⟨c, hc1, hc2⟩ := exists_between h1
  have hd : HasDerivAt φ (deriv φ p) p := (DR.iter_analytic q hpn).differentiableAt.hasDerivAt
  have h2 : ∀ᶠ w in 𝓝 p, c * ‖w - p‖ ≤ ‖φ w - p‖ := by
    have := (hasDerivAt_iff_isLittleO.1 hd).def (show (0 : ℝ) < ‖deriv φ p‖ - c by linarith)
    filter_upwards [this] with w hw
    rw [hφp, smul_eq_mul] at hw
    have h3 := norm_sub_norm_le ((w - p) * deriv φ p) ((w - p) * deriv φ p - (φ w - p))
    rw [sub_sub_cancel, norm_sub_rev _ (φ w - p), norm_mul] at h3
    nlinarith
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hlim.eventually h2)
  have h4 : ∀ i, c ^ i * ‖u j₀ - p‖ ≤ ‖u (j₀ + i) - p‖ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h5 := hj₀ (j₀ + i) (by omega)
      have h6 : φ (u (j₀ + i)) = u (j₀ + i + 1) := by change low _ = _; rw [hu, low_coe]
      rw [h6] at h5
      calc c ^ (i + 1) * ‖u j₀ - p‖ = c * (c ^ i * ‖u j₀ - p‖) := by ring
        _ ≤ c * ‖u (j₀ + i) - p‖ := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := h5
  refine ⟨j₀, ?_⟩
  by_contra hne
  have hpos : 0 < ‖u j₀ - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h5 : Tendsto (fun i => c ^ i * ‖u j₀ - p‖) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt hc1).atTop_mul_const hpos
  have h6 : Tendsto (fun i => ‖u (j₀ + i) - p‖) atTop (𝓝 0) := by
    have := ((hlim.comp (tendsto_add_atTop_nat j₀)).sub_const p).norm
    simp only [sub_self, norm_zero] at this
    refine this.congr fun i => ?_
    simp [add_comm]
  exact not_tendsto_atTop_of_tendsto_nhds h6 (tendsto_atTop_mono h4 h5)

/-- the Julia set in the plane -/
def JJ (P Q : ℂ[X]) : Set ℂ := {z : ℂ | (z : Sph) ∈ frontier (ratBasin P Q)}

/-- the Julia set is closed, bounded, and mapped into itself -/
theorem RatData.JJ_facts (D : RatData P Q n) (hinv : ∀ x, x ∈ frontier (ratBasin P Q) → ratMap P Q x ∈ frontier (ratBasin P Q)) :
    IsCompact (JJ P Q) ∧ ∀ z ∈ JJ P Q, ∀ k, ∃ w ∈ JJ P Q, (ratMap P Q)^[k] (z : Sph) = w := by
  obtain ⟨K, -, hK, -⟩ := D.exists_trap_ge 0
  have hinf : (∞ : Sph) ∉ frontier (ratBasin P Q) := fun h => by
    rw [D.isOpen_ratBasin.frontier_eq] at h; exact h.2 infty_mem_ratBasin
  refine ⟨?_, fun z hz k => ?_⟩
  · refine (isCompact_closedBall (0 : ℂ) K).of_isClosed_subset (isClosed_frontier.preimage continuous_coe) fun z hz => ?_
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    have hz : (z : Sph) ∈ frontier (ratBasin P Q) := hz
    rw [D.isOpen_ratBasin.frontier_eq] at hz
    exact hz.2 (hK (coe_mem_nbInf.2 h))
  · have h1 : (ratMap P Q)^[k] (z : Sph) ∈ frontier (ratBasin P Q) := by
      induction k with
      | zero => exact hz
      | succ k ih => rw [iterate_succ_apply']; exact hinv _ ih
    obtain ⟨w, hw⟩ := ne_infty_iff_exists.1 (fun h => hinf (h ▸ h1) : (ratMap P Q)^[k] (z : Sph) ≠ ∞)
    exact ⟨w, by change (w : Sph) ∈ frontier (ratBasin P Q); rw [hw]; exact h1, hw.symm⟩

/-- an orbit in the Julia set which converges to a finite invariant set lands in it -/
theorem Pcf.lands (D : Pcf P Q n) {F : Set ℂ} (hF : F.Finite) (hFJ : F ⊆ JJ P Q) (hFf : ∀ p ∈ F, ∃ p' ∈ F, ratMap P Q (p : Sph) = p') {y : ℕ → ℂ}
    (hy : ∀ k, ratMap P Q (y k : Sph) = y (k + 1)) (hlim : ∀ O : Set ℂ, IsOpen O → F ⊆ O → ∀ᶠ k in atTop, y k ∈ O) : ∃ k, y k ∈ F := by
  have DR := D.toRatData
  choose! σ hσF hσ using hFf
  -- the distance of the points of `F`
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ p ∈ F, ∀ p' ∈ F, dist p p' < 2 * δ → p = p' := by
    have h1 : ∀ p ∈ F, ∃ r > 0, ∀ p' ∈ F, dist p' p < r → p' = p := fun p _ => by
      have h2 : (F \ {p})ᶜ ∈ 𝓝 p := hF.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 h2
      exact ⟨r, hr, fun p' hp' hd => by by_contra hne; exact h3 hd ⟨hp', hne⟩⟩
    choose! r hr hrF using h1
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
    · have hne' : hF.toFinset.Nonempty := hF.toFinset_nonempty.2 hne
      refine ⟨hF.toFinset.inf' hne' r / 2, half_pos ((Finset.lt_inf'_iff _).2 fun p hp => hr p (hF.mem_toFinset.1 hp)), fun p hp p' hp' hd => ?_⟩
      refine hrF p' hp' p hp (hd.trans_le ?_)
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact Finset.inf'_le _ (hF.mem_toFinset.2 hp')
  have hcont : ∀ p ∈ F, ∀ᶠ w : ℂ in 𝓝 p, ∀ w' : ℂ, ratMap P Q (w : Sph) = w' → dist w' (σ p) < δ := by
    intro p hp
    have h1 : ContinuousAt (fun w : ℂ => ratMap P Q (w : Sph)) p := (DR.ratMap_continuous.comp continuous_coe).continuousAt
    have h2 : ((↑) : ℂ → Sph) '' ball (σ p) δ ∈ 𝓝 (ratMap P Q (p : Sph)) := by
      rw [hσ p hp]; exact (isOpen_image_coe.2 isOpen_ball).mem_nhds ⟨_, mem_ball_self hδ, rfl⟩
    filter_upwards [h1 h2] with w hw w' hw'
    obtain ⟨a, ha, ha'⟩ := hw
    change (a : Sph) = ratMap P Q (w : Sph) at ha'
    rw [hw', coe_eq] at ha'
    exact ha' ▸ ha
  -- eventually the orbit follows an orbit in `F`
  have hnear : ∀ η > 0, ∀ᶠ k in atTop, ∃ p ∈ F, dist (y k) p < η := by
    intro η hη
    filter_upwards [hlim (⋃ p ∈ F, ball p η) (isOpen_biUnion fun _ _ => isOpen_ball) fun p hp => mem_iUnion₂.2 ⟨p, hp, mem_ball_self hη⟩] with k hk
    obtain ⟨p, hp, h1⟩ := mem_iUnion₂.1 hk
    exact ⟨p, hp, h1⟩
  have hO : ∀ᶠ k in atTop, ∃ p ∈ F, dist (y k) p < δ ∧ dist (y (k + 1)) (σ p) < δ := by
    choose! U hU using fun p hp => _root_.mem_nhds_iff.1 (hcont p hp)
    filter_upwards [hlim (⋃ p ∈ F, U p ∩ ball p δ) (isOpen_biUnion fun p hp => (hU p hp).2.1.inter isOpen_ball)
      fun p hp => mem_iUnion₂.2 ⟨p, hp, (hU p hp).2.2, mem_ball_self hδ⟩] with k hk
    obtain ⟨p, hp, h1, h2⟩ := mem_iUnion₂.1 hk
    exact ⟨p, hp, h2, (hU p hp).1 h1 _ (hy k)⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hO
  obtain ⟨p₀, hp₀, hp₁, -⟩ := hk₀ k₀ le_rfl
  have hσit : ∀ i, σ^[i] p₀ ∈ F := by
    intro i
    induction i with
    | zero => exact hp₀
    | succ i ih => rw [iterate_succ_apply']; exact hσF _ ih
  have hfol : ∀ i, dist (y (k₀ + i)) (σ^[i] p₀) < δ := by
    intro i
    induction i with
    | zero => exact hp₁
    | succ i ih =>
      obtain ⟨p, hp, h1, h2⟩ := hk₀ (k₀ + i) (by omega)
      have h3 : p = σ^[i] p₀ := hsep p hp _ (hσit i) (by linarith [dist_triangle_left p (σ^[i] p₀) (y (k₀ + i))])
      rw [iterate_succ_apply', ← h3]; exact h2
  have hconv : ∀ η > 0, ∀ᶠ i in atTop, dist (y (k₀ + i)) (σ^[i] p₀) < η := by
    intro η hη
    have h1 := (tendsto_add_atTop_nat k₀).eventually (hnear (min η δ) (lt_min hη hδ))
    filter_upwards [h1] with i hi
    rw [add_comm] at hi
    obtain ⟨p, hp, h2⟩ := hi
    have h3 : p = σ^[i] p₀ := hsep p hp _ (hσit i) (by
      linarith [dist_triangle_left p (σ^[i] p₀) (y (k₀ + i)), hfol i, h2.trans_le (min_le_right η δ)])
    rw [← h3]; exact h2.trans_le (min_le_left _ _)
  -- a periodic point
  obtain ⟨i, j, hij, he⟩ : ∃ i j, i < j ∧ σ^[i] p₀ = σ^[j] p₀ := by
    have h1 : ¬ Injective fun i => (⟨σ^[i] p₀, hσit i⟩ : F) := fun h => by
      have := hF.to_subtype
      exact not_injective_infinite_finite _ h
    simp only [Injective, Subtype.mk.injEq, not_forall] at h1
    obtain ⟨i, j, h2, h3⟩ := h1
    rcases lt_or_gt_of_ne h3 with h | h
    · exact ⟨i, j, h, h2⟩
    · exact ⟨j, i, h, h2.symm⟩
  set p := σ^[i] p₀ with hpdef
  set q := j - i with hq
  have hperσ : σ^[q] p = p := by rw [hpdef, ← iterate_add_apply, hq, Nat.sub_add_cancel hij.le]; exact he.symm
  have hit : ∀ l, ∀ a ∈ F, (ratMap P Q)^[l] (a : Sph) = (σ^[l] a : ℂ) ∧ σ^[l] a ∈ F := by
    intro l a ha
    induction l with
    | zero => exact ⟨rfl, ha⟩
    | succ l ih => rw [iterate_succ_apply', iterate_succ_apply', ih.1, hσ _ ih.2]; exact ⟨rfl, hσF _ ih.2⟩
  have hyit : ∀ l k, (ratMap P Q)^[l] (y k : Sph) = y (k + l) := by
    intro l k
    induction l with
    | zero => rfl
    | succ l ih => rw [iterate_succ_apply', ih, hy]; rfl
  obtain ⟨l, hl⟩ := D.landing (hFJ (hσit i)) (q := q) (by omega) (by rw [(hit q _ (hσit i)).1]; exact congrArg _ hperσ)
    (u := fun l => y (k₀ + i + q * l)) (fun l => by rw [hyit]; exact congrArg (fun k => (y k : Sph)) (by ring)) (by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (hconv η hη)
      refine ⟨l₀, fun l hl => ?_⟩
      have h1 := hl₀ (i + q * l) (by
        have : l ≤ q * l := Nat.le_mul_of_pos_left _ (by omega)
        omega)
      have h2 : σ^[i + q * l] p₀ = p := by
        rw [add_comm, iterate_add_apply, iterate_mul]; exact iterate_fixed hperσ l
      rwa [h2, ← add_assoc] at h1)
  exact ⟨_, hl ▸ hσit i⟩

/-- **The Julia set of a postcritically finite map has area zero.** -/
theorem Pcf.area_zero (D : Pcf P Q n) (hinv : ∀ x, x ∈ frontier (ratBasin P Q) → ratMap P Q x ∈ frontier (ratBasin P Q)) : volume (JJ P Q) = 0 := by
  have DR := D.toRatData
  obtain ⟨hJc, hJf⟩ := DR.JJ_facts hinv
  set F : Set ℂ := {z ∈ JJ P Q | (z : Sph) ∈ critOrbits P Q} with hFdef
  have hF : F.Finite := ((critOrbits_finite DR D.hfin).preimage coe_injective.injOn).subset fun z hz => hz.2
  -- the discs of the points off the critical orbits
  have h1 : ∀ z ∈ JJ P Q \ F, ∃ r > 0, ∑' k, volume (pull P Q k (ball z r)) ≠ ⊤ := fun z hz => D.sum_area hz.1 fun h => hz.2 ⟨hz.1, h⟩
  choose! r hr hrs using h1
  obtain ⟨t, htJ, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun z => ball z (r z)) (s := JJ P Q \ F)
    fun z hz => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (hr z hz))
  have hae : ∀ᵐ x : ℂ, ∀ z ∈ t, ∀ᶠ k in atTop, x ∉ pull P Q k (ball z (r z)) := by
    rw [ae_ball_iff htc]
    exact fun z hz => ae_eventually_notMem (hrs z (htJ hz))
  -- the points which land in `F`
  have hland : (⋃ k, {x : ℂ | ∃ p ∈ F, (ratMap P Q)^[k] (x : Sph) = (p : Sph)}).Countable := by
    refine countable_iUnion fun k => ?_
    refine ((hF.biUnion fun p _ => DR.fibre_finite k p).subset fun x hx => ?_).countable
    obtain ⟨p, hp, h⟩ := hx
    exact mem_iUnion₂.2 ⟨p, hp, h⟩
  have hae2 : ∀ᵐ x : ℂ, x ∉ ⋃ k, {x : ℂ | ∃ p ∈ F, (ratMap P Q)^[k] (x : Sph) = (p : Sph)} := measure_eq_zero_iff_ae_notMem.1 (hland.measure_zero _)
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae, hae2] with x hx hx2 hxJ
  apply hx2
  choose y hyJ hyx using hJf x hxJ
  have hstep : ∀ k, ratMap P Q (y k : Sph) = y (k + 1) := fun k => by rw [← hyx, ← hyx, iterate_succ_apply']
  have hFf : ∀ p ∈ F, ∃ p' ∈ F, ratMap P Q (p : Sph) = p' := by
    intro p hp
    obtain ⟨w, hw, h2⟩ := hJf p hp.1 1
    obtain ⟨c, hc, l, h3⟩ := hp.2
    exact ⟨w, ⟨hw, c, hc, l + 1, by rw [← h2, h3]; exact (iterate_succ_apply' _ _ _).symm⟩, h2⟩
  have hlim : ∀ O : Set ℂ, IsOpen O → F ⊆ O → ∀ᶠ k in atTop, y k ∈ O := by
    -- the rest of the Julia set is covered by finitely many of the discs
    intro O hO hFO
    have hK : IsCompact (JJ P Q \ O) := IsCompact.diff hJc hO
    obtain ⟨t', ht', ht'f, hcov'⟩ := hK.elim_finite_subcover_image (b := t) (c := fun z => ball z (r z)) (fun _ _ => isOpen_ball)
      fun z hz => hcov ⟨hz.1, fun h => hz.2 (hFO h)⟩
    have h2 : ∀ᶠ k in atTop, ∀ z ∈ t', x ∉ pull P Q k (ball z (r z)) := (eventually_all_finite ht'f).2 fun z hz => hx z (ht' hz)
    filter_upwards [h2] with k hk
    by_contra hnO
    obtain ⟨z, hz, h3⟩ := mem_iUnion₂.1 (hcov' ⟨hyJ k, hnO⟩)
    exact hk z hz ⟨y k, h3, (hyx k).symm⟩
  obtain ⟨k, hk⟩ := D.lands hF (fun z hz => hz.1) hFf hstep hlim
  exact mem_iUnion.2 ⟨k, y k, hk, hyx k⟩

end Gasket
