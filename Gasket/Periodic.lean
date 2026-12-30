import Gasket.PlaneSep
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Periodic Fatou components on which an iterate is invertible

Let `W ⊆ Ω` be bounded domains in the plane, `f` a holomorphic map of `W` onto itself and `g` a holomorphic map of `Ω` into itself which
inverts `f` on `W`. In the application `f` is an iterate of `R` and `g` is a branch of its inverse. We show in three steps that this is
impossible if `f` has only finitely many fixed points, if the limits of the `g^k` on some open set have empty interior, and if the
boundary of `Ω` is in the boundary of a basin of attraction disjoint from `W`:

* `limit_notMem`: the orbits in `W` accumulate only on the boundary of `Ω`;
* `tendsto_fixed`: so they converge to one fixed point `ζ` of `f` on that boundary;
* `no_periodic`: the multiplier `μ` of `ζ` cannot have `|μ| ≠ 1`; it cannot be `1`, because then the orbits come from an attracting petal and
  Schwarz's lemma for `g^k` makes `f` the identity; and it cannot be another number of modulus `1`, because then `log (f^k(z) - ζ)` drifts with
  constant speed, while Bloch's theorem bounds this drift by `2π`.
-/

namespace Gasket

open Complex Function Set Filter Topology Metric

/-! ### Tools from function theory -/

/-- **Bloch's theorem** with a rough constant. -/
theorem bloch {h : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R) (hh : DifferentiableOn ℂ h (ball a R)) :
    ∃ c, ball c (R * ‖deriv h a‖ / 100) ⊆ h '' ball a R := by
  rcases eq_or_ne (deriv h a) 0 with h0 | h0
  · exact ⟨0, by rw [h0, norm_zero, mul_zero, zero_div, ball_zero]; exact empty_subset _⟩
  have hD : DifferentiableOn ℂ (deriv h) (ball a R) := hh.deriv isOpen_ball
  set r : ℝ := R * (24 / 25) with hr
  have hr0 : 0 < r := by positivity
  have hrR : r < R := by rw [hr]; linarith
  have hsub : closedBall a r ⊆ ball a R := closedBall_subset_ball hrR
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall a r).exists_isMaxOn (f := fun z => (r - ‖z - a‖) * ‖deriv h z‖) ⟨a, mem_closedBall_self hr0.le⟩
    ((continuousOn_const.sub (by fun_prop)).mul (hD.continuousOn.mono hsub).norm)
  have ha : r * ‖deriv h a‖ ≤ (r - ‖z₀ - a‖) * ‖deriv h z₀‖ := by
    have := hmax (mem_closedBall_self hr0.le)
    simpa using this
  have hra : 0 < r * ‖deriv h a‖ := mul_pos hr0 (norm_pos_iff.2 h0)
  have hz₀' : ‖z₀ - a‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hz₀
  have hd0 : 0 < ‖deriv h z₀‖ := by
    by_contra h'
    have : ‖deriv h z₀‖ = 0 := le_antisymm (not_lt.1 h') (norm_nonneg _)
    rw [this, mul_zero] at ha
    linarith
  have hρ' : 0 < r - ‖z₀ - a‖ := by
    by_contra h'
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h') hd0.le
    linarith
  set ρ : ℝ := (r - ‖z₀ - a‖) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set d : ℝ := ‖deriv h z₀‖ with hd
  have hsub' : ball z₀ ρ ⊆ closedBall a r := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_closedBall, dist_eq_norm]
    have := norm_add_le (w - z₀) (z₀ - a)
    rw [sub_add_sub_cancel] at this
    linarith
  have hbd : ∀ w ∈ ball z₀ ρ, ‖deriv h w‖ ≤ 2 * d := by
    intro w hw
    have h1 : (r - ‖w - a‖) * ‖deriv h w‖ ≤ (r - ‖z₀ - a‖) * d := hmax (hsub' hw)
    have h2 : ρ ≤ r - ‖w - a‖ := by
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_add_le (w - z₀) (z₀ - a)
      rw [sub_add_sub_cancel] at this
      linarith
    have h3 : ρ * ‖deriv h w‖ ≤ ρ * (2 * d) := by
      have := mul_le_mul_of_nonneg_right h2 (norm_nonneg (deriv h w))
      calc ρ * ‖deriv h w‖ ≤ _ := this
        _ ≤ _ := h1
        _ = ρ * (2 * d) := by rw [hρ]; ring
    exact le_of_mul_le_mul_left h3 hρ0
  have hosc : ∀ w ∈ ball z₀ ρ, ‖deriv h w - deriv h z₀‖ ≤ 3 * d / ρ * ‖w - z₀‖ := by
    intro w hw
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := deriv h) (R₂ := 3 * d) (hD.mono (hsub'.trans hsub)) (fun v hv => by
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le (deriv h v) (deriv h z₀)
      linarith [hbd v hv]) hw
    rwa [dist_eq_norm, dist_eq_norm] at h1
  set s : ℝ := ρ / 6 with hs
  have hs0 : 0 < s := by positivity
  have hsρ : s < ρ := by rw [hs]; linarith
  have hlin : ∀ w ∈ sphere z₀ s, d * ρ / 12 ≤ ‖h w - h z₀‖ := by
    intro w hw
    have hw' : ‖w - z₀‖ = s := by rwa [mem_sphere, dist_eq_norm] at hw
    have hcb : closedBall z₀ s ⊆ ball z₀ ρ := closedBall_subset_ball hsρ
    have h1 : ‖(h w - deriv h z₀ * w) - (h z₀ - deriv h z₀ * z₀)‖ ≤ 3 * d / ρ * s * ‖w - z₀‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun v => h v - deriv h z₀ * v)
        (f' := fun v => deriv h v - deriv h z₀) (s := closedBall z₀ s) (fun v hv => ?_) (fun v hv => ?_) (convex_closedBall _ _)
        (mem_closedBall_self hs0.le) (sphere_subset_closedBall hw)
      · have h2 : DifferentiableAt ℂ h v := hh.differentiableAt (isOpen_ball.mem_nhds (hsub (hsub' (hcb hv))))
        have h3 := h2.hasDerivAt.sub ((hasDerivAt_id v).const_mul (deriv h z₀))
        simp only [mul_one] at h3
        exact h3.hasDerivWithinAt
      · refine (hosc v (hcb hv)).trans ?_
        rw [mem_closedBall, dist_eq_norm] at hv
        exact mul_le_mul_of_nonneg_left hv (by positivity)
    rw [hw'] at h1
    have h2 : ‖deriv h z₀ * (w - z₀)‖ = d * s := by rw [norm_mul, hw']
    have h3 : deriv h z₀ * (w - z₀) = (h w - h z₀) - ((h w - deriv h z₀ * w) - (h z₀ - deriv h z₀ * z₀)) := by ring
    have h4 : ‖deriv h z₀ * (w - z₀)‖ ≤ ‖h w - h z₀‖ + 3 * d / ρ * s * s := by
      rw [h3]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [h2] at h4
    have h5 : 3 * d / ρ * s * s = d * ρ / 12 := by rw [hs]; field_simp; ring
    have h6 : d * s = d * ρ / 6 := by rw [hs]; ring
    rw [h5, h6] at h4
    linarith
  have hdc : DiffContOnCl ℂ h (ball z₀ s) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hs0.ne']
    exact hh.mono (((closedBall_subset_ball hsρ).trans hsub').trans hsub)
  have hne : ∃ᶠ z in 𝓝 z₀, h z ≠ h z₀ := by
    intro h'
    have h1 : h =ᶠ[𝓝 z₀] fun _ => h z₀ := by
      filter_upwards [h'] with z hz
      exact not_not.1 hz
    have h2 := h1.deriv_eq
    rw [deriv_const] at h2
    rw [hd, h2, norm_zero] at hd0
    exact lt_irrefl _ hd0
  refine ⟨h z₀, ?_⟩
  refine Subset.trans (ball_subset_ball ?_) ((hdc.ball_subset_image_closedBall hs0 hlin hne).trans
    (image_mono (((closedBall_subset_ball hsρ).trans hsub').trans hsub)))
  have h1 : R * ‖deriv h a‖ * (24 / 25) ≤ 2 * ρ * d := by
    calc R * ‖deriv h a‖ * (24 / 25) = r * ‖deriv h a‖ := by rw [hr]; ring
      _ ≤ _ := ha
      _ = 2 * ρ * d := by rw [hρ]; ring
  have h2 : 0 ≤ R * ‖deriv h a‖ := by positivity
  linarith

/-- **Montel's theorem** along an ultrafilter -/
theorem montelU {W : Set ℂ} (hW : IsOpen W) {F : ℕ → ℂ → ℂ} (hF : ∀ k, DifferentiableOn ℂ (F k) W)
    (hB : ∀ z ∈ W, ∃ ρ > 0, ∃ B : ℝ, ball z ρ ⊆ W ∧ ∀ k, ∀ w ∈ ball z ρ, ‖F k w‖ ≤ B) (U : Ultrafilter ℕ) :
    ∃ G, DifferentiableOn ℂ G W ∧ TendstoLocallyUniformlyOn F G U W := by
  have hlim : ∀ z : ℂ, ∃ a, z ∈ W → Tendsto (fun k => F k z) U (𝓝 a) := by
    intro z
    by_cases hz : z ∈ W
    · obtain ⟨ρ, hρ, B, -, hB⟩ := hB z hz
      obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (U.map fun k => F k z)
        (by rw [Ultrafilter.coe_map, le_principal_iff]
            exact mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 (hB k z (mem_ball_self hρ))))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose G hG using hlim
  have hloc : TendstoLocallyUniformlyOn F G U W := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨ρ, hρ, B, hsub, hB⟩ := hB z hz
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 z (mem_ball_self hρ))
    have hlip : ∀ k, ∀ w ∈ ball z ρ, dist (F k w) (F k z) ≤ 2 * B / ρ * dist w z := fun k w hw =>
      Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF k).mono hsub) (fun v hv => by
        rw [mem_closedBall, dist_eq_norm]
        linarith [norm_sub_le (F k v) (F k z), hB k v hv, hB k z (mem_ball_self hρ)]) hw
    have hlipG : ∀ w ∈ ball z ρ, dist (G w) (G z) ≤ 2 * B / ρ * dist w z := fun w hw =>
      le_of_tendsto ((hG w (hsub hw)).dist (hG z hz)) (Eventually.of_forall fun k => hlip k w hw)
    set L : ℝ := 2 * B / ρ with hL
    have hL0 : 0 ≤ L := by positivity
    refine ⟨ball z ρ ∩ ball z (ε / (4 * (L + 1))), mem_nhdsWithin_of_mem_nhds
      (inter_mem (ball_mem_nhds _ hρ) (ball_mem_nhds _ (by positivity))), ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 (hG z hz) (ε / 2) (by linarith)] with k hk w hw
    have h1 := hlip k w hw.1
    have h2 := hlipG w hw.1
    have h3 : L * dist w z ≤ ε / 4 := by
      have h4 : dist w z < ε / (4 * (L + 1)) := hw.2
      calc L * dist w z ≤ (L + 1) * (ε / (4 * (L + 1))) := by gcongr; linarith
        _ = ε / 4 := by field_simp
    have h5 := dist_triangle4 (G w) (G z) (F k z) (F k w)
    rw [dist_comm (G z) (F k z), dist_comm (F k z) (F k w)] at h5
    linarith
  exact ⟨G, hloc.differentiableOn (Eventually.of_forall hF) hW, hloc⟩

/-- **Hurwitz**: a limit function that is not constant near `z` takes at `z` only values that the functions of the sequence take. -/
theorem hurwitz {W : Set ℂ} (hW : IsOpen W) {F : ℕ → ℂ → ℂ} (hF : ∀ k, DifferentiableOn ℂ (F k) W) {U : Ultrafilter ℕ} {G : ℂ → ℂ}
    (hG : TendstoLocallyUniformlyOn F G U W) {z : ℂ} (hz : z ∈ W) (hne : ¬ ∀ᶠ w in 𝓝 z, G w = G z) :
    ∀ᶠ k in U, ∃ w ∈ W, F k w = G z := by
  have hGd : DifferentiableOn ℂ G W := hG.differentiableOn (Eventually.of_forall hF) hW
  have h1 := ((hGd.analyticAt (hW.mem_nhds hz)).eventually_eq_or_eventually_ne analyticAt_const).resolve_left hne
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
  obtain ⟨r', hr0, hr''⟩ := Metric.isOpen_iff.1 hW z hz
  set s : ℝ := min r r' / 2 with hs
  have hs0 : 0 < s := half_pos (lt_min hr hr0)
  have hcb : closedBall z s ⊆ ball z r ∩ W := fun w hw => by
    have h2 : dist w z < min r r' := lt_of_le_of_lt (mem_closedBall.1 hw) (half_lt_self (lt_min hr hr0))
    exact ⟨h2.trans_le (min_le_left _ _), hr'' (h2.trans_le (min_le_right _ _))⟩
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere z s).exists_isMinOn (f := fun w => ‖G w - G z‖) (NormedSpace.sphere_nonempty.2 hs0.le)
    ((hGd.continuousOn.mono fun w hw => (hcb (sphere_subset_closedBall hw)).2).sub continuousOn_const).norm
  set c : ℝ := ‖G w₀ - G z‖ with hc
  have hc0 : 0 < c := by
    refine norm_pos_iff.2 (sub_ne_zero.2 (hr' w₀ (hcb (sphere_subset_closedBall hw₀)).1 ?_))
    exact ne_of_mem_sphere hw₀ hs0.ne'
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).1 hG (closedBall z s) (fun w hw => (hcb hw).2) (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu (c / 4) (by positivity)] with k hk
  by_contra hcon
  push Not at hcon
  have h2 : ∀ w ∈ closedBall z s, F k w - G z ≠ 0 := fun w hw => sub_ne_zero.2 (hcon w (hcb hw).2)
  have h3 : DiffContOnCl ℂ (fun w => (F k w - G z)⁻¹) (ball z s) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hs0.ne']
    exact (((hF k).mono fun w hw => (hcb hw).2).sub_const _).inv h2
  have h4 : ∀ w ∈ frontier (ball z s), ‖(F k w - G z)⁻¹‖ ≤ (3 * c / 4)⁻¹ := by
    intro w hw
    rw [frontier_ball _ hs0.ne'] at hw
    rw [norm_inv]
    refine inv_anti₀ (by positivity) ?_
    have h5 : c ≤ ‖G w - G z‖ := hmin hw
    have h6 := hk w (sphere_subset_closedBall hw)
    rw [dist_eq_norm] at h6
    have h7 := norm_add_le (G w - F k w) (F k w - G z)
    rw [sub_add_sub_cancel] at h7
    linarith
  have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h3 h4 (subset_closure (mem_ball_self hs0))
  rw [norm_inv] at h5
  have h6 := (inv_le_inv₀ (norm_pos_iff.2 (h2 z (mem_closedBall_self hs0.le))) (by positivity)).1 h5
  have h7 := hk z (mem_closedBall_self hs0.le)
  rw [dist_comm, dist_eq_norm] at h7
  linarith

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem log_differentiable {W : Set ℂ} (hW : IsOpen W) {L h : ℂ → ℂ} (hL : ContinuousOn L W) (hh : DifferentiableOn ℂ h W)
    (he : ∀ z ∈ W, exp (L z) = h z) : DifferentiableOn ℂ L W := by
  intro z hz
  have h1 : h z ≠ 0 := by rw [← he z hz]; exact exp_ne_zero _
  have hhz := hh.differentiableAt (hW.mem_nhds hz)
  have h2 : DifferentiableAt ℂ (fun w => L z + log (h w / h z)) z := by
    refine (DifferentiableAt.clog (hhz.div_const _) ?_).const_add _
    rw [div_self h1]
    exact one_mem_slitPlane
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h3 : Tendsto (fun w => L w - (L z + log (h w / h z))) (𝓝 z) (𝓝 0) := by
    have h4 := (hL.continuousAt (hW.mem_nhds hz)).sub h2.continuousAt
    have h5 : L z - (L z + log (h z / h z)) = 0 := by rw [div_self h1, log_one, add_zero, sub_self]
    rw [ContinuousAt] at h4
    simp only [Pi.sub_apply, h5] at h4
    exact h4
  filter_upwards [h3.eventually (ball_mem_nhds 0 one_pos), hW.mem_nhds hz] with w hw hwW
  have h4 : h w ≠ 0 := by rw [← he w hwW]; exact exp_ne_zero _
  refine sub_eq_zero.1 (eq_zero_of_exp ?_ (mem_ball_zero_iff.1 hw))
  rw [exp_sub, exp_add, he w hwW, he z hz, exp_log (div_ne_zero h4 h1), mul_div_cancel₀ _ h1, div_self h4]

/-! ### The situation -/

/-- `f` maps the domain `W ⊆ Ω` onto itself, with the inverse `g`, which is defined on `Ω`. -/
structure Per (Ω W : Set ℂ) (f g : ℂ → ℂ) : Prop where
  Ωo : IsOpen Ω
  Ωc : IsPreconnected Ω
  Ωb : Bornology.IsBounded Ω
  Wo : IsOpen W
  Wc : IsPreconnected W
  WΩ : W ⊆ Ω
  fd : DifferentiableOn ℂ f W
  fW : MapsTo f W W
  gd : DifferentiableOn ℂ g Ω
  gΩ : MapsTo g Ω Ω
  gW : MapsTo g W W
  gf : ∀ z ∈ W, g (f z) = z
  fg : ∀ z ∈ W, f (g z) = z

namespace Per

variable {Ω W : Set ℂ} {f g : ℂ → ℂ} (P : Per Ω W f g)
include P

theorem iter_W (k : ℕ) : MapsTo f^[k] W W := P.fW.iterate k
theorem giter_W (k : ℕ) : MapsTo g^[k] W W := P.gW.iterate k
theorem giter_Ω (k : ℕ) : MapsTo g^[k] Ω Ω := P.gΩ.iterate k

theorem iter_d (k : ℕ) : DifferentiableOn ℂ f^[k] W := by
  induction k with
  | zero => exact differentiableOn_id
  | succ k ih => rw [iterate_succ]; exact ih.comp P.fd P.fW

theorem giter_d (k : ℕ) : DifferentiableOn ℂ g^[k] Ω := by
  induction k with
  | zero => exact differentiableOn_id
  | succ k ih => rw [iterate_succ]; exact ih.comp P.gd P.gΩ

theorem giter_iter (k : ℕ) {z : ℂ} (hz : z ∈ W) : g^[k] (f^[k] z) = z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, iterate_succ_apply', P.gf _ (P.iter_W k hz), ih hz]

theorem bdd : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ Ω, ‖z‖ ≤ B := by
  obtain ⟨B, hB⟩ := P.Ωb.subset_closedBall 0
  exact ⟨max B 1, lt_max_of_lt_right one_pos, fun z hz => (mem_closedBall_zero_iff.1 (hB hz)).trans (le_max_left _ _)⟩

/-- **Step 1**: the orbits in `W` have no limit points in `Ω`. -/
theorem limit_notMem {V J : Set ℂ} (hV : IsOpen V) (hVn : V.Nonempty) (hVΩ : V ⊆ Ω) (hJ : interior J = ∅)
    (hlim : ∀ v ∈ V, ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ z, Tendsto (fun k => g^[k] v) U (𝓝 z) → z ∈ J)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {x : ℂ} (hx : x ∈ W) {y : ℂ} (hy : Tendsto (fun k => f^[k] x) U (𝓝 y)) : y ∉ Ω := by
  intro hyΩ
  obtain ⟨B, hB0, hB⟩ := P.bdd
  obtain ⟨F, hFd, hF⟩ := montelU P.Wo P.iter_d (fun z hz => by
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 P.Wo z hz
    exact ⟨ρ, hρ, B, h, fun k w hw => hB _ (P.WΩ (P.iter_W k (h hw)))⟩) U
  obtain ⟨G, hGd, hG⟩ := montelU P.Ωo P.giter_d (fun z hz => by
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 P.Ωo z hz
    exact ⟨ρ, hρ, B, h, fun k w hw => hB _ (P.giter_Ω k (h hw))⟩) U
  have hFx : F x = y := tendsto_nhds_unique (hF.tendsto_at hx) hy
  -- `G ∘ F = id` near `x`
  have hFc : ContinuousAt F x := (hFd.differentiableAt (P.Wo.mem_nhds hx)).continuousAt
  have hGF : ∀ᶠ z in 𝓝 x, F z ∈ Ω ∧ G (F z) = z := by
    filter_upwards [hFc.eventually (P.Ωo.mem_nhds (hFx ▸ hyΩ)), P.Wo.mem_nhds hx] with z hz hzW
    refine ⟨hz, ?_⟩
    have h1 : Tendsto (fun k => g^[k] (f^[k] z)) U (𝓝 (G (F z))) := by
      refine hG.tendsto_comp (hGd.continuousOn _ hz) hz (tendsto_nhdsWithin_iff.2 ⟨hF.tendsto_at hzW, ?_⟩)
      exact Eventually.of_forall fun k => P.WΩ (P.iter_W k hzW)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => (P.giter_iter k hzW).symm)
  rcases (hGd.analyticOnNhd P.Ωo).is_constant_or_isOpen P.Ωc with ⟨w, hw⟩ | hopen
  · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 hGF
    have h1 := h x (mem_ball_self hr)
    have h2 := h (x + (r / 2 : ℝ)) (by simp [abs_of_pos hr, hr])
    have h3 : (x + (r / 2 : ℝ) : ℂ) = x := h2.2.symm.trans (((hw _ h2.1).trans (hw _ h1.1).symm).trans h1.2)
    have h4 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h3
    have h5 : r / 2 = 0 := by exact_mod_cast h4
    linarith
  · have h1 : G '' V ⊆ J := by
      rintro _ ⟨v, hv, rfl⟩
      exact hlim v hv U hU _ (hG.tendsto_at (hVΩ hv))
    have h2 := interior_maximal h1 (hopen V hVΩ hV)
    rw [hJ] at h2
    obtain ⟨v, hv⟩ := hVn
    exact h2 ⟨v, hv, rfl⟩

/-- the steps of an orbit in `W` tend to `0` -/
theorem step_zero (h1 : ∀ x ∈ W, ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ y, Tendsto (fun k => f^[k] x) U (𝓝 y) → y ∉ Ω)
    {x y : ℂ} (hx : x ∈ W) (hy : y ∈ W) : Tendsto (fun k => f^[k] y - f^[k] x) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := P.bdd
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨F, hFd, hF⟩ := montelU P.Wo P.iter_d (fun z hz => by
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 P.Wo z hz
    exact ⟨ρ, hρ, B, h, fun k w hw => hB _ (P.WΩ (P.iter_W k (h hw)))⟩) U
  have hfr : F '' W ⊆ frontier Ω := by
    rintro _ ⟨z, hz, rfl⟩
    rw [P.Ωo.frontier_eq]
    exact ⟨mem_closure_of_tendsto (hF.tendsto_at hz) (Eventually.of_forall fun k => P.WΩ (P.iter_W k hz)), h1 z hz U hU _ (hF.tendsto_at hz)⟩
  have hconst : F y = F x := by
    rcases (hFd.analyticOnNhd P.Wo).is_constant_or_isOpen P.Wc with ⟨w, hw⟩ | hopen
    · rw [hw y hy, hw x hx]
    · exfalso
      have h2 := interior_maximal hfr (hopen W subset_rfl P.Wo)
      rw [← frontier_compl, interior_frontier P.Ωo.isClosed_compl] at h2
      exact h2 ⟨x, hx, rfl⟩
  have h2 := (hF.tendsto_at hy).sub (hF.tendsto_at hx)
  rwa [hconst, sub_self] at h2

/-- **Step 2**: the orbits converge to a point off `Ω`, which is one of finitely many given points. -/
theorem tendsto_fixed (h1 : ∀ x ∈ W, ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ y, Tendsto (fun k => f^[k] x) U (𝓝 y) → y ∉ Ω)
    {Z : Set ℂ} (hZ : Z.Finite) (hfix : ∀ x ∈ W, ∀ U : Ultrafilter ℕ, ∀ y, Tendsto (fun k => f^[k] x) U (𝓝 y) →
      Tendsto (fun k => f^[k] (f x)) U (𝓝 y) → y ∈ Z) {x : ℂ} (hx : x ∈ W) :
    ∃ ζ ∈ Z, ζ ∉ Ω ∧ Tendsto (fun k => f^[k] x) atTop (𝓝 ζ) := by
  obtain ⟨B, hB0, hB⟩ := P.bdd
  set u : ℕ → ℂ := fun k => f^[k] x with hu
  have hstep : Tendsto (fun k => u (k + 1) - u k) atTop (𝓝 0) := by
    have := P.step_zero h1 hx (P.fW hx)
    exact this.congr fun k => by rw [hu]; simp only [iterate_succ_apply]
  have hlim : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ y ∈ Z, y ∉ Ω ∧ Tendsto u U (𝓝 y) := by
    intro U hU
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (U.map u)
      (by rw [Ultrafilter.coe_map, le_principal_iff]
          exact mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 (hB _ (P.WΩ (P.iter_W k hx)))))
    have hy' : Tendsto u U (𝓝 y) := hy
    refine ⟨y, hfix x hx U y hy' ?_, h1 x hx U hU y hy', hy'⟩
    have h2 := (hstep.mono_left hU).add hy'
    rw [zero_add] at h2
    exact h2.congr fun k => by rw [sub_add_cancel, hu]; simp only [iterate_succ_apply]
  obtain ⟨ζ, hζZ, hζΩ, hζ⟩ := hlim (hyperfilter ℕ) (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
  refine ⟨ζ, hζZ, hζΩ, ?_⟩
  -- the points of `Z` are separated
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ z ∈ Z, z ≠ ζ → 3 * δ ≤ dist z ζ := by
    have h2 : IsClosed (Z \ {ζ}) := (hZ.subset sdiff_subset).isClosed
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 h2.isOpen_compl ζ (fun h => h.2 rfl)
    refine ⟨r / 3, by positivity, fun z hz hne => ?_⟩
    by_contra h'
    exact h (show z ∈ ball ζ r by rw [mem_ball]; linarith [not_le.1 h']) ⟨hz, hne⟩
  have hnear : ∀ᶠ k in atTop, ∃ z ∈ Z, dist (u k) z < δ := by
    refine Filter.mem_iff_ultrafilter.2 fun U hU => ?_
    obtain ⟨y, hyZ, -, hy⟩ := hlim U hU
    exact (hy.eventually (ball_mem_nhds y hδ)).mono fun k hk => ⟨y, hyZ, hk⟩
  have hst : ∀ᶠ k in atTop, dist (u (k + 1)) (u k) < δ := by
    filter_upwards [hstep.eventually (ball_mem_nhds 0 hδ)] with k hk
    change dist _ (0 : ℂ) < δ at hk
    rwa [dist_zero_right, ← dist_eq_norm] at hk
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hnear.and hst)
  have hfreq : ∃ᶠ k in (hyperfilter ℕ : Filter ℕ), dist (u k) ζ < δ := (hζ.eventually (ball_mem_nhds ζ hδ)).frequently
  obtain ⟨k₀, hk₀, hk₁⟩ := ((hfreq.filter_mono (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)).and_eventually
    (eventually_ge_atTop K)).exists
  have hstay : ∀ j, dist (u (k₀ + j)) ζ < δ := by
    intro j
    induction j with
    | zero => exact hk₀
    | succ j ih =>
      obtain ⟨z, hz, h2⟩ := (hK (k₀ + (j + 1)) (by omega)).1
      have h3 := (hK (k₀ + j) (by omega)).2
      by_cases hzζ : z = ζ
      · rwa [hzζ] at h2
      · exfalso
        have h4 := hsep z hz hzζ
        have h5 := dist_triangle4 z (u (k₀ + (j + 1))) (u (k₀ + j)) ζ
        rw [dist_comm z (u _)] at h5
        rw [← add_assoc] at h2 h5
        linarith
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨y, hyZ, -, hy⟩ := hlim U hU
  have h2 : dist y ζ ≤ δ := by
    refine le_of_tendsto (hy.dist tendsto_const_nhds) (hU ?_)
    filter_upwards [eventually_ge_atTop k₀] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (hstay j).le
  have h3 : y = ζ := by
    by_contra hne
    linarith [hsep y hyZ hne]
  rwa [h3] at hy

end Per

/-! ### The multiplier of the fixed point -/

theorem linear_near {ψ : ℂ → ℂ} {ζ : ℂ} (hψ : AnalyticAt ℂ ψ ζ) (h0 : ψ ζ = ζ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z in 𝓝 ζ, ‖ψ z - ζ - (z - ζ) * deriv ψ ζ‖ ≤ c * ‖z - ζ‖ := by
  have h := (hasDerivAt_iff_isLittleO.1 hψ.differentiableAt.hasDerivAt).def hc
  filter_upwards [h] with z hz
  rwa [h0, smul_eq_mul] at hz

/-- integer multiples of a real number `t ≠ 0` come close to a multiple `2πM` with `M ≠ 0` -/
theorem near_period {t : ℝ} (ht : t ≠ 0) {r : ℝ} (hr : 0 < r) : ∃ (j : ℕ) (M : ℤ), M ≠ 0 ∧ |j * t - 2 * Real.pi * M| < r := by
  have hπ := Real.pi_pos
  set ξ : ℝ := t / (2 * Real.pi) with hξ
  have hξ0 : ξ ≠ 0 := div_ne_zero ht (by positivity)
  suffices h : ∃ (j : ℕ) (M : ℤ), M ≠ 0 ∧ |j * ξ - M| < r / (2 * Real.pi) by
    obtain ⟨j, M, hM, h⟩ := h
    refine ⟨j, M, hM, ?_⟩
    have h1 : j * t - 2 * Real.pi * M = (j * ξ - M) * (2 * Real.pi) := by rw [hξ]; field_simp
    rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rwa [lt_div_iff₀ (by positivity)] at h
  set r' : ℝ := r / (2 * Real.pi) with hr'
  have hr0 : 0 < r' := by positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr0
  obtain ⟨p, k, hk0, -, h⟩ := Real.exists_int_int_abs_mul_sub_le ξ (Nat.succ_pos n)
  have hlt : |(k : ℝ) * ξ - p| < r' := by
    refine h.trans_lt (lt_of_le_of_lt ?_ hn)
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
  by_cases hp : p = 0
  · rw [hp, Int.cast_zero, sub_zero] at hlt
    set ε : ℝ := |((k' : ℤ) : ℝ) * ξ| with hε
    have hk1 : ((k' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    have hε0 : 0 < ε := abs_pos.2 (mul_ne_zero hk1 hξ0)
    set i : ℕ := ⌈1 / ε⌉₊ with hi
    have h1 : 1 ≤ i * ε := by
      have := Nat.le_ceil (1 / ε)
      rwa [div_le_iff₀ hε0] at this
    have h2 : i * ε < 1 + ε := by
      have := Nat.ceil_lt_add_one (one_div_pos.2 hε0).le
      calc (i : ℝ) * ε < (1 / ε + 1) * ε := mul_lt_mul_of_pos_right this hε0
        _ = 1 + ε := by field_simp
    rcases abs_cases (((k' : ℤ) : ℝ) * ξ) with ⟨h3, -⟩ | ⟨h3, -⟩
    · refine ⟨i * k', 1, one_ne_zero, ?_⟩
      have h4 : ((i * k' : ℕ) : ℝ) * ξ - ((1 : ℤ) : ℝ) = i * ε - 1 := by
        rw [hε, h3]; push_cast; ring
      rw [h4, abs_lt]
      constructor <;> linarith
    · refine ⟨i * k', -1, by norm_num, ?_⟩
      have h4 : ((i * k' : ℕ) : ℝ) * ξ - ((-1 : ℤ) : ℝ) = 1 - i * ε := by
        rw [hε, h3]; push_cast; ring
      rw [h4, abs_lt]
      constructor <;> linarith
  · exact ⟨k', p, hp, by simpa using hlt⟩

namespace Per

variable {Ω W : Set ℂ} {f g : ℂ → ℂ} (P : Per Ω W f g)
include P

/-- The multiplier is not a number `≠ 1` of modulus `1`. -/
theorem not_rotation {ζ : ℂ} (hζΩ : ζ ∉ Ω) {ℓ : ℂ → ℂ} (hℓ : ContinuousOn ℓ Ω) (hℓe : ∀ z ∈ Ω, exp (ℓ z) = z - ζ) {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hμ1 : μ ≠ 1) (hW : W.Nonempty) (hconv : ∀ z ∈ W, Tendsto (fun k => f^[k] z) atTop (𝓝 ζ))
    (hlin : ∀ c > 0, ∀ᶠ z in 𝓝 ζ, z ∈ W → ‖f z - ζ - (z - ζ) * μ‖ ≤ c * ‖z - ζ‖) : False := by
  obtain ⟨x, hx⟩ := hW
  have hπ := Real.pi_pos
  have hne : ∀ z ∈ W, ∀ k, f^[k] z - ζ ≠ 0 := fun z hz k e => hζΩ (sub_eq_zero.1 e ▸ P.WΩ (P.iter_W k hz))
  have hℓd : DifferentiableOn ℂ ℓ Ω := log_differentiable P.Ωo hℓ (differentiableOn_id.sub_const _) hℓe
  set N : ℕ → ℂ → ℂ := fun k z => ℓ (f^[k] z) - ℓ (f^[k] x) with hN
  have hNd : ∀ k, DifferentiableOn ℂ (N k) W := fun k =>
    (hℓd.comp (P.iter_d k) fun z hz => P.WΩ (P.iter_W k hz)).sub_const _
  have hNe : ∀ k, ∀ z ∈ W, exp (N k z) = (f^[k] z - ζ) / (f^[k] x - ζ) := fun k z hz => by
    rw [hN]
    simp only
    rw [exp_sub, hℓe _ (P.WΩ (P.iter_W k hz)), hℓe _ (P.WΩ (P.iter_W k hx))]
  -- `N k` does not take two values which differ by a period
  have hinj : ∀ k, ∀ z ∈ W, ∀ w ∈ W, exp (N k z) = exp (N k w) → N k z = N k w := by
    intro k z hz w hw e
    rw [hNe k z hz, hNe k w hw, div_left_inj' (hne x hx k), sub_left_inj] at e
    simp only [hN, e]
  have hder : ∀ k, ∀ z, ∀ ρ > 0, ball z ρ ⊆ W → ‖deriv (N k) z‖ ≤ 400 / ρ := by
    intro k z ρ hρ hsub
    by_contra hcon
    push Not at hcon
    rw [div_lt_iff₀ hρ] at hcon
    obtain ⟨c, hc⟩ := bloch hρ ((hNd k).mono hsub)
    have h4 : (Real.pi : ℝ) < ρ * ‖deriv (N k) z‖ / 100 := by linarith [Real.pi_lt_four]
    obtain ⟨z₁, hz₁, h1⟩ := hc (show c + Real.pi * I ∈ _ by simp [abs_of_pos hπ, h4])
    obtain ⟨z₂, hz₂, h2⟩ := hc (show c - Real.pi * I ∈ _ by simp [abs_of_pos hπ, h4])
    have h3 := hinj k z₁ (hsub hz₁) z₂ (hsub hz₂) (by
      rw [h1, h2, show c + Real.pi * I = (c - Real.pi * I) + 2 * Real.pi * I by ring, exp_add, exp_two_pi_mul_I, mul_one])
    rw [h1, h2] at h3
    have h5 : (2 * Real.pi : ℂ) * I = 0 := by linear_combination h3
    exact two_pi_I_ne_zero h5
  have hlip : ∀ z ∈ W, ∃ ρ > 0, ball z ρ ⊆ W ∧ ∀ k, ∀ w ∈ ball z ρ, ‖N k w - N k z‖ ≤ 400 := by
    intro z hz
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 P.Wo z hz
    refine ⟨ρ / 2, half_pos hρ, (ball_subset_ball (by linarith)).trans h, fun k w hw => ?_⟩
    have hs : ∀ v ∈ ball z (ρ / 2), ball v (ρ / 2) ⊆ W := fun v hv => (ball_subset_ball' (by linarith [mem_ball.1 hv])).trans h
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := N k) (s := ball z (ρ / 2)) (C := 400 / (ρ / 2))
      (fun v hv => (hNd k).differentiableAt (P.Wo.mem_nhds (hs v hv (mem_ball_self (half_pos hρ)))))
      (fun v hv => hder k v _ (half_pos hρ) (hs v hv)) (convex_ball _ _) (mem_ball_self (half_pos hρ)) hw
    refine h1.trans ?_
    rw [mem_ball, dist_eq_norm] at hw
    calc 400 / (ρ / 2) * ‖w - z‖ ≤ 400 / (ρ / 2) * (ρ / 2) := by gcongr
      _ = 400 := by field_simp
  have hbd : ∀ z ∈ W, ∃ C : ℝ, ∀ k, ‖N k z - N k x‖ ≤ C := by
    intro z hz
    refine P.Wc.induction₂ (fun z w => ∃ C : ℝ, ∀ k, ‖N k z - N k w‖ ≤ C) (fun z hz => ?_) ?_ ?_ hz hx
    · obtain ⟨ρ, hρ, -, h⟩ := hlip z hz
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ)] with w hw
      exact ⟨400, fun k => by rw [norm_sub_rev]; exact h k w hw⟩
    · rintro a b c - - - ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨C + C', fun k => ?_⟩
      have := norm_add_le (N k a - N k b) (N k b - N k c)
      rw [sub_add_sub_cancel] at this
      linarith [hC k, hC' k]
    · rintro a b - - ⟨C, hC⟩
      exact ⟨C, fun k => by rw [norm_sub_rev]; exact hC k⟩
  have hNx : ∀ k, N k x = 0 := fun k => sub_self _
  set U : Ultrafilter ℕ := hyperfilter ℕ with hUdef
  have hU : (U : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨G, hGd, hG⟩ := montelU P.Wo hNd (fun z hz => by
    obtain ⟨ρ, hρ, hsub, h⟩ := hlip z hz
    obtain ⟨C, hC⟩ := hbd z hz
    refine ⟨ρ, hρ, 400 + C, hsub, fun k w hw => ?_⟩
    have h1 := norm_add_le (N k w - N k z) (N k z)
    rw [sub_add_cancel] at h1
    have h2 := hC k
    rw [hNx, sub_zero] at h2
    linarith [h k w hw]) U
  have hGx : G x = 0 := tendsto_nhds_unique (hG.tendsto_at hx) (tendsto_const_nhds.congr fun k => (hNx k).symm)
  -- `G ∘ f = G + τ` with `exp τ = μ`
  have hexp : ∀ z ∈ W, exp (G (f z) - G z) = μ := by
    intro z hz
    have h1 : Tendsto (fun k => exp (N k (f z) - N k z)) U (𝓝 (exp (G (f z) - G z))) :=
      (continuous_exp.tendsto _).comp ((hG.tendsto_at (P.fW hz)).sub (hG.tendsto_at hz))
    refine tendsto_nhds_unique h1 ?_
    have h2 : ∀ k, exp (N k (f z) - N k z) = (f (f^[k] z) - ζ) / (f^[k] z - ζ) := fun k => by
      rw [exp_sub, hNe k _ (P.fW hz), hNe k z hz, div_div_div_cancel_right₀ (hne x hx k), ← iterate_succ_apply, iterate_succ_apply']
    simp only [h2]
    refine Tendsto.mono_left ?_ hU
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(hconv z hz).eventually (hlin (ε / 2) (half_pos hε))] with k hk
    have h3 := hk (P.iter_W k hz)
    have h4 := hne z hz k
    have h5 : (f (f^[k] z) - ζ) / (f^[k] z - ζ) - μ = (f (f^[k] z) - ζ - (f^[k] z - ζ) * μ) / (f^[k] z - ζ) := by
      field_simp
    rw [dist_eq_norm, h5, norm_div, div_lt_iff₀ (norm_pos_iff.2 h4)]
    have h6 := norm_pos_iff.2 h4
    nlinarith
  set τ : ℂ := G (f x) - G x with hτ
  have hτ' : ∀ z ∈ W, G (f z) = G z + τ := by
    intro z hz
    have hc : ContinuousOn (fun z => G (f z) - G z - τ) W :=
      ((hGd.continuousOn.comp P.fd.continuousOn P.fW).sub hGd.continuousOn).sub continuousOn_const
    have h1 := const_of_exp P.Wc hc (fun w hw => by
      rw [exp_sub, hexp w hw, hτ, hexp x hx, div_self]
      exact norm_ne_zero_iff.1 (by rw [hμ]; exact one_ne_zero)) hz hx
    simp only [← hτ, sub_self] at h1
    linear_combination h1
  have hiter : ∀ (j : ℕ), ∀ z ∈ W, G (f^[j] z) = G z + j * τ := by
    intro j
    induction j with
    | zero => intro z _; simp
    | succ j ih =>
      intro z hz
      rw [iterate_succ_apply, ih _ (P.fW hz), hτ' z hz]
      push_cast
      ring
  have hτre : τ.re = 0 := by
    have h1 := hexp x hx
    have h2 : ‖exp τ‖ = 1 := by rw [hτ, h1, hμ]
    rw [norm_exp] at h2
    exact Real.exp_eq_one_iff _ |>.1 h2
  have hτI : τ = (τ.im : ℂ) * I := Complex.ext (by simp [hτre]) (by simp)
  have ht0 : τ.im ≠ 0 := fun h => hμ1 (by rw [← hexp x hx, ← hτ, hτI, h]; simp)
  have hτ0 : τ ≠ 0 := fun h => ht0 (by rw [h]; rfl)
  have hGa := hGd.analyticOnNhd P.Wo
  have hnc : ∀ z ∈ W, ¬ ∀ᶠ w in 𝓝 z, G w = G z := by
    intro z hz h
    have h1 : EqOn G (fun _ => G z) W := hGa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const P.Wc hz h
    exact hτ0 (by rw [hτ, h1 (P.fW hx), h1 hx, sub_self])
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ball (0 : ℂ) r ⊆ G '' W := by
    rcases hGa.is_constant_or_isOpen P.Wc with ⟨w, hw⟩ | hopen
    · exact absurd (Filter.mem_of_superset (P.Wo.mem_nhds hx) fun z hz => (hw z hz).trans (hw x hx).symm) (hnc x hx)
    · exact Metric.isOpen_iff.1 (hopen W subset_rfl P.Wo) 0 ⟨x, hx, hGx⟩
  obtain ⟨j, M, hM, hjM⟩ := near_period ht0 hr
  obtain ⟨z₁, hz₁, h1⟩ := hr' (show ((2 * Real.pi * M - j * τ.im : ℝ) : ℂ) * I ∈ ball (0 : ℂ) r by
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hjM)
  have h2 : G (f^[j] z₁) = M * (2 * Real.pi * I) := by
    rw [hiter j z₁ hz₁, h1]
    nth_rewrite 2 [hτI]
    push_cast
    ring
  obtain ⟨k, w, hw, h3⟩ := (hurwitz P.Wo hNd hG (P.iter_W j hz₁) (hnc _ (P.iter_W j hz₁))).exists
  have h4 := hinj k w hw x hx (by rw [h3, h2, hNx, exp_zero, Complex.exp_int_mul_two_pi_mul_I])
  rw [h3, h2, hNx] at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact hM (by exact_mod_cast h5)
  · exact two_pi_I_ne_zero h5

end Per

/-- **The attracting petals** at a fixed point `ζ` with multiplier `1`. If an orbit `x_k` tends to `ζ`, then discs about `x_k` which are large compared with
`|x_{k+1} - x_k|` lie in a set that is mapped into itself and is close to `ζ`. -/
theorem petal {ψ : ℂ → ℂ} {ζ : ℂ} (hψ : AnalyticAt ℂ ψ ζ) (h0 : ψ ζ = ζ) (h1 : deriv ψ ζ = 1) (hid : ¬ ∀ᶠ z in 𝓝 ζ, ψ z = z)
    {V : Set ℂ} (hV : V ∈ 𝓝 ζ) {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 ζ)) (hx0 : ∀ k, x k ≠ ζ) (hxs : ∀ᶠ k in atTop, x (k + 1) = ψ (x k)) :
    ∃ N ⊆ V, MapsTo ψ N N ∧ ∀ M > 0, ∀ᶠ k in atTop, ball (x k) (M * ‖x (k + 1) - x k‖) ⊆ N := by
  -- the normal form
  obtain ⟨n, h, hh, hh0, hne⟩ := (hψ.sub analyticAt_id).exists_eventuallyEq_pow_smul_nonzero_iff.2 (fun h => hid (h.mono fun z hz =>
    sub_eq_zero.1 hz))
  have hd : HasDerivAt (fun z => ψ z - z) 0 ζ := by
    have := hψ.differentiableAt.hasDerivAt.sub (hasDerivAt_id ζ)
    rw [h1, sub_self] at this
    exact this
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := by
    rcases n with _ | _ | q
    · exfalso
      have := hne.self_of_nhds
      simp only [Pi.sub_apply, id, h0, sub_self, pow_zero, one_smul] at this
      exact hh0 this.symm
    · exfalso
      have h2 : HasDerivAt (fun z => (z - ζ) ^ (0 + 1) • h z) (h ζ) ζ := by
        have h3 := ((hasDerivAt_id ζ).sub_const ζ).mul hh.differentiableAt.hasDerivAt
        simp only [id, sub_self, one_mul, zero_mul, add_zero] at h3
        refine h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        simp [smul_eq_mul]
      have h3 := hd.congr_of_eventuallyEq (hne.mono fun z hz => hz.symm)
      exact hh0 (h2.unique h3)
    · exact ⟨q, rfl⟩
  set p : ℕ := q + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
  set a : ℂ := h ζ with ha
  have hpa : (p : ℂ) * a ≠ 0 := mul_ne_zero hp0 hh0
  have hform : ∀ᶠ z in 𝓝 ζ, ψ z = ζ + (z - ζ) * (1 + (z - ζ) ^ p * h z) := by
    filter_upwards [hne] with z hz
    simp only [Pi.sub_apply, id, smul_eq_mul] at hz
    rw [hp]
    linear_combination hz
  -- the coordinate
  set u : ℂ → ℂ := fun z => -((p * a * (z - ζ) ^ p)⁻¹) with hu
  set e : ℂ → ℂ := dslope (fun w : ℂ => ((1 + w) ^ p)⁻¹) 0 with he
  have hde : HasDerivAt (fun w : ℂ => ((1 + w) ^ p)⁻¹) (-p) 0 := by
    have h2 : HasDerivAt (fun w : ℂ => 1 + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add 1
    have h3 := (h2.pow p).inv (by simp)
    exact h3.congr_deriv (by simp)
  have he0 : e 0 = -p := by rw [he, dslope_same, hde.deriv]
  have hec : ContinuousAt e 0 := continuousAt_dslope_same.2 hde.differentiableAt
  have hee : ∀ w : ℂ, ((1 + w) ^ p)⁻¹ = 1 + w * e w := fun w => by
    have := sub_smul_dslope (fun w : ℂ => ((1 + w) ^ p)⁻¹) 0 w
    simp only [sub_zero, smul_eq_mul, add_zero, one_pow, inv_one] at this
    rw [he]
    linear_combination -this
  have hus : ∀ z s : ℂ, u (ζ + (z - ζ) * (1 + s)) = u z * (1 + s * e s) := fun z s => by
    rw [← hee, hu]
    simp only
    rw [add_sub_cancel_left, mul_pow, ← mul_assoc, mul_inv, neg_mul]
  -- small `w`
  set w : ℂ → ℂ := fun z => (z - ζ) ^ p * h z with hw
  have hw0 : Tendsto w (𝓝 ζ) (𝓝 0) := by
    have h2 : ContinuousAt w ζ := by
      refine ContinuousAt.mul ?_ hh.continuousAt
      fun_prop
    have h3 : w ζ = 0 := by simp [hw, hp]
    rw [ContinuousAt, h3] at h2
    exact h2
  have huw : ∀ z, z ≠ ζ → u z * w z = -(h z / (p * a)) := fun z hz => by
    have h2 : (z - ζ) ^ p ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
    simp only [hu, hw]
    field_simp
  have hstep : ∀ᶠ z in 𝓝 ζ, z ≠ ζ → ‖u (ψ z) - u z - 1‖ < 1 / 4 := by
    have h2 : Tendsto (fun z => -(h z / (p * a)) * e (w z)) (𝓝 ζ) (𝓝 (-(a / (p * a)) * e 0)) := by
      refine ((hh.continuousAt.tendsto.div_const _).neg).mul ?_
      exact hec.tendsto.comp hw0
    have h3 : -(a / (p * a)) * e 0 = 1 := by rw [he0]; field_simp
    rw [h3] at h2
    filter_upwards [h2.eventually (ball_mem_nhds 1 (show (0 : ℝ) < 1 / 4 by norm_num)), hform] with z h4 h5 hz
    rw [h5, hus z (w z)]
    have h6 : u z * (1 + w z * e (w z)) - u z - 1 = -(h z / (p * a)) * e (w z) - 1 := by rw [← huw z hz]; ring
    rw [h6, ← dist_eq_norm]
    exact h4
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 (hstep.and hV)
  -- `u` is large only near `ζ`
  set A : ℝ := ‖(p : ℂ) * a‖ with hA
  have hA0 : 0 < A := norm_pos_iff.2 hpa
  set R₀ : ℝ := (A * δ ^ p)⁻¹ with hR₀
  have hR0 : 0 < R₀ := by positivity
  have hnear : ∀ z, R₀ < (u z).re → z ≠ ζ ∧ z ∈ ball ζ δ := by
    intro z hz
    have h2 : R₀ < ‖u z‖ := hz.trans_le (Complex.re_le_norm _)
    have hzζ : z ≠ ζ := fun h' => by
      rw [h'] at h2
      simp only [hu, sub_self, hp, zero_pow (Nat.succ_ne_zero q), mul_zero, inv_zero, neg_zero, norm_zero] at h2
      linarith
    refine ⟨hzζ, ?_⟩
    rw [mem_ball, dist_eq_norm]
    by_contra h'
    have h3 : δ ^ p ≤ ‖z - ζ‖ ^ p := pow_le_pow_left₀ hδ.le (not_lt.1 h') p
    have h4 : ‖u z‖ ≤ R₀ := by
      simp only [hu, norm_neg, norm_inv]
      rw [norm_mul, norm_pow, hR₀]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h3 hA0.le)
    linarith
  set N : Set ℂ := {z | R₀ < (u z).re} with hNdef
  have hre : ∀ z, z ≠ ζ → z ∈ ball ζ δ → (u z).re + 3 / 4 < (u (ψ z)).re := by
    intro z hz hzδ
    have h2 := (hδ' z hzδ).1 hz
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (u (ψ z) - u z - 1))).1
    simp only [sub_re, one_re] at h3
    linarith
  refine ⟨N, fun z hz => (hδ' z (hnear z hz).2).2, fun z hz => ?_, fun M hM => ?_⟩
  · have := hre z (hnear z hz).1 (hnear z hz).2
    change R₀ < _
    have hz' : R₀ < (u z).re := hz
    linarith
  -- the real part of `u (x k)` tends to `∞`
  have hgrow : Tendsto (fun k => (u (x k)).re) atTop atTop := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hxs.and (hx.eventually (ball_mem_nhds ζ hδ)))
    have h2 : ∀ j : ℕ, (u (x K)).re + 3 / 4 * j ≤ (u (x (K + j))).re := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h3 := hK (K + j) (by omega)
        have h4 := hre (x (K + j)) (hx0 _) h3.2
        rw [← h3.1] at h4
        push_cast
        rw [← add_assoc]
        linarith
    refine (tendsto_add_atTop_iff_nat K).1 (tendsto_atTop_mono (f := fun j : ℕ => (u (x K)).re + 3 / 4 * j) (fun j => ?_) ?_)
    · rw [add_comm j K]
      exact h2 j
    · exact tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  -- on the disc `u` changes by a bounded amount
  have hwx : Tendsto (fun k => w (x k)) atTop (𝓝 0) := hw0.comp hx
  have heb : ∀ᶠ s : ℂ in 𝓝 0, ‖e s‖ < p + 1 := by
    have h2 := hec.norm.tendsto
    rw [he0, norm_neg, Complex.norm_natCast] at h2
    exact h2.eventually (gt_mem_nhds (by linarith))
  obtain ⟨σ, hσ, hσ'⟩ := Metric.eventually_nhds_iff_ball.1 heb
  have hbnd : ∀ᶠ k in atTop, ‖h (x k) / (p * a)‖ < 2 := by
    have h2 : Tendsto (fun k => ‖h (x k) / (p * a)‖) atTop (𝓝 ‖a / (p * a)‖) := ((hh.continuousAt.tendsto.comp hx).div_const _).norm
    refine h2.eventually (gt_mem_nhds ?_)
    have h3 : a / (p * a) = (p : ℂ)⁻¹ := by field_simp
    rw [h3, norm_inv, Complex.norm_natCast]
    have h4 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    linarith [inv_le_one_of_one_le₀ h4]
  have hMw : ∀ᶠ k in atTop, M * ‖w (x k)‖ < σ := by
    have h2 : Tendsto (fun k => M * ‖w (x k)‖) atTop (𝓝 0) := by simpa using hwx.norm.const_mul M
    exact h2.eventually (gt_mem_nhds hσ)
  filter_upwards [hxs, hx.eventually hform, hbnd, hMw, hgrow.eventually_gt_atTop (R₀ + 2 * M * (p + 1))] with k h2 h3 h4 h5 h6 z hz
  change R₀ < _
  have h7 : x k - ζ ≠ 0 := sub_ne_zero.2 (hx0 k)
  set s : ℂ := (z - x k) / (x k - ζ) with hs
  have h8 : z = ζ + (x k - ζ) * (1 + s) := by rw [hs]; field_simp; ring
  have h9 : ‖s‖ ≤ M * ‖w (x k)‖ := by
    rw [mem_ball, dist_eq_norm, h2, h3] at hz
    have h10 : ζ + (x k - ζ) * (1 + (x k - ζ) ^ p * h (x k)) - x k = (x k - ζ) * w (x k) := by simp only [hw]; ring
    rw [h10, norm_mul] at hz
    rw [hs, norm_div, div_le_iff₀ (norm_pos_iff.2 h7)]
    linarith
  have h10 : ‖e s‖ < p + 1 := hσ' s (mem_ball_zero_iff.2 (h9.trans_lt h5))
  have h11 : ‖u z - u (x k)‖ ≤ 2 * M * (p + 1) := by
    rw [h8, hus (x k) s]
    have h12 : u (x k) * (1 + s * e s) - u (x k) = u (x k) * s * e s := by ring
    rw [h12, norm_mul, norm_mul]
    have h13 : ‖u (x k)‖ * ‖s‖ ≤ 2 * M := by
      have h14 : ‖u (x k)‖ * ‖w (x k)‖ < 2 := by rw [← norm_mul, huw _ (hx0 k), norm_neg]; exact h4
      calc ‖u (x k)‖ * ‖s‖ ≤ ‖u (x k)‖ * (M * ‖w (x k)‖) := by gcongr
        _ = M * (‖u (x k)‖ * ‖w (x k)‖) := by ring
        _ ≤ M * 2 := by gcongr
        _ = 2 * M := by ring
    exact mul_le_mul h13 h10.le (norm_nonneg _) (by positivity)
  have h12 := (abs_le.1 (Complex.abs_re_le_norm (u z - u (x k)))).1
  rw [sub_re] at h12
  linarith

namespace Per

variable {Ω W : Set ℂ} {f g : ℂ → ℂ} (P : Per Ω W f g)
include P

/-- The multiplier is not `1`, if `W` is a component of the complement of the closure of `B`. -/
theorem not_parabolic {ζ : ℂ} (hζΩ : ζ ∉ Ω) {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ ζ) (h0 : ψ ζ = ζ) (h1 : deriv ψ ζ = 1)
    (hid : ¬ ∀ᶠ z in 𝓝 ζ, ψ z = z) (hψf : ∀ᶠ z in 𝓝 ζ, z ∈ W → ψ z = f z) {B V : Set ℂ} (hV : V ∈ 𝓝 ζ)
    (hinv : ∀ N ⊆ V, MapsTo ψ N N → Disjoint N B)
    (hmax : ∀ D, IsOpen D → IsPreconnected D → (D ∩ W).Nonempty → Disjoint D B → D ⊆ W) {x : ℂ} (hx : x ∈ W)
    (hconv : Tendsto (fun k => f^[k] x) atTop (𝓝 ζ)) : False := by
  have hne : ∀ k, f^[k] x ≠ ζ := fun k e => hζΩ (e ▸ P.WΩ (P.iter_W k hx))
  obtain ⟨N, hNV, hN, hball⟩ := petal hψ h0 h1 hid hV hconv hne (by
    filter_upwards [hconv.eventually hψf] with k hk
    rw [iterate_succ_apply', hk (P.iter_W k hx)])
  have hNB := hinv N hNV hN
  obtain ⟨C, hC0, hC⟩ := P.bdd
  have hfx : f x ≠ x := fun e => hne 0 (by
    have h2 : ∀ k, f^[k] x = x := fun k => iterate_fixed e k
    have h3 := hconv.congr h2
    exact tendsto_nhds_unique tendsto_const_nhds h3)
  have hd : 0 < ‖f x - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hfx)
  set M : ℝ := 1 + 2 * C / ‖f x - x‖ + 1 with hM
  have hM0 : 1 < M := by
    have : 0 ≤ 2 * C / ‖f x - x‖ := by positivity
    linarith
  obtain ⟨k, hk⟩ := (hball M (by linarith)).exists
  set y : ℂ := f^[k] x with hy
  have hyW : y ∈ W := P.iter_W k hx
  have hstep : f^[k + 1] x = f y := iterate_succ_apply' _ _ _
  rw [hstep] at hk
  have hgy : g^[k] y = x := P.giter_iter k hx
  have hgfy : g^[k] (f y) = f x := by
    rw [← hstep, iterate_succ_apply]
    exact P.giter_iter k (P.fW hx)
  have hfy : 0 < ‖f y - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hfx (by rw [← hgfy, e, hgy]))
  set r : ℝ := M * ‖f y - y‖ with hr
  have hr0 : 0 < r := by positivity
  have hDW : ball y r ⊆ W := hmax _ isOpen_ball (convex_ball _ _).isPreconnected ⟨y, mem_ball_self hr0, hyW⟩ (hNB.mono_left hk)
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := g^[k]) (c := y) (R₁ := r) (R₂ := 2 * C) (z := f y)
    ((P.giter_d k).mono (hDW.trans P.WΩ)) (fun z hz => by
      have h3 := hC _ (P.giter_Ω k (P.WΩ (hDW hz)))
      have h4 := hC _ (P.giter_Ω k (P.WΩ hyW))
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (g^[k] z) (g^[k] y)]) (by
      rw [mem_ball, dist_eq_norm, hr]
      nlinarith)
  rw [hgy, hgfy, dist_eq_norm, dist_eq_norm] at h2
  have h3 : 2 * C / r * ‖f y - y‖ = 2 * C / M := by rw [hr]; field_simp
  rw [h3, le_div_iff₀ (by linarith)] at h2
  have h4 : ‖f x - x‖ * M = 2 * ‖f x - x‖ + 2 * C := by rw [hM]; field_simp; ring
  rw [h4] at h2
  linarith

/-- **Step 3**: there is no such `W`. -/
theorem no_periodic (hW : W.Nonempty)
    (h1 : ∀ x ∈ W, ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ y, Tendsto (fun k => f^[k] x) U (𝓝 y) → y ∉ Ω)
    {Z : Set ℂ} (hZ : Z.Finite) (hfix : ∀ x ∈ W, ∀ U : Ultrafilter ℕ, ∀ y, Tendsto (fun k => f^[k] x) U (𝓝 y) →
      Tendsto (fun k => f^[k] (f x)) U (𝓝 y) → y ∈ Z) {B : Set ℂ} (hBW : Disjoint B W)
    (hmax : ∀ D, IsOpen D → IsPreconnected D → (D ∩ W).Nonempty → Disjoint D B → D ⊆ W)
    (hloc : ∀ ζ ∈ Z, ζ ∉ Ω → ζ ∈ closure B ∧ (∃ ℓ : ℂ → ℂ, ContinuousOn ℓ Ω ∧ ∀ z ∈ Ω, exp (ℓ z) = z - ζ) ∧
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ ζ ∧ ψ ζ = ζ ∧ (¬ ∀ᶠ z in 𝓝 ζ, ψ z = z) ∧ (∀ᶠ z in 𝓝 ζ, z ∈ W → ψ z = f z) ∧
        ∃ V ∈ 𝓝 ζ, ∀ N ⊆ V, MapsTo ψ N N → Disjoint N B) : False := by
  obtain ⟨x, hx⟩ := hW
  obtain ⟨ζ, hζZ, hζΩ, hconv⟩ := P.tendsto_fixed h1 hZ hfix hx
  obtain ⟨hcl, ⟨ℓ, hℓ, hℓe⟩, ψ, hψ, h0, hid, hψf, V, hV, hinv⟩ := hloc ζ hζZ hζΩ
  have hconv' : ∀ z ∈ W, Tendsto (fun k => f^[k] z) atTop (𝓝 ζ) := fun z hz => by
    have := (P.step_zero h1 hx hz).add hconv
    rw [zero_add] at this
    exact this.congr fun k => sub_add_cancel _ _
  have hne : ∀ k, f^[k] x ≠ ζ := fun k e => hζΩ (e ▸ P.WΩ (P.iter_W k hx))
  set μ : ℂ := deriv ψ ζ with hμ
  rcases lt_trichotomy ‖μ‖ 1 with hlt | heq | hgt
  · -- an attracting point has a neighbourhood that is mapped into itself
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ((linear_near hψ h0 (sub_pos.2 hlt)).and hV)
    have hmaps : MapsTo ψ (ball ζ r) (ball ζ r) := fun z hz => by
      have h2 := (hr' z hz).1
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have h3 := norm_add_le (ψ z - ζ - (z - ζ) * μ) ((z - ζ) * μ)
      rw [sub_add_cancel, norm_mul] at h3
      nlinarith
    obtain ⟨b, hb, hbB⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
    exact Set.disjoint_left.1 (hinv _ (fun z hz => (hr' z hz).2) hmaps) hb hbB
  · by_cases h2 : μ = 1
    · exact P.not_parabolic hζΩ hψ h0 h2 hid hψf hV hinv hmax hx hconv
    · refine P.not_rotation hζΩ hℓ hℓe heq h2 ⟨x, hx⟩ hconv' fun c hc => ?_
      filter_upwards [linear_near hψ h0 hc, hψf] with z hz hz' hzW
      rw [← hz' hzW]
      exact hz
  · -- a repelling point does not attract
    have h2 : ∀ᶠ k in atTop, ‖f^[k] x - ζ‖ ≤ ‖f^[k + 1] x - ζ‖ := by
      filter_upwards [hconv.eventually (linear_near hψ h0 (sub_pos.2 hgt)), hconv.eventually hψf] with k hk hk'
      rw [iterate_succ_apply', ← hk' (P.iter_W k hx)]
      have h3 := norm_sub_norm_le ((f^[k] x - ζ) * μ) (ψ (f^[k] x) - ζ)
      rw [norm_sub_rev ((f^[k] x - ζ) * μ), norm_mul] at h3
      nlinarith
    obtain ⟨K, hK⟩ := eventually_atTop.1 h2
    have h3 : ∀ j, ‖f^[K] x - ζ‖ ≤ ‖f^[K + j] x - ζ‖ := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact ih.trans (hK (K + j) (by omega))
    have h4 : Tendsto (fun j => ‖f^[K + j] x - ζ‖) atTop (𝓝 0) := by
      have h5 : Tendsto (fun j => f^[K + j] x) atTop (𝓝 ζ) := hconv.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j K) tendsto_id)
      have h6 := (h5.sub_const ζ).norm
      rwa [sub_self, norm_zero] at h6
    have h5 := ge_of_tendsto' h4 h3
    exact hne K (sub_eq_zero.1 (norm_le_zero_iff.1 h5))

end Per

end Gasket
