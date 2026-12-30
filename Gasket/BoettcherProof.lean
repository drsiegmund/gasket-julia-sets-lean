import Gasket.BoettcherNear

/-!
# Proof of Böttcher's theorem with its global form

`boettcher : Boettcher`. In the coordinate `ζ = log w` the inverse of the Böttcher coordinate is a `2πi`-periodic holomorphic function `g` with
`P(g(ζ)) = g(nζ) Q(g(ζ))`. It exists in a half-plane `{Re ζ > R}` by `exists_E`. It can be continued to `{Re ζ > 0}`, unless the immediate basin
contains a critical point which is not an iterated preimage of `∞`.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

/-- the half-plane coordinate near `∞`: `g₀` is defined for `Re ζ > R` -/
structure NearCoord (P Q : ℂ[X]) (n : ℕ) (R : ℝ) (E g₀ : ℂ → ℂ) : Prop where
  pos : 0 < R
  def_ : ∀ z, g₀ z = exp (z + E z)
  diff : DifferentiableOn ℂ g₀ (RH R)
  bound : ∀ z ∈ RH R, ‖E z‖ ≤ 1
  per : ∀ z (k : ℤ), g₀ (z + k * (2 * Real.pi * I)) = g₀ z
  small : ∀ ε > 0, ∃ T, R ≤ T ∧ ∀ z ∈ RH T, ‖E z‖ ≤ ε
  eq : ∀ z ∈ RH R, P.eval (g₀ z) = g₀ (n * z) * Q.eval (g₀ z)
  inj : ∀ a ∈ RH R, ∀ b ∈ RH R, g₀ a = g₀ b → ∃ k : ℤ, a = b + k * (2 * Real.pi * I)
  surj : ∀ T, R ≤ T → ∀ z : ℂ, Real.exp (T + 1) < ‖z‖ → ∃ a ∈ RH T, g₀ a = z

theorem exists_nearCoord (D : RatData P Q n) : ∃ R E g₀, NearCoord P Q n R E g₀ := by
  obtain ⟨R, E, hR, hd, hb, hper, hsm, heq⟩ := exists_E D
  have hcon : ∀ {a b : ℂ}, a ∈ RH (R + 2) → b ∈ RH (R + 2) → ‖E a - E b‖ ≤ 1 / 2 * ‖a - b‖ := fun ha hb' => contr_RH two_pos hd hb ha hb'
  have hsub : RH (R + 2) ⊆ RH R := RH_subset (by linarith)
  refine ⟨R + 2, E, fun z => exp (z + E z), by linarith, fun _ => rfl, ?_, fun z hz => hb z (hsub hz), ?_, ?_, fun z hz => heq z (hsub hz), ?_, ?_⟩
  · exact (differentiableOn_id.add (hd.mono hsub)).cexp
  · intro z k
    change exp _ = exp _
    rw [hper, show z + k * (2 * Real.pi * I) + E z = z + E z + k * (2 * Real.pi * I) by ring, exp_add _ (k * (2 * Real.pi * I)), exp_int_mul_two_pi_mul_I, mul_one]
  · intro ε hε
    obtain ⟨T, h1, h2⟩ := hsm ε hε
    exact ⟨max T (R + 2), le_max_right _ _, fun z hz => h2 z (RH_subset (le_max_left _ _) hz)⟩
  · intro a ha b hb' h
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
    refine ⟨k, ?_⟩
    have h1 : b + k * (2 * Real.pi * I) ∈ RH (R + 2) := by rw [mem_RH] at hb' ⊢; simpa using hb'
    have h2 := hcon h1 ha
    rw [hper] at h2
    have h3 : a - (b + k * (2 * Real.pi * I)) = E b - E a := by linear_combination hk
    rw [← h3, norm_sub_rev _ a] at h2
    have h4 := norm_nonneg (a - (b + k * (2 * Real.pi * I)))
    exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
  · intro T hT z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz)
    set c := log z with hc
    have hcre : T + 1 < c.re := by rw [hc, log_re]; exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz0)).2 hz
    have hball : closedBall c 1 ⊆ RH T := by
      intro w hw
      rw [mem_closedBall, dist_eq] at hw
      have := (abs_le.1 ((abs_re_le_norm (w - c)).trans hw)).1
      rw [mem_RH]; rw [sub_re] at this; linarith
    have hball' : closedBall c 1 ⊆ RH (R + 2) := hball.trans (RH_subset hT)
    have hmaps : MapsTo (fun w => c - E w) (closedBall c 1) (closedBall c 1) := by
      intro w hw
      rw [mem_closedBall, dist_eq, sub_sub_cancel_left, norm_neg]; exact hb w (hsub (hball' hw))
    have hK : ContractingWith (1 / 2) (hmaps.restrict (fun w => c - E w) _ _) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq, dist_eq]
      simp only [MapsTo.val_restrict_apply]
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      have := hcon (hball' x.2) (hball' y.2)
      simpa using this
    obtain ⟨w, hw1, hw2, -⟩ := hK.exists_fixedPoint' isClosed_closedBall.isComplete hmaps (mem_closedBall_self zero_le_one) (edist_ne_top _ _)
    refine ⟨w, hball hw1, ?_⟩
    have h1 : c - E w = w := hw2
    change exp (w + E w) = z
    rw [show w + E w = c by linear_combination -h1, hc, exp_log hz0]

/-- a holomorphic extension of `g₀` to `{Re ζ > r}` -/
structure Extn (P Q : ℂ[X]) (n : ℕ) (R : ℝ) (E g₀ : ℂ → ℂ) (r : ℝ) (g : ℂ → ℂ) : Prop where
  near : NearCoord P Q n R E g₀
  data : RatData P Q n
  nonneg : 0 ≤ r
  le : r ≤ R
  diff : DifferentiableOn ℂ g (RH r)
  ext : EqOn g g₀ (RH R)

namespace Extn

variable {R r : ℝ} {E g₀ g : ℂ → ℂ} (X : Extn P Q n R E g₀ r g)
include X

theorem mul_mem {z : ℂ} (hz : z ∈ RH r) : (n : ℂ) * z ∈ RH r := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast X.data.hn
  have := X.nonneg
  rw [mem_RH] at hz ⊢
  rw [show ((n : ℂ) * z).re = n * z.re by simp]; nlinarith

theorem pow_mul_mem {z : ℂ} (hz : z ∈ RH r) (k : ℕ) : (n : ℂ) ^ k * z ∈ RH r := by
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [pow_succ', mul_assoc]; exact X.mul_mem ih

theorem per1 {z : ℂ} (hz : z ∈ RH r) : g (z + 2 * Real.pi * I) = g z := by
  have hs : ∀ s, MapsTo (fun z : ℂ => z + 2 * Real.pi * I) (RH s) (RH s) := by intro s w hw; rw [mem_RH] at hw ⊢; simpa using hw
  refine ident_RH (f := fun z => g (z + 2 * Real.pi * I)) (s := R) (X.diff.comp (by fun_prop) (hs r)) X.diff (fun w hw => ?_) hz
  change g _ = _
  rw [X.ext (hs R hw), X.ext hw]
  have := X.near.per w 1
  simpa using this

theorem per {z : ℂ} (hz : z ∈ RH r) (k : ℤ) : g (z + k * (2 * Real.pi * I)) = g z := by
  have hs : ∀ (j : ℤ), MapsTo (fun z : ℂ => z + j * (2 * Real.pi * I)) (RH r) (RH r) := by intro j w hw; rw [mem_RH] at hw ⊢; simpa using hw
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => exact Eq.trans (congrArg g (by push_cast; ring)) ((X.per1 (hs i hz)).trans ih)
  | pred i ih => exact ((X.per1 (hs (-(i : ℤ) - 1) hz)).symm.trans (congrArg g (by push_cast; ring))).trans ih

theorem eq_of_exp {a b : ℂ} (ha : a ∈ RH r) (h : exp a = exp b) : g a = g b := per_exp (fun _ hz => X.per1 hz) ha h

theorem eq {z : ℂ} (hz : z ∈ RH r) : P.eval (g z) = g (n * z) * Q.eval (g z) := by
  have h1 : DifferentiableOn ℂ (fun z => P.eval (g z)) (RH r) := P.differentiable.comp_differentiableOn X.diff
  have h2 : DifferentiableOn ℂ (fun z => g (n * z) * Q.eval (g z)) (RH r) :=
    (X.diff.comp (by fun_prop) fun z hz => X.mul_mem hz).mul (Q.differentiable.comp_differentiableOn X.diff)
  refine ident_RH (s := R) h1 h2 (fun w hw => ?_) hz
  have hw' : (n : ℂ) * w ∈ RH R := by
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast X.data.hn
    have := X.near.pos
    rw [mem_RH] at hw ⊢
    rw [show ((n : ℂ) * w).re = n * w.re by simp]; nlinarith
  change P.eval (g w) = g (n * w) * Q.eval (g w)
  rw [X.ext hw, X.ext hw']; exact X.near.eq w hw

theorem map {z : ℂ} (hz : z ∈ RH r) : ratMap P Q (g z : Sph) = (g (n * z) : Sph) :=
  ratMap_eq_coe.2 ⟨X.data.Q_ne_zero (X.eq hz), X.eq hz⟩

theorem iter {z : ℂ} (hz : z ∈ RH r) (k : ℕ) : (ratMap P Q)^[k] (g z : Sph) = (g ((n : ℂ) ^ k * z) : Sph) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, X.map (X.pow_mul_mem hz k), pow_succ', mul_assoc]

/-- `|g(ζ)| ≥ exp(Re ζ - 1)` near `∞` -/
theorem lower {z : ℂ} (hz : z ∈ RH R) : Real.exp (z.re - 1) ≤ ‖g z‖ := by
  rw [X.ext hz, X.near.def_, norm_exp, add_re]
  have := (abs_le.1 ((abs_re_le_norm (E z)).trans (X.near.bound z hz))).1
  exact Real.exp_le_exp.2 (by linarith)

theorem pow_large {z : ℂ} (hz : 0 < z.re) (T : ℝ) : ∃ k : ℕ, (n : ℂ) ^ k * z ∈ RH T := by
  have hn : (1 : ℝ) < n := by exact_mod_cast X.data.hn
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (T / z.re) hn
  refine ⟨k, ?_⟩
  rw [mem_RH, show ((n : ℂ) ^ k * z).re = (n : ℝ) ^ k * z.re by rw [← ofReal_natCast, ← ofReal_pow, re_ofReal_mul]]
  rwa [div_lt_iff₀ hz] at hk

theorem re_pos {z : ℂ} (hz : z ∈ RH r) : 0 < z.re := lt_of_le_of_lt X.nonneg hz

theorem mem_basin {z : ℂ} (hz : z ∈ RH r) : (g z : Sph) ∈ ratBasin P Q := by
  obtain ⟨K, hK, hKb, -⟩ := X.data.exists_trap
  obtain ⟨k, hk⟩ := X.pow_large (X.re_pos hz) (max R (K + 1))
  rw [← ratMap_iter_mem_ratBasin k, X.iter hz]
  apply hKb
  rw [coe_mem_nbInf]
  have h1 := X.lower (RH_subset (le_max_left _ _) hk)
  have h2 := Real.add_one_le_exp (((n : ℂ) ^ k * z).re - 1)
  have h3 : K + 1 < ((n : ℂ) ^ k * z).re := lt_of_le_of_lt (le_max_right _ _) hk
  linarith

theorem isPreconnected_image : IsPreconnected ((fun z => (g z : Sph)) '' RH r) :=
  (convex_RH r).isPreconnected.image _ (continuous_coe.comp_continuousOn X.diff.continuousOn)

theorem infty_mem_closure : ∞ ∈ closure ((fun z => (g z : Sph)) '' RH r) := by
  have h1 : Tendsto (fun x : ℝ => ‖g (x : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1 + 1) tendsto_id)
    filter_upwards [eventually_gt_atTop R] with x hx
    have := X.lower (z := (x : ℂ)) (by rw [mem_RH, ofReal_re]; exact hx)
    rw [ofReal_re] at this
    have h2 := Real.add_one_le_exp (x - 1)
    simp only [id]; linarith
  rw [tendsto_norm_atTop_iff_cobounded] at h1
  refine mem_closure_of_tendsto (tendsto_coe_cobounded.comp h1) ?_
  filter_upwards [eventually_gt_atTop r] with x hx using ⟨x, by rw [mem_RH, ofReal_re]; exact hx, rfl⟩

/-- points of the basin in the closure of the image lie in the immediate basin -/
theorem mem_imm {x : Sph} (hx : x ∈ closure ((fun z => (g z : Sph)) '' RH r)) (hb : x ∈ ratBasin P Q) : x ∈ immBasin (ratMap P Q) := by
  have h1 : IsPreconnected (insert x (insert ∞ ((fun z => (g z : Sph)) '' RH r))) :=
    X.isPreconnected_image.subset_closure (fun y hy => mem_insert_of_mem _ (mem_insert_of_mem _ hy))
      (insert_subset hx (insert_subset X.infty_mem_closure subset_closure))
  refine h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_insert _ _)) ?_ (mem_insert _ _)
  refine insert_subset hb (insert_subset infty_mem_ratBasin ?_)
  rintro _ ⟨z, hz, rfl⟩; exact X.mem_basin hz

/-- the values are not critical, also the limits at the boundary -/
theorem noncrit (hcrit : ∀ c : ℂ, (c : Sph) ∈ immBasin (ratMap P Q) → (wron P Q).eval c = 0 → ∃ k, (ratMap P Q)^[k] (c : Sph) = ∞)
    {L w : ℂ} (hL : (L : Sph) ∈ closure ((fun z => (g z : Sph)) '' RH r)) (hw : w ∈ RH r) (h : P.eval L = g w * Q.eval L) :
    (wron P Q).eval L ≠ 0 := by
  intro h0
  have h1 : ratMap P Q (L : Sph) = (g w : Sph) := ratMap_eq_coe.2 ⟨X.data.Q_ne_zero h, h⟩
  have h2 : (L : Sph) ∈ ratBasin P Q := by rw [← ratMap_mem_ratBasin, h1]; exact X.mem_basin hw
  obtain ⟨k, hk⟩ := hcrit L (X.mem_imm hL h2) h0
  cases k with
  | zero => exact coe_ne_infty L hk
  | succ k => rw [iterate_succ_apply, h1, X.iter hw] at hk; exact coe_ne_infty _ hk

theorem noncrit' (hcrit : ∀ c : ℂ, (c : Sph) ∈ immBasin (ratMap P Q) → (wron P Q).eval c = 0 → ∃ k, (ratMap P Q)^[k] (c : Sph) = ∞)
    {z : ℂ} (hz : z ∈ RH r) : (wron P Q).eval (g z) ≠ 0 :=
  X.noncrit hcrit (subset_closure ⟨z, hz, rfl⟩) (X.mul_mem hz) (X.eq hz)

/-- one step of the continuation -/
theorem step (hcrit : ∀ c : ℂ, (c : Sph) ∈ immBasin (ratMap P Q) → (wron P Q).eval c = 0 → ∃ k, (ratMap P Q)^[k] (c : Sph) = ∞) (hr : 0 < r) :
    ∃ r' < r, ∃ G, DifferentiableOn ℂ G (RH r') ∧ EqOn G g (RH r) := by
  refine glue X.diff (fun z hz => X.per1 hz) fun z₀ hz₀ => ?_
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast X.data.hn
  have hnz : (n : ℂ) * z₀ ∈ RH r := by
    rw [mem_RH, show ((n : ℂ) * z₀).re = n * z₀.re by simp, hz₀]; nlinarith
  have hh : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun z => g (n * z)) z := by
    have h1 : ∀ᶠ z in 𝓝 z₀, (n : ℂ) * z ∈ RH r := (continuous_const.mul continuous_id).continuousAt.eventually_mem ((isOpen_RH r).mem_nhds hnz)
    filter_upwards [h1] with z hz
    exact ((X.diff _ hz).differentiableAt ((isOpen_RH r).mem_nhds hz)).comp z (by fun_prop)
  obtain ⟨L, hL⟩ := exists_cluster X.data (mem_closure_RH hz₀) hh.self_of_nhds.continuousAt fun z hz => X.eq hz
  refine local_ext X.data (isOpen_RH r) (convex_RH r) X.diff hh (fun z hz => X.eq hz) hL ?_
  obtain ⟨U, hU1, hU2⟩ := mapClusterPt_iff_ultrafilter.1 hL
  have hUA : ∀ᶠ z in (U : Filter ℂ), z ∈ RH r := hU1 self_mem_nhdsWithin
  have hPL : P.eval L = g (n * z₀) * Q.eval L := by
    refine tendsto_nhds_unique ((P.continuous.tendsto L).comp hU2)
      (((hh.self_of_nhds.continuousAt.tendsto.mono_left (hU1.trans nhdsWithin_le_nhds)).mul ((Q.continuous.tendsto L).comp hU2)).congr' ?_)
    filter_upwards [hUA] with z hz using (X.eq hz).symm
  refine X.noncrit hcrit (mem_closure_of_tendsto ((continuous_coe.tendsto L).comp hU2) ?_) hnz hPL
  filter_upwards [hUA] with z hz using ⟨z, hz, rfl⟩

end Extn

/-- the coordinate in the whole half-plane `{Re ζ > 0}` -/
theorem exists_full (D : RatData P Q n)
    (hcrit : ∀ c : ℂ, (c : Sph) ∈ immBasin (ratMap P Q) → (wron P Q).eval c = 0 → ∃ k, (ratMap P Q)^[k] (c : Sph) = ∞) :
    ∃ R E g₀ g, Extn P Q n R E g₀ 0 g := by
  obtain ⟨R, E, g₀, N⟩ := exists_nearCoord D
  obtain ⟨g, h1, h2⟩ := extend N.pos N.diff fun r hr hrR g hg he => (Extn.mk N D hr.le hrR hg he).step hcrit hr
  exact ⟨R, E, g₀, g, N, D, le_rfl, N.pos.le, h1, h2⟩

namespace Extn

variable {R : ℝ} {E g₀ g : ℂ → ℂ} (X : Extn P Q n R E g₀ 0 g)
include X

theorem inj (hcrit : ∀ c : ℂ, (c : Sph) ∈ immBasin (ratMap P Q) → (wron P Q).eval c = 0 → ∃ k, (ratMap P Q)^[k] (c : Sph) = ∞)
    {a b : ℂ} (ha : a ∈ RH 0) (hb : b ∈ RH 0) (h : g a = g b) : ∃ k : ℤ, a = b + k * (2 * Real.pi * I) := by
  have hn0 : (n : ℂ) ≠ 0 := by have := X.data.hn; exact_mod_cast (by omega : n ≠ 0)
  -- it holds after sufficiently many iterations; then one goes back step by step
  have back : ∀ a ∈ RH 0, ∀ b ∈ RH 0, g a = g b → (∃ k : ℤ, (n : ℂ) * a = n * b + k * (2 * Real.pi * I)) → ∃ k : ℤ, a = b + k * (2 * Real.pi * I) := by
    intro a ha b hb h ⟨k, hk⟩
    set d := a - b with hd
    have hnd : (n : ℂ) * d = k * (2 * Real.pi * I) := by rw [hd, mul_sub, hk]; ring
    have hdre : d.re = 0 := by
      have h1 : ((n : ℂ) * d).re = 0 := by rw [hnd]; simp
      rw [show ((n : ℂ) * d).re = n * d.re by simp] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn0)
    have hs : ∀ s, MapsTo (fun z : ℂ => z + d) (RH s) (RH s) := by intro s w hw; rw [mem_RH] at hw ⊢; rw [add_re, hdre, add_zero]; exact hw
    have key : EqOn (fun z => g (z + d)) g (RH 0) := by
      refine solution_unique X.data (isOpen_RH 0) (convex_RH 0).isPreconnected (h := fun z => g (n * z)) (X.diff.comp (by fun_prop) (hs 0)) X.diff
        (fun z hz => ?_) (fun z hz => X.eq hz) hb ?_ ?_
      · change P.eval (g (z + d)) = _ * Q.eval (g (z + d))
        rw [X.eq (hs 0 hz), mul_add, hnd, X.per (X.mul_mem hz)]
      · change g (b + d) = g b
        rw [hd, add_sub_cancel, h]
      · change (wron P Q).eval (g (b + d)) ≠ 0
        exact X.noncrit' hcrit (hs 0 hb)
    have hp : ((R + 1 : ℝ) : ℂ) ∈ RH R := by rw [mem_RH, ofReal_re]; linarith
    have h1 := key (RH_subset X.near.pos.le hp)
    change g (_ + d) = _ at h1
    rw [X.ext (hs R hp), X.ext hp] at h1
    obtain ⟨j, hj⟩ := X.near.inj _ (hs R hp) _ hp h1
    exact ⟨j, by linear_combination hj + hd⟩
  have all : ∀ k : ℕ, ∀ a ∈ RH 0, ∀ b ∈ RH 0, g a = g b → (n : ℂ) ^ k * a ∈ RH R → (n : ℂ) ^ k * b ∈ RH R → ∃ j : ℤ, a = b + j * (2 * Real.pi * I) := by
    intro k
    induction k with
    | zero =>
      intro a _ b _ h h1 h2
      rw [pow_zero, one_mul] at h1 h2
      rw [X.ext h1, X.ext h2] at h
      exact X.near.inj _ h1 _ h2 h
    | succ k ih =>
      intro a ha b hb h h1 h2
      refine back a ha b hb h (ih _ (X.mul_mem ha) _ (X.mul_mem hb) ?_ (by rwa [← mul_assoc, ← pow_succ]) (by rwa [← mul_assoc, ← pow_succ]))
      have h3 := X.map ha
      rw [h, X.map hb] at h3
      exact (coe_injective h3).symm
  obtain ⟨k₁, h1⟩ := X.pow_large ha R
  obtain ⟨k₂, h2⟩ := X.pow_large hb R
  have mono : ∀ {z : ℂ} {i j : ℕ}, i ≤ j → z ∈ RH 0 → (n : ℂ) ^ i * z ∈ RH R → (n : ℂ) ^ j * z ∈ RH R := by
    intro z i j hij _ h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact h
    | succ d ih =>
      have h3 := ih (by omega)
      have hn : (2 : ℝ) ≤ n := by exact_mod_cast X.data.hn
      have h4 := X.near.pos
      rw [show i + (d + 1) = (i + d) + 1 by ring, pow_succ', mul_assoc, mem_RH]
      rw [mem_RH] at h3
      rw [show ((n : ℂ) * ((n : ℂ) ^ (i + d) * z)).re = n * ((n : ℂ) ^ (i + d) * z).re by simp]; nlinarith
  exact all (max k₁ k₂) a ha b hb h (mono (le_max_left _ _) ha h1) (mono (le_max_right _ _) hb h2)

/-- `g ∘ log` is holomorphic, although `log` has a cut -/
theorem differentiableAt_log {w : ℂ} (hw : 1 < ‖w‖) : DifferentiableAt ℂ (fun w => g (log w)) w :=
  differentiableAt_comp_log X.diff (fun _ hz => X.per1 hz) hw

theorem continuousAt_log {w : ℂ} (hw : 1 < ‖w‖) : ContinuousAt (fun w => g (log w)) w := (X.differentiableAt_log hw).continuousAt

/-- the image is the immediate basin without `∞` -/
theorem image_eq (hcrit : ∀ c : ℂ, (c : Sph) ∈ immBasin (ratMap P Q) → (wron P Q).eval c = 0 → ∃ k, (ratMap P Q)^[k] (c : Sph) = ∞) :
    (fun z => (g z : Sph)) '' RH 0 = immBasin (ratMap P Q) \ {∞} := by
  have hR := X.near.pos
  set I₀ : Set Sph := (fun z => (g z : Sph)) '' RH 0 with hI₀
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨X.mem_imm (subset_closure ⟨z, hz, rfl⟩) (X.mem_basin hz), coe_ne_infty _⟩
  -- a neighbourhood of `∞`
  have hnear : ∀ T, R ≤ T → ∀ y ∈ nbInf (Real.exp (T + 1)), y ≠ ∞ → ∃ a ∈ RH T, (g a : Sph) = y := by
    intro T hT y hy hne
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hne
    | coe z =>
      obtain ⟨a, ha, h⟩ := X.near.surj T hT z (coe_mem_nbInf.1 hy)
      exact ⟨a, ha, by rw [X.ext (RH_subset hT ha), h]⟩
  have hopen : IsOpen (insert ∞ I₀) := by
    have h1 : insert ∞ I₀ = I₀ ∪ nbInf (Real.exp (R + 1)) := by
      apply subset_antisymm
      · exact insert_subset (Or.inr (infty_mem_nbInf _)) subset_union_left
      · rintro y (hy | hy)
        · exact mem_insert_of_mem _ hy
        · by_cases h : y = ∞
          · exact h ▸ mem_insert _ _
          · obtain ⟨a, ha, h2⟩ := hnear R le_rfl y hy h
            exact mem_insert_of_mem _ ⟨a, RH_subset hR.le ha, h2⟩
    rw [h1]
    refine IsOpen.union ?_ (isOpen_nbInf _)
    have h2 : IsOpen (g '' RH 0) := by
      rcases (X.diff.analyticOnNhd (isOpen_RH 0)).is_constant_or_isOpen (convex_RH 0).isPreconnected with ⟨w, hw⟩ | h
      · exfalso
        have hp : ((max R (‖w‖ + 1) + 1 : ℝ) : ℂ) ∈ RH R := by rw [mem_RH, ofReal_re]; linarith [le_max_left R (‖w‖ + 1)]
        have h3 := X.lower hp
        rw [hw _ (RH_subset hR.le hp), ofReal_re] at h3
        have h4 := Real.add_one_le_exp (max R (‖w‖ + 1) + 1 - 1)
        linarith [le_max_right R (‖w‖ + 1)]
      · exact h _ subset_rfl (isOpen_RH 0)
    have h3 : I₀ = (fun z : ℂ => (z : Sph)) '' (g '' RH 0) := by rw [image_image]
    rw [h3]; exact isOpen_image_coe.2 h2
  have hclosed : closure (insert ∞ I₀) ∩ ratBasin P Q ⊆ insert ∞ I₀ := by
    rintro x ⟨hx1, hx2⟩
    induction x using OnePoint.rec with
    | infty => exact mem_insert _ _
    | coe z =>
      set T := R with hT
      have hx2' : Tendsto (fun k => (ratMap P Q)^[k] (z : Sph)) atTop (𝓝 ∞) := hx2
      obtain ⟨k, hk⟩ := (hx2'.eventually ((isOpen_nbInf (Real.exp (T + 1))).mem_nhds (infty_mem_nbInf _))).exists
      have hnk : (0 : ℝ) < (n : ℝ) ^ k := by have := X.data.hn; positivity
      set V : Set Sph := (ratMap P Q)^[k] ⁻¹' nbInf (Real.exp (T + 1)) ∩ (↑) '' ball (0 : ℂ) (‖z‖ + 1) with hV
      have hVo : IsOpen V := ((isOpen_nbInf _).preimage (X.data.ratMap_continuous.iterate k)).inter (isOpen_image_coe.2 isOpen_ball)
      have hzV : (z : Sph) ∈ V := ⟨hk, z, by rw [mem_ball_zero_iff]; linarith, rfl⟩
      set t₂ := max R (Real.log (‖z‖ + 1) + 1) with ht₂
      set A : Set ℂ := {w | Real.exp (T / n ^ k) ≤ ‖w‖} ∩ closedBall 0 (Real.exp t₂) with hA
      have hAc : IsCompact A := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
      have hT0 : 0 < T / n ^ k := div_pos hR hnk
      have hAlog : ∀ w ∈ A, 1 < ‖w‖ := fun w hw => lt_of_lt_of_le (Real.one_lt_exp_iff.2 hT0) hw.1
      have hψ : ContinuousOn (fun w => g (log w)) A := by
        intro w hw
        exact (X.continuousAt_log (hAlog w hw)).continuousWithinAt
      have hcl : IsClosed ((fun w : ℂ => (g (log w) : Sph)) '' A) :=
        (hAc.image_of_continuousOn (continuous_coe.comp_continuousOn hψ)).isClosed
      have hsub : V ∩ insert ∞ I₀ ⊆ (fun w : ℂ => (g (log w) : Sph)) '' A := by
        rintro y ⟨⟨hy1, u, hu, rfl⟩, hy2⟩
        rcases hy2 with hy2 | ⟨a, ha, hau⟩
        · exact absurd hy2 (coe_ne_infty u)
        have hau' : g a = u := coe_injective hau
        rw [← hau'] at hu hy1 ⊢
        refine ⟨exp a, ⟨?_, ?_⟩, ?_⟩
        · rw [mem_preimage, X.iter ha] at hy1
          obtain ⟨b, hb, hb2⟩ := hnear T le_rfl _ hy1 (coe_ne_infty _)
          obtain ⟨j, hj⟩ := X.inj hcrit (RH_subset hR.le hb) (X.pow_mul_mem ha k) (coe_injective hb2)
          rw [mem_ofPred_eq, norm_exp, Real.exp_le_exp, div_le_iff₀ hnk]
          have h5 : b.re = (n : ℝ) ^ k * a.re := by
            rw [hj, add_re, show ((n : ℂ) ^ k * a).re = (n : ℝ) ^ k * a.re by rw [← ofReal_natCast, ← ofReal_pow, re_ofReal_mul]]; simp
          rw [mem_RH] at hb; linarith
        · rw [mem_closedBall_zero_iff, norm_exp, Real.exp_le_exp]
          by_contra hcon
          rw [not_le] at hcon
          have h6 := X.lower (z := a) (lt_of_le_of_lt (le_max_left _ _) hcon)
          have h7 : Real.log (‖z‖ + 1) < a.re - 1 := by linarith [(le_max_right R (Real.log (‖z‖ + 1) + 1)).trans_lt hcon]
          have h8 := (Real.log_lt_iff_lt_exp (by positivity)).1 h7
          rw [mem_ball_zero_iff] at hu; linarith
        · have h9 : log (exp a) ∈ RH 0 := by
            rw [mem_RH, log_re, norm_exp, Real.log_exp]; exact ha
          change ((g (log (exp a)) : ℂ) : Sph) = _
          rw [X.eq_of_exp h9 (exp_log (exp_ne_zero a))]
      have h10 : (z : Sph) ∈ closure (V ∩ insert ∞ I₀) := by
        rw [mem_closure_iff_nhds]
        intro W hW
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx1 _ (inter_mem hW (hVo.mem_nhds hzV))
        exact ⟨y, hy1.1, hy1.2, hy2⟩
      obtain ⟨w, hw, h11⟩ := closure_minimal hsub hcl h10
      refine mem_insert_of_mem _ ⟨log w, ?_, h11⟩
      rw [mem_RH, log_re]; exact Real.log_pos (hAlog w hw)
  rintro x ⟨hx1, hx2⟩
  have h1 : immBasin (ratMap P Q) ⊆ insert ∞ I₀ := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen ⟨∞, mem_connectedComponentIn infty_mem_ratBasin, mem_insert _ _⟩ ?_
    exact fun y hy => hclosed ⟨hy.1, connectedComponentIn_subset _ _ hy.2⟩
  exact (h1 hx1).resolve_left hx2

end Extn

/-- **Böttcher's theorem with its global form.** -/
theorem boettcher : Boettcher := by
  intro P Q n hn hP hQ hco hdeg
  have D : RatData P Q n := ⟨hn, hP, hQ, hco, hdeg⟩
  by_cases hcrit : ∀ c : ℂ, (c : Sph) ∈ immBasin (ratMap P Q) → (wron P Q).eval c = 0 → ∃ k, (ratMap P Q)^[k] (c : Sph) = ∞
  swap
  · right; push Not at hcrit; exact hcrit
  left
  obtain ⟨R, E, g₀, g, X⟩ := exists_full D hcrit
  have hmem : ∀ {w : ℂ}, 1 < ‖w‖ → log w ∈ RH 0 := by intro w hw; rw [mem_RH, log_re]; exact Real.log_pos hw
  have hne : ∀ {w : ℂ}, 1 < ‖w‖ → w ≠ 0 := fun hw => norm_pos_iff.1 (by linarith)
  refine ⟨fun w => g (log w), fun w hw => (X.differentiableAt_log hw).differentiableWithinAt, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb h
    obtain ⟨k, hk⟩ := X.inj hcrit (hmem ha) (hmem hb) h
    rw [← exp_log (hne ha), hk, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log (hne hb)]
  · rw [← X.image_eq hcrit]
    apply subset_antisymm
    · rintro _ ⟨w, hw, rfl⟩; exact ⟨log w, hmem hw, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      have h1 : 1 < ‖exp a‖ := by rw [norm_exp]; exact Real.one_lt_exp_iff.2 ha
      exact ⟨exp a, h1, congrArg _ (X.eq_of_exp (hmem h1) (exp_log (exp_ne_zero a)))⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T, hT1, hT2⟩ := X.near.small (min 1 (ε / 3)) (lt_min one_pos (by linarith))
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop (Real.exp T)] with w hw
    have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos T).trans hw)
    have h1 : log w ∈ RH T := by rw [mem_RH, log_re]; exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hw0)).2 hw
    have h2 := hT2 _ h1
    have h3 : g (log w) / w = exp (E (log w)) := by
      rw [X.ext (RH_subset hT1 h1), X.near.def_, exp_add, exp_log hw0, mul_div_cancel_left₀ _ hw0]
    rw [h3, dist_eq]
    have h4 := norm_exp_sub_one_le (h2.trans (min_le_left _ _))
    have h5 := h2.trans (min_le_right _ _)
    linarith
  · intro w hw
    have hw' : 1 < ‖w ^ n‖ := by rw [norm_pow]; exact one_lt_pow₀ hw (by omega)
    change ratMap P Q (g (log w) : Sph) = _
    rw [X.map (hmem hw)]
    refine congrArg _ (X.eq_of_exp (X.mul_mem (hmem hw)) ?_)
    rw [exp_nat_mul, exp_log (hne hw), exp_log (hne hw')]

end Gasket
