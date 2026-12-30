import Gasket.RatMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Analytic continuation of solutions of `P(g) = h Q(g)` in half-planes

The common tool for Böttcher's theorem and for the inverse branches of the iterates of a rational map. `RH r` is the half-plane
`{Re z > r}`; it is used in the coordinate `ζ = log w`. A `2πi`-periodic solution `g` in `RH r` can be continued as long as it does
not meet a critical point of `P/Q`.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric

/-- the half-plane `{Re z > r}` -/
def RH (r : ℝ) : Set ℂ := {z | r < z.re}

theorem mem_RH {r : ℝ} {z : ℂ} : z ∈ RH r ↔ r < z.re := Iff.rfl

theorem isOpen_RH (r : ℝ) : IsOpen (RH r) := isOpen_lt continuous_const continuous_re

theorem convex_RH (r : ℝ) : Convex ℝ (RH r) := convex_halfSpace_gt (.mk add_re smul_re) _

theorem RH_subset {r s : ℝ} (h : r ≤ s) : RH s ⊆ RH r := fun _ hz => lt_of_le_of_lt h hz

/-- identity theorem in an open preconnected set -/
theorem ident {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    {z : ℂ} (hz : z ∈ U) (h : f =ᶠ[𝓝 z] g) : EqOn f g U :=
  (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hc hz h

theorem ident_RH {r s : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (RH r)) (hg : DifferentiableOn ℂ g (RH r)) (h : EqOn f g (RH s)) :
    EqOn f g (RH r) := by
  have h1 : ((max r s + 1 : ℝ) : ℂ) ∈ RH s := by rw [mem_RH, ofReal_re]; linarith [le_max_right r s]
  have h2 : ((max r s + 1 : ℝ) : ℂ) ∈ RH r := by rw [mem_RH, ofReal_re]; linarith [le_max_left r s]
  exact ident (isOpen_RH r) (convex_RH r).isPreconnected hf hg h2 (h.eventuallyEq_of_mem ((isOpen_RH s).mem_nhds h1))

/-- a point `r + iy` of the boundary line -/
def bpt (r y : ℝ) : ℂ := ⟨r, y⟩

/-- **Gluing**: a periodic holomorphic function in `{Re z > r}` which extends to a neighbourhood of every point of the line `Re z = r` extends to
a larger half-plane. -/
theorem glue {r : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (RH r)) (hper : ∀ z ∈ RH r, g (z + 2 * Real.pi * I) = g z)
    (hloc : ∀ z₀ : ℂ, z₀.re = r → ∃ ε > 0, ∃ G, DifferentiableOn ℂ G (ball z₀ ε) ∧ EqOn G g (ball z₀ ε ∩ RH r)) :
    ∃ r' < r, ∃ G, DifferentiableOn ℂ G (RH r') ∧ EqOn G g (RH r) := by
  have hpi := Real.pi_pos
  -- periodicity for all integers
  have hperN : ∀ k : ℕ, ∀ z ∈ RH r, g (z + k * (2 * Real.pi * I)) = g z := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have h1 : z + k * (2 * Real.pi * I) ∈ RH r := by rw [mem_RH] at hz ⊢; simpa using hz
      have := hper _ h1
      rw [ih z hz] at this
      rw [← this]; congr 1; push_cast; ring
  have hperZ : ∀ k : ℤ, ∀ z ∈ RH r, g (z + k * (2 * Real.pi * I)) = g z := by
    intro k z hz
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact_mod_cast hperN m z hz
    · have h1 : z + ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) ∈ RH r := by rw [mem_RH] at hz ⊢; simpa using hz
      have := hperN m _ h1
      rw [← this]; congr 1; push_cast; ring
  -- a uniform radius
  have hbc : Continuous (bpt r) := by
    have : bpt r = fun y : ℝ => (r : ℂ) + y * I := by funext y; apply Complex.ext <;> simp [bpt]
    rw [this]; fun_prop
  obtain ⟨δ, hδ, hunif⟩ : ∃ δ > 0, ∀ y : ℝ, ∃ G, DifferentiableOn ℂ G (ball (bpt r y) δ) ∧ EqOn G g (ball (bpt r y) δ ∩ RH r) := by
    choose! ε hε G hG1 hG2 using hloc
    obtain ⟨δ, hδ, hs⟩ := lebesgue_number_lemma_of_metric (s := bpt r '' Icc 0 (2 * Real.pi))
      (c := fun y : ℝ => ball (bpt r y) (ε (bpt r y))) (isCompact_Icc.image hbc) (fun _ => isOpen_ball) (by
        rintro _ ⟨y, _, rfl⟩; exact mem_iUnion.2 ⟨y, mem_ball_self (hε _ rfl)⟩)
    refine ⟨δ, hδ, fun y => ?_⟩
    set k : ℤ := ⌊y / (2 * Real.pi)⌋ with hk
    set y₀ : ℝ := y - k * (2 * Real.pi) with hy₀
    have h1 : y₀ ∈ Icc 0 (2 * Real.pi) := by
      have a1 := Int.floor_le (y / (2 * Real.pi))
      have a2 := (Int.lt_floor_add_one (y / (2 * Real.pi))).le
      rw [← hk, le_div_iff₀ (by positivity)] at a1
      rw [← hk, div_le_iff₀ (by positivity)] at a2
      constructor <;> rw [hy₀] <;> linarith
    obtain ⟨y₁, hy₁⟩ := hs _ ⟨y₀, h1, rfl⟩
    have hsh : ∀ z, z ∈ ball (bpt r y) δ → z - k * (2 * Real.pi * I) ∈ ball (bpt r y₀) δ := by
      intro z hz
      rw [mem_ball, dist_eq] at hz ⊢
      have : z - k * (2 * Real.pi * I) - bpt r y₀ = z - bpt r y := by
        apply Complex.ext <;> simp [bpt, hy₀]
      rwa [this]
    refine ⟨fun z => G (bpt r y₁) (z - k * (2 * Real.pi * I)), ?_, ?_⟩
    · exact (hG1 _ rfl).comp (by fun_prop) fun z hz => hy₁ (hsh z hz)
    · rintro z ⟨hz1, hz2⟩
      have h3 : z - k * (2 * Real.pi * I) ∈ RH r := by rw [mem_RH] at hz2 ⊢; simpa using hz2
      change G (bpt r y₁) _ = _
      rw [hG2 _ rfl ⟨hy₁ (hsh z hz1), h3⟩, ← hperZ k _ h3, sub_add_cancel]
  choose Gf hd he using hunif
  classical
  refine ⟨r - δ, by linarith, fun z => if r < z.re then g z else Gf z.im z, ?_, fun z hz => if_pos hz⟩
  -- the pieces agree
  have hag : ∀ y, ∀ z ∈ ball (bpt r y) δ, ¬ r < z.re → Gf z.im z = Gf y z := by
    intro y z hz hr
    have hz' := hz
    rw [mem_ball, dist_eq] at hz'
    have a1 : |z.re - r| < δ := lt_of_le_of_lt (by simpa [bpt] using abs_re_le_norm (z - bpt r y)) hz'
    have a2 : |z.im - y| < δ := lt_of_le_of_lt (by simpa [bpt] using abs_im_le_norm (z - bpt r y)) hz'
    have hW : IsOpen (ball (bpt r z.im) δ ∩ ball (bpt r y) δ) := isOpen_ball.inter isOpen_ball
    have hq : bpt r z.im ∈ ball (bpt r z.im) δ ∩ ball (bpt r y) δ := by
      refine ⟨mem_ball_self hδ, ?_⟩
      rw [mem_ball, dist_eq]
      have : bpt r z.im - bpt r y = ((z.im - y : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [bpt]
      rw [this, norm_mul, norm_I, mul_one, norm_real]; exact a2
    obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hW _ hq
    have hp : bpt r z.im + ((t / 2 : ℝ) : ℂ) ∈ ball (bpt r z.im) δ ∩ ball (bpt r y) δ := by
      apply hsub
      rw [mem_ball, dist_eq, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hpR : bpt r z.im + ((t / 2 : ℝ) : ℂ) ∈ RH r := by rw [mem_RH, add_re, ofReal_re]; simp only [bpt]; linarith
    have hzW : z ∈ ball (bpt r z.im) δ ∩ ball (bpt r y) δ := by
      refine ⟨?_, hz⟩
      rw [mem_ball, dist_eq]
      have : z - bpt r z.im = ((z.re - r : ℝ) : ℂ) := by apply Complex.ext <;> simp [bpt]
      rw [this, norm_real]; exact a1
    refine ident hW ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ((hd z.im).mono inter_subset_left) ((hd y).mono inter_subset_right) hp ?_ hzW
    filter_upwards [hW.mem_nhds hp, (isOpen_RH r).mem_nhds hpR] with w hw1 hw2
    rw [he _ ⟨hw1.1, hw2⟩, he _ ⟨hw1.2, hw2⟩]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases hr : r < z.re
  · refine ((hg z hr).differentiableAt ((isOpen_RH r).mem_nhds hr)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_RH r).mem_nhds hr] with w hw using if_pos hw
  · have hzb : z ∈ ball (bpt r z.im) δ := by
      rw [mem_ball, dist_eq]
      have : z - bpt r z.im = ((z.re - r : ℝ) : ℂ) := by apply Complex.ext <;> simp [bpt]
      rw [this, norm_real, Real.norm_eq_abs, abs_lt]; rw [mem_RH] at hz; constructor <;> linarith
    refine ((hd z.im z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
    by_cases hw2 : r < w.re
    · rw [if_pos hw2, he _ ⟨hw, hw2⟩]
    · rw [if_neg hw2, hag _ _ hw hw2]

/-- **Continuation to the whole half-plane** `{Re z > a}`, if every extension to `{Re z > r}`, `r > a`, can be extended a little further. -/
theorem extend {a R₀ : ℝ} (h0 : a < R₀) {g₀ : ℂ → ℂ} (hg₀ : DifferentiableOn ℂ g₀ (RH R₀))
    (step : ∀ r, a < r → r ≤ R₀ → ∀ g, DifferentiableOn ℂ g (RH r) → EqOn g g₀ (RH R₀) →
      ∃ r' < r, ∃ G, DifferentiableOn ℂ G (RH r') ∧ EqOn G g (RH r)) :
    ∃ g, DifferentiableOn ℂ g (RH a) ∧ EqOn g g₀ (RH R₀) := by
  classical
  set S : Set ℝ := {r | a ≤ r ∧ r ≤ R₀ ∧ ∃ g, DifferentiableOn ℂ g (RH r) ∧ EqOn g g₀ (RH R₀)} with hS
  have hne : S.Nonempty := ⟨R₀, h0.le, le_rfl, g₀, hg₀, fun _ _ => rfl⟩
  have hbd : BddBelow S := ⟨a, fun r hr => hr.1⟩
  have hsa : a ≤ sInf S := le_csInf hne fun r hr => hr.1
  have hsR : sInf S ≤ R₀ := csInf_le hbd ⟨h0.le, le_rfl, g₀, hg₀, fun _ _ => rfl⟩
  have hex : ∀ r : S, ∃ g, DifferentiableOn ℂ g (RH r) ∧ EqOn g g₀ (RH R₀) := fun r => r.2.2.2
  choose gS hd he using hex
  have hag : ∀ r₁ r₂ : S, ∀ z, z ∈ RH r₁ → z ∈ RH r₂ → gS r₁ z = gS r₂ z := by
    intro r₁ r₂ z h1 h2
    refine ident_RH (r := max (r₁ : ℝ) r₂) (s := R₀) ((hd r₁).mono (RH_subset (le_max_left _ _))) ((hd r₂).mono (RH_subset (le_max_right _ _)))
      (fun w hw => (he r₁ hw).trans (he r₂ hw).symm) ?_
    exact mem_RH.2 (max_lt (mem_RH.1 h1) (mem_RH.1 h2))
  have hpick : ∀ z ∈ RH (sInf S), ∃ r : S, z ∈ RH r := by
    intro z hz
    obtain ⟨r, hr, h⟩ := exists_lt_of_csInf_lt hne hz
    exact ⟨⟨r, hr⟩, h⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ r : S, EqOn g (gS r) (RH r) := by
    refine ⟨fun z => if h : ∃ r : S, z ∈ RH r then gS h.choose z else 0, fun r z hz => ?_⟩
    have h : ∃ r : S, z ∈ RH r := ⟨r, hz⟩
    change dite _ _ _ = _
    rw [dif_pos h]; exact hag _ _ z h.choose_spec hz
  have hgd : DifferentiableOn ℂ g (RH (sInf S)) := by
    intro z hz
    obtain ⟨r, hr⟩ := hpick z hz
    refine (((hd r z hr).differentiableAt ((isOpen_RH _).mem_nhds hr)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact (hg r).eventuallyEq_of_mem ((isOpen_RH _).mem_nhds hr)
  have hge : EqOn g g₀ (RH R₀) := by
    intro z hz
    let r₀ : S := ⟨R₀, h0.le, le_rfl, g₀, hg₀, fun _ _ => rfl⟩
    rw [hg r₀ hz, he r₀ hz]
  rcases hsa.eq_or_lt with h | h
  · rw [h]; exact ⟨g, hgd, hge⟩
  · exfalso
    obtain ⟨r', hr', G, hG1, hG2⟩ := step _ h hsR g hgd hge
    have h1 : max a r' ∈ S := ⟨le_max_left _ _, (max_lt h hr').le.trans hsR, G, hG1.mono (RH_subset (le_max_right _ _)),
      fun z hz => (hG2 (RH_subset hsR hz)).trans (hge hz)⟩
    exact absurd (csInf_le hbd h1) (not_le.2 (max_lt h hr'))

/-- a periodic function in a half-plane is a function of `exp` -/
theorem per_exp {r : ℝ} {f : ℂ → ℂ} (h : ∀ z ∈ RH r, f (z + 2 * Real.pi * I) = f z) {a b : ℂ} (ha : a ∈ RH r) (hab : exp a = exp b) : f a = f b := by
  have hs : ∀ (j : ℤ), MapsTo (fun z : ℂ => z + j * (2 * Real.pi * I)) (RH r) (RH r) := by intro j w hw; rw [mem_RH] at hw ⊢; simpa using hw
  have hZ : ∀ k : ℤ, ∀ z ∈ RH r, f (z + k * (2 * Real.pi * I)) = f z := by
    intro k z hz
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => exact Eq.trans (congrArg f (by push_cast; ring)) ((h _ (hs i hz)).trans ih)
    | pred i ih => exact ((h _ (hs (-(i : ℤ) - 1) hz)).symm.trans (congrArg f (by push_cast; ring))).trans ih
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 hab
  have hb : b ∈ RH r := by rw [hk, mem_RH] at ha; rw [mem_RH]; simpa using ha
  rw [hk, hZ k b hb]

/-- `f ∘ log` is holomorphic for periodic `f`, although `log` has a cut -/
theorem differentiableAt_comp_log {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (RH 0)) (hp : ∀ z ∈ RH 0, f (z + 2 * Real.pi * I) = f z)
    {w : ℂ} (hw : 1 < ‖w‖) : DifferentiableAt ℂ (fun w => f (log w)) w := by
  have hmem : ∀ {w : ℂ}, 1 < ‖w‖ → log w ∈ RH 0 := by intro w hw; rw [mem_RH, log_re]; exact Real.log_pos hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hgd : ∀ {a : ℂ}, a ∈ RH 0 → DifferentiableAt ℂ f a := fun ha => (hf _ ha).differentiableAt ((isOpen_RH 0).mem_nhds ha)
  by_cases hs : w ∈ slitPlane
  · exact (hgd (hmem hw)).comp w (differentiableAt_id.clog hs)
  · have hs' : -w ∈ slitPlane := by
      rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      rw [mem_slitPlane_iff]; left
      rw [neg_re, neg_pos]
      exact lt_of_le_of_ne hs.1 fun h => hw0 (Complex.ext h hs.2)
    have hre : ∀ {v : ℂ}, 1 < ‖v‖ → log (-v) + Real.pi * I ∈ RH 0 := by
      intro v hv; rw [mem_RH, add_re, log_re, norm_neg]; simpa using Real.log_pos hv
    have h1 : DifferentiableAt ℂ (fun v => f (log (-v) + Real.pi * I)) w :=
      (hgd (hre hw)).comp w ((differentiableAt_id.neg.clog hs').add_const _)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with v hv
    have hv0 : v ≠ 0 := norm_pos_iff.1 (lt_trans one_pos hv)
    refine per_exp hp (hmem hv) ?_
    rw [exp_log hv0, exp_add, exp_log (neg_ne_zero.2 hv0), exp_pi_mul_I]; ring

/-! ### Solutions of `P(g) = h Q(g)` -/

/-- the numerator of the derivative of `P/Q` -/
noncomputable def wron (P Q : ℂ[X]) : ℂ[X] := derivative P * Q - P * derivative Q

variable {P Q : ℂ[X]}

theorem hasStrictDerivAt_quot {L : ℂ} (hQ : Q.eval L ≠ 0) :
    HasStrictDerivAt (fun z => P.eval z / Q.eval z) ((wron P Q).eval L / Q.eval L ^ 2) L := by
  have := (P.hasStrictDerivAt L).div (Q.hasStrictDerivAt L) hQ
  exact this.congr_deriv (by simp [wron])

/-- near a point which is not critical, a solution `a` of `P(a) = t Q(a)` is unique, and it depends holomorphically on `t` -/
theorem local_inverse {L : ℂ} (hQ : Q.eval L ≠ 0) (hW : (wron P Q).eval L ≠ 0) :
    ∃ O : Set ℂ, IsOpen O ∧ L ∈ O ∧ (∀ a ∈ O, Q.eval a ≠ 0) ∧ InjOn (fun z => P.eval z / Q.eval z) O ∧
      ∃ N : Set ℂ, IsOpen N ∧ P.eval L / Q.eval L ∈ N ∧ ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ N ∧ MapsTo φ N O ∧
        (∀ t ∈ N, P.eval (φ t) / Q.eval (φ t) = t) := by
  have hd := hasStrictDerivAt_quot (P := P) hQ
  have hne : (wron P Q).eval L / Q.eval L ^ 2 ≠ 0 := div_ne_zero hW (pow_ne_zero _ hQ)
  set e := HasStrictFDerivAt.toOpenPartialHomeomorph _ (hd.hasStrictFDerivAt_equiv hne) with he
  have hcoe : (e : ℂ → ℂ) = fun z => P.eval z / Q.eval z := HasStrictFDerivAt.toOpenPartialHomeomorph_coe (hd.hasStrictFDerivAt_equiv hne)
  have hLs : L ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source (hd.hasStrictFDerivAt_equiv hne)
  set O : Set ℂ := e.source ∩ ({a | Q.eval a ≠ 0} ∩ {a | (wron P Q).eval a ≠ 0}) with hO
  have hOo : IsOpen O := e.open_source.inter ((isOpen_ne_fun Q.continuous continuous_const).inter (isOpen_ne_fun (wron P Q).continuous continuous_const))
  have hLO : L ∈ O := ⟨hLs, hQ, hW⟩
  refine ⟨O, hOo, hLO, fun a ha => ha.2.1, ?_, e.target ∩ e.symm ⁻¹' O, e.symm.isOpen_inter_preimage hOo, ?_, e.symm, ?_, fun t ht => ht.2, ?_⟩
  · have := e.injOn; rw [hcoe] at this; exact this.mono inter_subset_left
  · have h1 : e L = P.eval L / Q.eval L := by rw [hcoe]
    rw [← h1]
    exact ⟨e.map_source hLs, by rw [mem_preimage, e.left_inv hLs]; exact hLO⟩
  · intro t ht
    have h1 : HasDerivAt e ((wron P Q).eval (e.symm t) / Q.eval (e.symm t) ^ 2) (e.symm t) := by
      rw [hcoe]; exact (hasStrictDerivAt_quot ht.2.2.1).hasDerivAt
    exact (e.hasDerivAt_symm ht.1 (div_ne_zero ht.2.2.2 (pow_ne_zero _ ht.2.2.1)) h1).differentiableAt.differentiableWithinAt
  · intro t ht
    have := e.right_inv ht.1
    rwa [hcoe] at this

variable {n : ℕ}

/-- two solutions which agree in one point, which is not critical, agree everywhere -/
theorem solution_unique (D : RatData P Q n) {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {g₁ g₂ h : ℂ → ℂ} (h1 : DifferentiableOn ℂ g₁ U)
    (h2 : DifferentiableOn ℂ g₂ U) (e1 : ∀ z ∈ U, P.eval (g₁ z) = h z * Q.eval (g₁ z)) (e2 : ∀ z ∈ U, P.eval (g₂ z) = h z * Q.eval (g₂ z))
    {z₀ : ℂ} (hz : z₀ ∈ U) (heq : g₁ z₀ = g₂ z₀) (hW : (wron P Q).eval (g₁ z₀) ≠ 0) : EqOn g₁ g₂ U := by
  obtain ⟨O, hO, hL, hOQ, hinj, -⟩ := local_inverse (D.Q_ne_zero (e1 z₀ hz)) hW
  have c1 := (h1 z₀ hz).differentiableAt (hU.mem_nhds hz) |>.continuousAt
  have c2 := (h2 z₀ hz).differentiableAt (hU.mem_nhds hz) |>.continuousAt
  refine ident hU hc h1 h2 hz ?_
  filter_upwards [hU.mem_nhds hz, c1 (hO.mem_nhds hL), c2 (hO.mem_nhds (heq ▸ hL))] with z hz h3 h4
  refine hinj h3 h4 ?_
  change _ / _ = _ / _
  rw [(div_eq_iff (hOQ _ h3)).2 (e1 z hz), (div_eq_iff (hOQ _ h4)).2 (e2 z hz)]

/-- **Local continuation**: a solution `g` in a convex open set `A` extends to a neighbourhood of a boundary point `z₀`, if some limit point of `g` at
`z₀` is not critical. -/
theorem local_ext (D : RatData P Q n) {A : Set ℂ} (hA : IsOpen A) (hAc : Convex ℝ A) {z₀ : ℂ} {g h : ℂ → ℂ} {L : ℂ}
    (hg : DifferentiableOn ℂ g A) (hh : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ h z) (heq : ∀ z ∈ A, P.eval (g z) = h z * Q.eval (g z))
    (hL : MapClusterPt L (𝓝[A] z₀) g) (hW : (wron P Q).eval L ≠ 0) :
    ∃ ε > 0, ∃ G, DifferentiableOn ℂ G (ball z₀ ε) ∧ EqOn G g (ball z₀ ε ∩ A) := by
  obtain ⟨U, hU1, hU2⟩ := mapClusterPt_iff_ultrafilter.1 hL
  have hUz : (U : Filter ℂ) ≤ 𝓝 z₀ := hU1.trans nhdsWithin_le_nhds
  have hUA : ∀ᶠ z in (U : Filter ℂ), z ∈ A := hU1 self_mem_nhdsWithin
  have hhc : ContinuousAt h z₀ := hh.self_of_nhds.continuousAt
  have hPL : P.eval L = h z₀ * Q.eval L := by
    refine tendsto_nhds_unique ((P.continuous.tendsto L).comp hU2) (((hhc.tendsto.mono_left hUz).mul ((Q.continuous.tendsto L).comp hU2)).congr' ?_)
    filter_upwards [hUA] with z hz using (heq z hz).symm
  have hQL := D.Q_ne_zero hPL
  obtain ⟨O, hO, hLO, hOQ, hinj, N, hN, hLN, φ, hφd, hφO, hφ⟩ := local_inverse hQL hW
  rw [(div_eq_iff hQL).2 hPL] at hLN
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hh.and (hhc (hN.mem_nhds hLN)))
  have hGd : DifferentiableOn ℂ (φ ∘ h) (ball z₀ ε) := by
    intro z hz
    exact (((hφd _ (hb z hz).2).differentiableAt (hN.mem_nhds (hb z hz).2)).comp z (hb z hz).1).differentiableWithinAt
  have key : ∀ z ∈ ball z₀ ε, z ∈ A → g z ∈ O → φ (h z) = g z := by
    intro z hz hzA hgz
    refine hinj (hφO (hb z hz).2) hgz ?_
    change _ / _ = _ / _
    rw [hφ _ (hb z hz).2, (div_eq_iff (hOQ _ hgz)).2 (heq z hzA)]
  have hUO : ∀ᶠ z in (U : Filter ℂ), g z ∈ O := hU2 (hO.mem_nhds hLO)
  obtain ⟨z₁, h1, h2, h3⟩ := (hUO.and (hUA.and (hUz (ball_mem_nhds z₀ hε)))).exists
  refine ⟨ε, hε, φ ∘ h, hGd, ?_⟩
  refine ident (isOpen_ball.inter hA) ((convex_ball _ _).inter hAc).isPreconnected (hGd.mono inter_subset_left) (hg.mono inter_subset_right) ⟨h3, h2⟩ ?_
  have hgc := ((hg z₁ h2).differentiableAt (hA.mem_nhds h2)).continuousAt
  filter_upwards [isOpen_ball.mem_nhds h3, hA.mem_nhds h2, hgc (hO.mem_nhds h1)] with z a1 a2 a3 using key z a1 a2 a3

/-- a solution has limit points, if the right-hand side is bounded -/
theorem exists_cluster (D : RatData P Q n) {A : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ closure A) {g h : ℂ → ℂ} (hh : ContinuousAt h z₀)
    (heq : ∀ z ∈ A, P.eval (g z) = h z * Q.eval (g z)) : ∃ L, MapClusterPt L (𝓝[A] z₀) g := by
  obtain ⟨B, hB⟩ := D.root_bound (‖h z₀‖ + 1)
  have : (𝓝[A] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz₀
  have h1 : ∀ᶠ z in 𝓝[A] z₀, g z ∈ closedBall (0 : ℂ) B := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hh.norm.eventually_lt continuousAt_const (lt_add_one ‖h z₀‖))] with z hz hz2
    rw [mem_closedBall_zero_iff]; exact hB _ _ hz2.le (heq z hz)
  obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) B).exists_mapClusterPt_of_frequently h1.frequently
  exact ⟨L, hL⟩

theorem mem_closure_RH {r : ℝ} {z : ℂ} (h : z.re = r) : z ∈ closure (RH r) := by
  rw [RH, closure_setOfPred_lt_re]; exact h.ge

end Gasket
