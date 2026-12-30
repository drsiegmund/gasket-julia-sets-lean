import Gasket.Pcf
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The branches over a disc are powers followed by injective maps

A branch `G` of `f^{-k}(z + ε s^N)` has the form `G(s) = H(s^j)`, where `N = e j` and `H` is an injective branch of `f^{-k}(z + ε t^e)`.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

namespace Branch

variable {z : ℂ} {ε : ℝ} {N k : ℕ} {G : ℂ → ℂ}

/-- the derivative of a branch vanishes at `0` at most -/
theorem deriv_ne' (B : Branch P Q z ε N k G) (D : RatData P Q n) (hε : 0 < ε) (hN : 0 < N) {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) (hs0 : s ≠ 0) :
    deriv G s ≠ 0 ∧ deriv (fun w : ℂ => low ((ratMap P Q)^[k] (w : Sph))) (G s) ≠ 0 := by
  have h1 := (B.d.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  have h2 := (D.iter_analytic k (z := G s) (by rw [B.e s hs]; exact coe_ne_infty _)).differentiableAt.hasDerivAt
  have h3 := HasDerivAt.comp s h2 h1
  have h4 : HasDerivAt (fun s : ℂ => z + ε * s ^ N) (ε * (N * s ^ (N - 1))) s := ((hasDerivAt_pow N s).const_mul (ε : ℂ)).const_add z
  have h5 : (fun s : ℂ => z + ε * s ^ N) =ᶠ[𝓝 s] (fun w : ℂ => low ((ratMap P Q)^[k] (w : Sph))) ∘ G := by
    filter_upwards [isOpen_ball.mem_nhds hs] with t ht
    simp only [comp_apply]
    rw [B.e t ht, low_coe]
  have h6 := h4.unique (h3.congr_of_eventuallyEq h5)
  have h7 : (ε : ℂ) * (N * s ^ (N - 1)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hε.ne') (mul_ne_zero (by exact_mod_cast hN.ne') (pow_ne_zero _ hs0))
  rw [h6] at h7
  exact ⟨right_ne_zero_of_mul h7, left_ne_zero_of_mul h7⟩

/-- two branches which agree at a point other than `0` are equal -/
theorem unique (B : Branch P Q z ε N k G) (D : RatData P Q n) (hε : 0 < ε) (hN : 0 < N) {G' : ℂ → ℂ} (B' : Branch P Q z ε N k G') {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) (hs0 : s ≠ 0) (h : G' s = G s) : EqOn G' G (ball 0 1) := by
  refine ident isOpen_ball (convex_ball _ _).isPreconnected B'.d B.d hs ?_
  have h1 := D.iter_analytic k (z := G s) (by rw [B.e s hs]; exact coe_ne_infty _)
  obtain ⟨φ, -, -, -, -⟩ := exists_inverse h1 (B.deriv_ne' D hε hN hs hs0).2
  have h2 : ∃ U ∈ 𝓝 (G s), InjOn (fun w : ℂ => low ((ratMap P Q)^[k] (w : Sph))) U := by
    have h3 := h1.hasStrictDerivAt.hasStrictFDerivAt_equiv (B.deriv_ne' D hε hN hs hs0).2
    have h4 := (HasStrictFDerivAt.toOpenPartialHomeomorph _ h3).injOn
    rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe h3] at h4
    exact ⟨_, (HasStrictFDerivAt.toOpenPartialHomeomorph _ h3).open_source.mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source h3), h4⟩
  obtain ⟨U, hU, hi⟩ := h2
  have c1 := (B.d.differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt.eventually_mem hU
  have c2 := (B'.d.differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt.eventually_mem (h ▸ hU)
  filter_upwards [isOpen_ball.mem_nhds hs, c1, c2] with t ht h3 h4
  refine hi h4 h3 ?_
  change low _ = low _
  rw [B.e t ht, B'.e t ht]

/-- a rotated branch -/
theorem rot (B : Branch P Q z ε N k G) {ω : ℂ} (hω : ω ^ N = 1) (hω1 : ‖ω‖ = 1) : Branch P Q z ε N k fun s => G (ω * s) := by
  have hm : MapsTo (fun s => ω * s) (ball (0 : ℂ) 1) (ball 0 1) := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢; rwa [norm_mul, hω1, one_mul]
  refine ⟨B.d.comp (by fun_prop) hm, fun s hs => ?_⟩
  change (ratMap P Q)^[k] (G (ω * s) : Sph) = _
  rw [B.e _ (hm hs), mul_pow, hω, one_mul]

/-- **a branch is a power followed by an injective branch** -/
theorem univalent (B : Branch P Q z ε N k G) (D : RatData P Q n) (hε : 0 < ε) (hN : 0 < N) :
    ∃ (e j : ℕ) (H : ℂ → ℂ), 0 < e ∧ 0 < j ∧ e * j = N ∧ Branch P Q z ε e k H ∧ InjOn H (ball 0 1) ∧ (∀ s ∈ ball (0 : ℂ) 1, G s = H (s ^ j)) := by
  have hNz : NeZero N := ⟨hN.ne'⟩
  -- the rotations which leave `G` invariant
  let Γ : Subgroup ℂˣ :=
    { carrier := {ω | (ω : ℂ) ^ N = 1 ∧ ∀ s ∈ ball (0 : ℂ) 1, G (ω * s) = G s}
      one_mem' := ⟨by simp, fun s _ => by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨by push_cast; rw [mul_pow, ha, hb, one_mul], fun s hs => ?_⟩
        have hbs : (b : ℂ) * s ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff] at hs ⊢; rwa [norm_mul, norm_eq_one_of_pow_eq_one hb hN.ne', one_mul]
        push_cast; rw [mul_assoc, ha' _ hbs, hb' s hs]
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨by push_cast; rw [inv_pow, ha, inv_one], fun s hs => ?_⟩
        have hbs : (a : ℂ)⁻¹ * s ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff] at hs ⊢; rwa [norm_mul, norm_inv, norm_eq_one_of_pow_eq_one ha hN.ne', inv_one, one_mul]
        push_cast; rw [← ha' _ hbs, mul_inv_cancel_left₀ a.ne_zero] }
  have hcard : ∀ M : ℕ, M ≠ 0 → Nat.card (rootsOfUnity M ℂ) = M := fun M hM => by
    have : NeZero M := ⟨hM⟩
    exact Complex.card_rootsOfUnity M
  have hle : Γ ≤ rootsOfUnity N ℂ := fun ω hω => by
    rw [mem_rootsOfUnity']; exact hω.1
  have hfin : Finite Γ := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  set j := Nat.card Γ with hj
  have hj0 : 0 < j := Nat.card_pos
  have hjz : NeZero j := ⟨hj0.ne'⟩
  have hdvd : j ∣ N := by
    have h1 := Subgroup.card_dvd_of_le hle
    rwa [hcard N hN.ne'] at h1
  obtain ⟨e, he⟩ := hdvd
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at he; omega
  -- they are all roots of unity of order `j`
  have hΓ : Γ = rootsOfUnity j ℂ := by
    refine Subgroup.eq_of_le_of_card_ge (fun ω hω => ?_) ?_
    · rw [_root_.mem_rootsOfUnity]
      have h1 := pow_card_eq_one' (x := (⟨ω, hω⟩ : Γ))
      exact congrArg Subtype.val h1
    · rw [hcard j hj0.ne']
  have hmemΓ : ∀ ω : ℂ, ω ^ j = 1 → ∀ s ∈ ball (0 : ℂ) 1, G (ω * s) = G s := by
    intro ω hω s hs
    have hω0 : ω ≠ 0 := fun h => by rw [h, zero_pow hj0.ne'] at hω; exact zero_ne_one hω
    have h1 : Units.mk0 ω hω0 ∈ Γ := by
      rw [hΓ, mem_rootsOfUnity']; exact hω
    exact h1.2 s hs
  have hof : ∀ s ∈ ball (0 : ℂ) 1, ∀ s' ∈ ball (0 : ℂ) 1, G s = G s' → s ^ j = s' ^ j := by
    intro s hs s' hs' h
    have h1 := B.e s hs
    rw [h, B.e s' hs', coe_eq] at h1
    have h2 : s' ^ N = s ^ N := mul_left_cancel₀ (by exact_mod_cast hε.ne' : (ε : ℂ) ≠ 0) (add_left_cancel h1)
    by_cases h0 : s' = 0
    · rw [h0, zero_pow hN.ne'] at h2
      rw [h0, eq_zero_of_pow_eq_zero h2.symm]
    have hs0 : s ≠ 0 := fun h3 => h0 (eq_zero_of_pow_eq_zero (h2.trans (by rw [h3, zero_pow hN.ne'])))
    have hωN : (s / s') ^ N = 1 := by rw [div_pow, h2, div_self (pow_ne_zero _ hs0)]
    have hω : Units.mk0 (s / s') (div_ne_zero hs0 h0) ∈ Γ := by
      refine ⟨hωN, fun t ht => ?_⟩
      exact B.unique D hε hN (B.rot hωN (norm_eq_one_of_pow_eq_one hωN hN.ne')) hs' h0 (by beta_reduce; rw [div_mul_cancel₀ _ h0]; exact h) ht
    rw [hΓ, mem_rootsOfUnity'] at hω
    have h4 : (s / s') ^ j = 1 := hω
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h0)] at h4
  -- the map `H`
  set r : ℂ → ℂ := fun t => t ^ ((j : ℂ)⁻¹) with hr
  have hrj : ∀ t, r t ^ j = t := fun t => cpow_nat_inv_pow t hj0.ne'
  have hrb : ∀ t ∈ ball (0 : ℂ) 1, r t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [← hrj t, norm_pow] at ht
    by_contra hcon
    exact absurd ht (not_lt.2 (one_le_pow₀ (not_lt.1 hcon)))
  have hGr : ∀ s ∈ ball (0 : ℂ) 1, G s = G (r (s ^ j)) := by
    intro s hs
    by_cases h0 : s = 0
    · have : r (s ^ j) = 0 := eq_zero_of_pow_eq_zero ((hrj _).trans (by rw [h0, zero_pow hj0.ne']))
      rw [this, h0]
    · have h1 : r (s ^ j) = r (s ^ j) / s * s := by rw [div_mul_cancel₀ _ h0]
      rw [h1, hmemΓ _ (by rw [div_pow, hrj, div_self (pow_ne_zero _ h0)]) s hs]
  set H : ℂ → ℂ := fun t => G (r t) with hH
  have hHe : ∀ t ∈ ball (0 : ℂ) 1, (ratMap P Q)^[k] (H t : Sph) = ((z + ε * t ^ e : ℂ) : Sph) := by
    intro t ht
    change (ratMap P Q)^[k] (G (r t) : Sph) = _
    rw [B.e _ (hrb t ht), he, pow_mul, hrj]
  have hHi : InjOn H (ball 0 1) := by
    intro t ht t' ht' h
    have h1 := hof _ (hrb t ht) _ (hrb t' ht') h
    rwa [hrj, hrj] at h1
  have hHd : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → DifferentiableAt ℂ H t := by
    intro t₀ ht₀ h0
    have hr0 : r t₀ ≠ 0 := fun h => h0 (by rw [← hrj t₀, h, zero_pow hj0.ne'])
    set ψ : ℂ → ℂ := fun t => r t₀ * exp (log (t / t₀) / j) with hψ
    have h1 : t₀ / t₀ ∈ slitPlane := by rw [div_self h0]; exact one_mem_slitPlane
    have hψd : DifferentiableAt ℂ ψ t₀ := by
      have h2 : DifferentiableAt ℂ (fun t : ℂ => t / t₀) t₀ := differentiableAt_id.div_const _
      exact (((DifferentiableAt.clog h2 h1).div_const _).cexp).const_mul _
    have hψ0 : ψ t₀ = r t₀ := by rw [hψ]; simp [div_self h0]
    have hGd : DifferentiableAt ℂ G (ψ t₀) := by rw [hψ0]; exact B.d.differentiableAt (isOpen_ball.mem_nhds (hrb _ ht₀))
    refine (hGd.comp t₀ hψd).congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ t in 𝓝 t₀, ψ t ∈ ball (0 : ℂ) 1 := hψd.continuousAt.eventually_mem (by rw [hψ0]; exact isOpen_ball.mem_nhds (hrb _ ht₀))
    filter_upwards [h3, isOpen_ne.mem_nhds h0] with t ht ht0
    have h4 : ψ t ^ j = t := by
      rw [hψ]; simp only
      rw [mul_pow, hrj, ← exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hj0.ne' : (j : ℂ) ≠ 0), exp_log (div_ne_zero ht0 h0), mul_div_cancel₀ _ h0]
    change G (r t) = G (ψ t)
    rw [hGr _ ht, h4]
  have hHc : ContinuousAt H 0 := by
    have hr0 : r 0 = 0 := eq_zero_of_pow_eq_zero (hrj 0)
    have hrc : ContinuousAt r 0 := by
      rw [Metric.continuousAt_iff]
      intro δ hδ
      refine ⟨δ ^ j, by positivity, fun {t} ht => ?_⟩
      rw [dist_zero_right] at ht
      rw [hr0, dist_zero_right]
      rw [← hrj t, norm_pow] at ht
      exact lt_of_pow_lt_pow_left₀ j hδ.le ht
    have hGc : ContinuousAt G (r 0) := by rw [hr0]; exact (B.d.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
    exact ContinuousAt.comp (g := G) hGc hrc
  have hHD : DifferentiableOn ℂ H (ball 0 1) :=
    (differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds (0 : ℂ) one_pos)).1
      ⟨fun t ht => (hHd t ht.1 ht.2).differentiableWithinAt, hHc⟩
  exact ⟨e, j, H, he0, hj0, by rw [mul_comm]; exact he.symm, ⟨hHD, hHe⟩, hHi, hGr⟩

/-- an injective branch has no critical point -/
theorem deriv_ne_of_inj (B : Branch P Q z ε N k G) (D : RatData P Q n) (hε : 0 < ε) (hN : 0 < N) (hi : InjOn G (ball 0 1)) :
    ∀ s ∈ ball (0 : ℂ) 1, deriv G s ≠ 0 := by
  intro s hs
  by_cases hs0 : s = 0
  swap
  · exact (B.deriv_ne' D hε hN hs hs0).1
  subst hs0
  have hc := inv_contOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected B.d hi
  set h := invFunOn G (ball (0 : ℂ) 1) with hh
  have hinv : ∀ z ∈ ball (0 : ℂ) 1, h (G z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hO : IsOpen (G '' ball 0 1) := B.isOpen_image hε hN isOpen_ball subset_rfl
  have hG0 : G 0 ∈ G '' ball 0 1 := ⟨0, hs, rfl⟩
  have hhd : DifferentiableOn ℂ h (G '' ball 0 1) := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff (hO.mem_nhds hG0)).1 ⟨?_, hc.continuousAt (hO.mem_nhds hG0)⟩
    rintro _ ⟨⟨t, ht, rfl⟩, ht0⟩
    have ht0 : t ≠ 0 := fun h => ht0 (by rw [h]; rfl)
    refine (HasDerivAt.of_local_left_inverse (f := G) (f' := deriv G t) (hc.continuousAt (hO.mem_nhds ⟨t, ht, rfl⟩)) ?_
      (B.deriv_ne' D hε hN ht ht0).1 ?_).differentiableAt.differentiableWithinAt
    · rw [hinv t ht]; exact (B.d.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
    · filter_upwards [hO.mem_nhds ⟨t, ht, rfl⟩] with y hy
      obtain ⟨u, hu, rfl⟩ := hy
      rw [hinv u hu]
  intro h0
  have h1 : HasDerivAt G 0 0 := by
    have := (B.d.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
    rwa [h0] at this
  have h2 := (hhd.differentiableAt (hO.mem_nhds hG0)).hasDerivAt
  have h3 := HasDerivAt.comp (0 : ℂ) h2 h1
  rw [mul_zero] at h3
  have h4 : h ∘ G =ᶠ[𝓝 0] id := by filter_upwards [isOpen_ball.mem_nhds hs] with t ht using hinv t ht
  exact one_ne_zero ((hasDerivAt_id (0 : ℂ)).unique (h3.congr_of_eventuallyEq h4.symm))

end Branch

end Gasket
