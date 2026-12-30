import Gasket.NoIndifferentProof
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Local degrees and lifts through critical points

`deg1 P Q a` is the local degree of `P/Q` at `a`. If `g(s) = t + s^q u(s)` with `u(0) ≠ 0`, and the local degrees at all preimages of `t` divide `q`, then the equation
`P(G) = g Q(G)` has a holomorphic solution in the unit disc through every preimage of every value of `g` (`all_lifts`). There are as many solutions as preimages.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

/-- `P - tQ` -/
noncomputable def fibre (P Q : ℂ[X]) (t : ℂ) : ℂ[X] := P - C t * Q

theorem eval_fibre {t z : ℂ} : (fibre P Q t).eval z = P.eval z - t * Q.eval z := by simp [fibre]

theorem fibre_spec (D : RatData P Q n) (t : ℂ) : fibre P Q t ≠ 0 ∧ (fibre P Q t).natDegree = P.natDegree := by
  have hn := D.hn
  have h1 : (C t * Q).natDegree < P.natDegree := (natDegree_C_mul_le t Q).trans_lt (by rw [D.hdeg]; omega)
  have h2 : (fibre P Q t).natDegree = P.natDegree := natDegree_sub_eq_left_of_natDegree_lt h1
  refine ⟨fun h => ?_, h2⟩
  rw [h, natDegree_zero] at h2; omega

/-- the local degree of `P/Q` at a point which is not a pole -/
noncomputable def deg1 (P Q : ℂ[X]) (a : ℂ) : ℕ := (fibre P Q (P.eval a / Q.eval a)).rootMultiplicity a

theorem deg1_eq {a t : ℂ} (hQ : Q.eval a ≠ 0) (h : P.eval a = t * Q.eval a) : deg1 P Q a = (fibre P Q t).rootMultiplicity a := by
  rw [deg1, (div_eq_iff hQ).2 h]

theorem deg1_pos (D : RatData P Q n) {a : ℂ} (hQ : Q.eval a ≠ 0) : 0 < deg1 P Q a := by
  rw [deg1, rootMultiplicity_pos (fibre_spec D _).1, IsRoot.def, eval_fibre, div_mul_cancel₀ _ hQ, sub_self]

theorem deg1_eq_one (D : RatData P Q n) {a : ℂ} (hQ : Q.eval a ≠ 0) (hW : (wron P Q).eval a ≠ 0) : deg1 P Q a = 1 := by
  refine le_antisymm (not_lt.1 fun h => hW ?_) (deg1_pos D hQ)
  rw [deg1, one_lt_rootMultiplicity_iff_isRoot (fibre_spec D _).1] at h
  have h1 := h.2
  rw [IsRoot.def, fibre, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at h1
  rw [wron, eval_sub, eval_mul, eval_mul]
  field_simp at h1
  linear_combination h1

/-- a holomorphic `e`-th root -/
theorem exists_root {q : ℂ → ℂ} {x₀ : ℂ} (hq : AnalyticAt ℂ q x₀) (h0 : q x₀ ≠ 0) {e : ℕ} (he : 0 < e) :
    ∃ ρ : ℂ → ℂ, AnalyticAt ℂ ρ x₀ ∧ ρ x₀ ≠ 0 ∧ ∀ᶠ x in 𝓝 x₀, ρ x ^ e = q x := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (q x₀) he
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow he.ne'] at hc; exact h0 hc.symm
  have h1 : AnalyticAt ℂ (fun x => q x / q x₀) x₀ := hq.div analyticAt_const h0
  have h2 : q x₀ / q x₀ ∈ slitPlane := by rw [div_self h0]; exact one_mem_slitPlane
  refine ⟨fun x => c * exp (log (q x / q x₀) / e), analyticAt_const.mul ((AnalyticAt.clog h1 h2).div analyticAt_const (by exact_mod_cast he.ne')).cexp,
    mul_ne_zero hc0 (exp_ne_zero _), ?_⟩
  filter_upwards [hq.continuousAt.eventually_ne h0] with x hx
  rw [mul_pow, hc, ← exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast he.ne' : (e : ℂ) ≠ 0), exp_log (div_ne_zero hx h0), mul_div_cancel₀ _ h0]

/-- the holomorphic inverse function theorem -/
theorem exists_inverse {η : ℂ → ℂ} {a : ℂ} (hη : AnalyticAt ℂ η a) (hd : deriv η a ≠ 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (η a) ∧ φ (η a) = a ∧ deriv φ (η a) ≠ 0 ∧ ∀ᶠ t in 𝓝 (η a), η (φ t) = t := by
  have hs : HasStrictDerivAt η (deriv η a) a := hη.hasStrictDerivAt
  set e := HasStrictFDerivAt.toOpenPartialHomeomorph _ (hs.hasStrictFDerivAt_equiv hd) with he
  have hcoe : (e : ℂ → ℂ) = η := HasStrictFDerivAt.toOpenPartialHomeomorph_coe (hs.hasStrictFDerivAt_equiv hd)
  have hLs : a ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source (hs.hasStrictFDerivAt_equiv hd)
  have hLt : η a ∈ e.target := by have := e.map_source hLs; rwa [hcoe] at this
  have hinv : e.symm (η a) = a := by have := e.left_inv hLs; rwa [hcoe] at this
  have hright : ∀ᶠ t in 𝓝 (η a), η (e.symm t) = t := by
    filter_upwards [e.open_target.mem_nhds hLt] with t ht
    have := e.right_inv ht; rwa [hcoe] at this
  have hcont : Tendsto e.symm (𝓝 (η a)) (𝓝 a) := by
    have := (e.symm.continuousAt (x := η a) hLt).tendsto; rwa [hinv] at this
  have hdiff : ∀ᶠ t in 𝓝 (η a), DifferentiableAt ℂ e.symm t := by
    have h1 : ∀ᶠ x in 𝓝 a, deriv η x ≠ 0 ∧ DifferentiableAt ℂ η x :=
      (hη.deriv.continuousAt.eventually_ne hd).and (hη.eventually_analyticAt.mono fun _ h => h.differentiableAt)
    filter_upwards [hcont.eventually h1, e.open_target.mem_nhds hLt] with t ht1 ht2
    exact (e.hasDerivAt_symm ht2 ht1.1 (by rw [hcoe]; exact ht1.2.hasDerivAt)).differentiableAt
  have han : AnalyticAt ℂ e.symm (η a) := analyticAt_iff_eventually_differentiableAt.2 hdiff
  refine ⟨e.symm, han, hinv, fun h0 => ?_, hright⟩
  have h1 : HasDerivAt (η ∘ e.symm) (deriv η a * deriv e.symm (η a)) (η a) :=
    HasDerivAt.comp (η a) (by rw [hinv]; exact hη.differentiableAt.hasDerivAt) han.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (η ∘ e.symm) 1 (η a) := (hasDerivAt_id _).congr_of_eventuallyEq hright
  have := h1.unique h2
  rw [h0, mul_zero] at this; exact zero_ne_one this

/-- **Local lifts through a critical point.** -/
theorem local_lifts (D : RatData P Q n) {g u : ℂ → ℂ} {a t : ℂ} (hQ : Q.eval a ≠ 0) (ha : P.eval a = t * Q.eval a) {m : ℕ} (hm : 0 < m)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) (hg : ∀ᶠ s in 𝓝 0, g s = t + s ^ (m * deg1 P Q a) * u s) :
    ∃ v : Fin (deg1 P Q a) → ℂ → ℂ, (∀ j, AnalyticAt ℂ (v j) 0) ∧ (∀ j, v j 0 ≠ 0) ∧ (Injective fun j => v j 0) ∧
      ∀ j, ∀ᶠ s in 𝓝 0, P.eval (a + s ^ m * v j s) = g s * Q.eval (a + s ^ m * v j s) := by
  set e := deg1 P Q a with he
  have he0 : 0 < e := deg1_pos D hQ
  -- `P - tQ = (X - a)^e r`
  obtain ⟨r, hr, hra⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (fibre P Q t) (fibre_spec D t).1 a
  rw [← deg1_eq hQ ha, ← he] at hr
  have hra' : r.eval a ≠ 0 := fun h => hra (dvd_iff_isRoot.2 h)
  have hfac : ∀ w, P.eval w - t * Q.eval w = (w - a) ^ e * r.eval w := by
    intro w; rw [← eval_fibre, hr]; simp
  have hpan : ∀ (p : ℂ[X]) (x : ℂ), AnalyticAt ℂ (fun z => p.eval z) x := fun p x => p.differentiable.analyticAt x
  -- the coordinate `η` with `P/Q - t = η^e`
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := exists_root (q := fun w => r.eval w / Q.eval w) ((hpan r a).div (hpan Q a) hQ) (div_ne_zero hra' hQ) he0
  set η : ℂ → ℂ := fun w => (w - a) * ρ w with hη
  have hηan : AnalyticAt ℂ η a := (analyticAt_id.sub analyticAt_const).mul hρ1
  have hηa : η a = 0 := by simp [hη]
  have hηd : deriv η a ≠ 0 := by
    have h1 : HasDerivAt η (1 * ρ a + (a - a) * deriv ρ a) a := ((hasDerivAt_id a).sub_const a).mul hρ1.differentiableAt.hasDerivAt
    rw [h1.deriv, sub_self, zero_mul, add_zero, one_mul]; exact hρ2
  obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := exists_inverse hηan hηd
  rw [hηa] at hφ1 hφ2 hφ3 hφ4
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_root hu hu0 he0
  -- the roots of unity
  have hprim := Complex.isPrimitiveRoot_exp e he0.ne'
  set ζ := exp (2 * Real.pi * I / e) with hζ
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  set y : Fin e → ℂ → ℂ := fun j s => ζ ^ (j : ℕ) * (s ^ m * w s) with hy
  have hyan : ∀ j, AnalyticAt ℂ (y j) 0 := fun j => analyticAt_const.mul ((analyticAt_id.pow m).mul hw1)
  have hy0 : ∀ j, y j 0 = 0 := fun j => by simp [hy, hm.ne']
  have hDan : AnalyticAt ℂ (dslope φ 0) 0 := by
    obtain ⟨p, hp⟩ := hφ1; exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hφe : ∀ x, φ x = a + x * dslope φ 0 x := by
    intro x
    have := sub_smul_dslope φ 0 x
    rw [sub_zero, smul_eq_mul, hφ2] at this
    rw [this]; ring
  refine ⟨fun j s => ζ ^ (j : ℕ) * w s * dslope φ 0 (y j s), fun j => ?_, fun j => ?_, ?_, fun j => ?_⟩
  · exact (analyticAt_const.mul hw1).mul (AnalyticAt.comp' (by rw [hy0]; exact hDan) (hyan j))
  · change ζ ^ (j : ℕ) * w 0 * dslope φ 0 (y j 0) ≠ 0
    rw [hy0, dslope_same]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hζ0) hw2) hφ3
  · intro i j hij
    change ζ ^ (i : ℕ) * w 0 * dslope φ 0 (y i 0) = ζ ^ (j : ℕ) * w 0 * dslope φ 0 (y j 0) at hij
    rw [hy0, hy0, dslope_same] at hij
    exact Fin.ext (hprim.pow_inj i.2 j.2 (mul_right_cancel₀ hw2 (mul_right_cancel₀ hφ3 hij)))
  · have hty : Tendsto (y j) (𝓝 0) (𝓝 0) := by have := (hyan j).continuousAt.tendsto; rwa [hy0] at this
    have htφ : Tendsto (fun s => φ (y j s)) (𝓝 0) (𝓝 a) := by
      have h1 := hφ1.continuousAt.tendsto; rw [hφ2] at h1; exact h1.comp hty
    filter_upwards [hty.eventually hφ4, htφ.eventually hρ3, hw3, hg, htφ.eventually (Q.continuous.continuousAt.eventually_ne hQ)] with s h1 h2 h3 h4 h5
    have h6 : a + s ^ m * (ζ ^ (j : ℕ) * w s * dslope φ 0 (y j s)) = φ (y j s) := by
      rw [hφe (y j s)]; simp only [hy]; ring
    change P.eval (a + s ^ m * (ζ ^ (j : ℕ) * w s * dslope φ 0 (y j s))) = g s * Q.eval (a + s ^ m * (ζ ^ (j : ℕ) * w s * dslope φ 0 (y j s)))
    rw [h6]
    set W := φ (y j s) with hW
    have h7 : (W - a) ^ e * ρ W ^ e = (s ^ m) ^ e * u s := by
      have h8 : (W - a) * ρ W = ζ ^ (j : ℕ) * (s ^ m * w s) := h1
      rw [← mul_pow, h8, mul_pow, mul_pow, h3, ← pow_mul, mul_comm (j : ℕ) e, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
    rw [h2] at h7
    have h9 := hfac W
    have h10 : (W - a) ^ e * r.eval W = (s ^ m) ^ e * u s * Q.eval W := by
      rw [← h7]; field_simp
    rw [h4, pow_mul]
    linear_combination h9 + h10

/-- **All lifts**: if the local degrees divide the order `q`, there is a lift_sol through every preimage. -/
theorem all_lifts (D : RatData P Q n) {h g u : ℂ → ℂ} {i q : ℕ} (hq : 0 < q) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hbr : ∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[i] (g s : Sph) = (h s : Sph)) (hav : ∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → (h s : Sph) ∉ critOrbits P Q)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) (hgu : ∀ᶠ s in 𝓝 0, g s = g 0 + s ^ q * u s)
    (hdvd : ∀ a, P.eval a = g 0 * Q.eval a → deg1 P Q a ∣ q) {s₁ c : ℂ} (hs₁ : s₁ ∈ ball (0 : ℂ) 1) (hc : P.eval c = g s₁ * Q.eval c) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ (∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[i + 1] (G s : Sph) = (h s : Sph)) ∧ G s₁ = c ∧
      P.eval (G 0) = g 0 * Q.eval (G 0) ∧ ∃ v, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 0, G s = G 0 + s ^ (q / deg1 P Q (G 0)) * v s := by
  classical
  set R := (fibre P Q (g 0)).roots.toFinset with hR
  have hRm : ∀ a, a ∈ R ↔ P.eval a = g 0 * Q.eval a := by
    intro a; rw [hR, Multiset.mem_toFinset, mem_roots (fibre_spec D _).1, IsRoot.def, eval_fibre, sub_eq_zero]
  -- a lift_sol for every root and every root of unity
  have hex : ∀ a ∈ R, ∃ (G v : Fin (deg1 P Q a) → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (G j) (ball 0 1)) ∧
      (∀ j, ∀ s ∈ ball (0 : ℂ) 1, P.eval (G j s) = g s * Q.eval (G j s)) ∧
      (∀ j, ∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[i + 1] (G j s : Sph) = (h s : Sph)) ∧ (∀ j, G j 0 = a) ∧ (∀ j, AnalyticAt ℂ (v j) 0) ∧
      (∀ j, v j 0 ≠ 0) ∧ (Injective fun j => v j 0) ∧ ∀ j, ∀ᶠ s in 𝓝 0, G j s = a + s ^ (q / deg1 P Q a) * v j s := by
    intro a ha
    have ha' := (hRm a).1 ha
    have hQa := D.Q_ne_zero ha'
    have hd0 := deg1_pos D hQa
    have hdq := hdvd a ha'
    have hm : 0 < q / deg1 P Q a := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    obtain ⟨v, v1, v2, v3, v4⟩ := local_lifts D hQa ha' hm hu hu0 (by rw [Nat.div_mul_cancel hdq]; exact hgu)
    have hG : ∀ j, ∃ G, DifferentiableOn ℂ G (ball 0 1) ∧ G =ᶠ[𝓝 0] (fun s => a + s ^ (q / deg1 P Q a) * v j s) ∧
        (∀ s ∈ ball (0 : ℂ) 1, P.eval (G s) = g s * Q.eval (G s)) ∧ ∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[i + 1] (G s : Sph) = (h s : Sph) := by
      intro j
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((v1 j).eventually_analyticAt.and (v4 j))
      exact branch_step D hg hbr hav hε (g₀ := fun s => a + s ^ (q / deg1 P Q a) * v j s) (fun s hs =>
        ((differentiableAt_const a).add ((differentiableAt_id.pow _).mul (hb s hs).1.differentiableAt)).differentiableWithinAt) fun s hs => (hb s hs).2
    choose G G1 G2 G3 G4 using hG
    exact ⟨G, v, G1, G3, G4, fun j => by rw [(G2 j).self_of_nhds]; simp [hm.ne'], v1, v2, v3, G2⟩
  choose! G v G1 G2 G3 G4 v1 v2 v3 G5 using hex
  suffices hs : ∃ a ∈ R, ∃ j : Fin (deg1 P Q a), G a j s₁ = c by
    obtain ⟨a, ha, j, hj⟩ := hs
    have h0 := G4 a ha j
    refine ⟨G a j, G1 a ha j, G3 a ha j, hj, by rw [h0]; exact (hRm a).1 ha, v a j, v1 a ha j, v2 a ha j, ?_⟩
    rw [h0]; exact G5 a ha j
  by_cases hs0 : s₁ = 0
  · subst hs0
    have ha : c ∈ R := (hRm c).2 hc
    exact ⟨c, ha, ⟨0, deg1_pos D (D.Q_ne_zero hc)⟩, G4 c ha _⟩
  -- counting
  set S := (fibre P Q (g s₁)).roots.toFinset with hS
  have hSm : ∀ a, a ∈ S ↔ P.eval a = g s₁ * Q.eval a := by
    intro a; rw [hS, Multiset.mem_toFinset, mem_roots (fibre_spec D _).1, IsRoot.def, eval_fibre, sub_eq_zero]
  set T : Finset (Σ a : ℂ, Fin (deg1 P Q a)) := R.sigma fun a => Finset.univ with hT
  have hcard : S.card ≤ T.card := by
    have h1 : T.card = P.natDegree := by
      rw [hT, Finset.card_sigma]
      have h2 : ∀ a ∈ R, (Finset.univ : Finset (Fin (deg1 P Q a))).card = (fibre P Q (g 0)).roots.count a := by
        intro a ha
        have ha' := (hRm a).1 ha
        rw [Finset.card_univ, Fintype.card_fin, count_roots, deg1_eq (D.Q_ne_zero ha') ha']
      rw [Finset.sum_congr rfl h2, hR, Multiset.toFinset_sum_count_eq, ← (fibre_spec D (g 0)).2]
      exact splits_iff_card_roots.1 (IsAlgClosed.splits _)
    rw [h1, ← (fibre_spec D (g s₁)).2]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have hinj : Set.InjOn (fun x : Σ a : ℂ, Fin (deg1 P Q a) => G x.1 x.2 s₁) T := by
    rintro ⟨a, j⟩ hx ⟨a', j'⟩ hx' heq
    have ha : a ∈ R := (Finset.mem_sigma.1 hx).1
    have ha' : a' ∈ R := (Finset.mem_sigma.1 hx').1
    change G a j s₁ = G a' j' s₁ at heq
    have hE : EqOn (G a j) (G a' j') (ball 0 1) := by
      refine solution_unique D isOpen_ball (convex_ball _ _).isPreconnected (G1 a ha j) (G1 a' ha' j') (G2 a ha j) (G2 a' ha' j') hs₁ heq fun hW => ?_
      refine hav s₁ hs₁ hs0 ⟨_, mem_critSet hW, i + 1, (G3 a ha j s₁ hs₁).symm⟩
    have h0 := hE (mem_ball_self one_pos)
    rw [G4 a ha, G4 a' ha'] at h0
    subst h0
    have hv : (v a j) 0 = (v a j') 0 := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), v a j s = v a j' s := by
        filter_upwards [nhdsWithin_le_nhds (G5 a ha j), nhdsWithin_le_nhds (G5 a ha j'), nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin] with s e1 e2 e3 e4
        have h2 := hE e3
        rw [e1, e2] at h2
        exact mul_left_cancel₀ (pow_ne_zero _ e4) (add_left_cancel h2)
      exact tendsto_nhds_unique (((v1 a ha j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h1)
        ((v1 a ha j').continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [v3 a ha hv]
  obtain ⟨⟨a, j⟩, hx, hxc⟩ := Finset.surjOn_of_injOn_of_card_le (s := T) (t := S) (fun x : Σ a : ℂ, Fin (deg1 P Q a) => G x.1 x.2 s₁)
    (fun x hx => (hSm _).2 (G2 x.1 (Finset.mem_sigma.1 hx).1 x.2 s₁ hs₁)) hinj hcard ((hSm c).2 hc)
  exact ⟨a, (Finset.mem_sigma.1 hx).1, j, hxc⟩

end Gasket
