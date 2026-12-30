import Gasket.Univalent
import Gasket.AreaZero

/-!
# The scales of the Julia set of a postcritically finite map

For a point `x` of the Julia set `J` and `k ≥ 0` the number `r x k` is the size of the set around `x` which `f^k` blows up to a fixed size:
the absolute value of the derivative of an injective branch of `f^{-k}(y + ε t^e)`. `Pcf.scales` collects the properties of these numbers; they are what the proof of
the theorem of Eroğlu, Rohde and Solomyak needs from the side of the Julia set.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some

variable {P Q : ℂ[X]} {n : ℕ}

/-- the iterate as a function of the plane; the value is `0` if the iterate is `∞` -/
noncomputable def It (P Q : ℂ[X]) (k : ℕ) (x : ℂ) : ℂ := low ((ratMap P Q)^[k] (x : Sph))

/-- if `v ↦ v^e` is almost constant on a connected set, then the set is small -/
theorem root_near {e : ℕ} (he : 0 < e) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ ω > 0, ∀ (K : Set ℂ) (u : ℂ), IsPreconnected K → u ∈ K → (∀ v ∈ K, ‖v ^ e - u ^ e‖ < ω) → ∀ v ∈ K, ‖v - u‖ < s₀ := by
  set η : ℝ := s₀ / (2 * e + 2) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η ^ e, by positivity, fun K u hK huK h v hv => ?_⟩
  by_contra hcon
  have hval : ∀ l ∈ Finset.range (e + 1), ∃ s ∈ K, ‖s - u‖ = (2 * l + 1) * η := by
    intro l hl
    have h1 : (l : ℝ) ≤ e := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have h2 : (2 * l + 1) * η ≤ s₀ := by
      calc (2 * l + 1) * η ≤ (2 * e + 2) * η := by gcongr; linarith
        _ = s₀ := by rw [hη]; field_simp
    exact hK.intermediate_value huK hv (f := fun s => ‖s - u‖) (by fun_prop) ⟨by simp; positivity, h2.trans (not_lt.1 hcon)⟩
  choose! s hsK hs using hval
  set p : ℂ[X] := X ^ e - C (u ^ e) with hp
  have hpm : p.Monic := monic_X_pow_sub_C _ he.ne'
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = e := by rw [← hsplit.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  have hroot : ∀ l ∈ Finset.range (e + 1), ∃ r ∈ p.roots.toFinset, ‖s l - r‖ < η := by
    intro l hl
    by_contra h1
    push Not at h1
    have h2 := h _ (hsK l hl)
    have h3 : s l ^ e - u ^ e = (p.roots.map fun r => s l - r).prod := by
      rw [← hsplit.eval_eq_prod_roots_of_monic hpm]; simp [hp]
    have h4 : ∀ m : Multiset ℂ, (∀ r ∈ m, η ≤ ‖s l - r‖) → η ^ m.card ≤ ‖(m.map fun r => s l - r).prod‖ := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        intro h5
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
        exact mul_le_mul (h5 a (Multiset.mem_cons_self a m)) (ih fun r hr => h5 r (Multiset.mem_cons_of_mem hr)) (by positivity) (norm_nonneg _)
    have h5 := h4 p.roots fun r hr => h1 r (Multiset.mem_toFinset.2 hr)
    rw [hcard, ← h3] at h5
    exact absurd h2 (not_lt.2 h5)
  choose! ζ hζm hζs using hroot
  obtain ⟨l, hl, l', hl', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := p.roots.toFinset) (f := ζ)
    (by rw [Finset.card_range]; exact (Multiset.toFinset_card_le _).trans_lt (by omega)) (fun l hl => hζm l hl)
  have key : ∀ l ∈ Finset.range (e + 1), |(2 * l + 1) * η - ‖ζ l - u‖| < η := fun l hl => by
    rw [← hs l hl]
    refine (abs_norm_sub_norm_le _ _).trans_lt ?_
    rw [sub_sub_sub_cancel_right]; exact hζs l hl
  have h1 := abs_lt.1 (key l hl)
  have h2 := abs_lt.1 (key l' hl')
  rw [heq] at h1
  rcases lt_or_gt_of_ne hne with h3 | h3
  · have h4 : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h3
    nlinarith
  · have h4 : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h3
    nlinarith

/-- the preimage of a connected set containing `0` under `v ↦ v^e` is connected -/
theorem root_connected {e : ℕ} (he : 0 < e) {F : Set ℂ} (hF : IsPreconnected F) (h0 : (0 : ℂ) ∈ F) : IsPreconnected {v : ℂ | v ^ e ∈ F} := by
  set p : ℂ → ℂ := fun v => v ^ e with hp
  have hpc : Continuous p := by fun_prop
  have hop : IsOpenMap p := by
    have h1 : AnalyticOnNhd ℂ p univ := fun x _ => by fun_prop
    rcases h1.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h2
    · have e0 := hw 0 (mem_univ _)
      have e1 := hw 1 (mem_univ _)
      simp only [hp, zero_pow he.ne', one_pow] at e0 e1
      exact absurd (e0.trans e1.symm) zero_ne_one
    · exact fun U hU => h2 U (subset_univ _) hU
  have hcl : IsClosedMap p := by
    refine (isProperMap_iff_tendsto_cocompact.2 ⟨hpc, ?_⟩).isClosedMap
    rw [← cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    have h1 : norm ∘ p = (fun t : ℝ => t ^ e) ∘ (norm : ℂ → ℝ) := by funext v; simp [hp]
    rw [h1]
    exact (tendsto_pow_atTop he.ne').comp tendsto_comap
  have hq1 := hop.restrictPreimage F
  have hq2 := hcl.restrictPreimage F
  have hFp : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.1 hF
  change IsPreconnected (p ⁻¹' F)
  rw [isPreconnected_iff_preconnectedSpace]
  have h0' : (0 : ℂ) ∈ p ⁻¹' F := by rw [mem_preimage, hp]; simp only [zero_pow he.ne']; exact h0
  have hall : ∀ A : Set (p ⁻¹' F), IsClopen A → A.Nonempty → (⟨0, h0'⟩ : p ⁻¹' F) ∈ A := by
    intro A hA hne
    have h1 : IsClopen (F.restrictPreimage p '' A) := ⟨hq2 A hA.1, hq1 A hA.2⟩
    have h2 := h1.eq_univ (hne.image _)
    obtain ⟨⟨a, ha⟩, haA, h3⟩ := h2.symm ▸ mem_univ (⟨0, h0⟩ : F)
    have h4 : a ^ e = 0 := congrArg Subtype.val h3
    have h5 := eq_zero_of_pow_eq_zero h4
    subst h5
    exact haA
  refine preconnectedSpace_iff_clopen.2 fun A hA => ?_
  by_contra hcon
  push Not at hcon
  have h1 := hall A hA hcon.1
  have h2 := hall Aᶜ hA.compl (nonempty_compl.2 hcon.2)
  exact h2 h1

/-- the data of a disc of the finite cover: centre, radius, exponent, size of the neighbourhood -/
structure GoodDisc (P Q : ℂ[X]) (ε' : ℝ) (τ : ℂ × ℝ × ℕ × ℝ) : Prop where
  hy : τ.1 ∈ JJ P Q
  hε : 0 < τ.2.1
  he : 0 < τ.2.2.1
  hσ : 0 < τ.2.2.2
  hσε : τ.2.2.2 ≤ τ.2.1 * (1 / 4) ^ τ.2.2.1
  conn : ∀ x ∈ JJ P Q, dist x τ.1 < τ.2.2.2 → ∃ E ⊆ JJ P Q, IsPreconnected E ∧ τ.1 ∈ E ∧ x ∈ E ∧ E ⊆ ball τ.1 ε' ∧ E ⊆ ball τ.1 (τ.2.1 * (1 / 2) ^ τ.2.2.1)

/-- an injective branch through `x` -/
structure Loc (P Q : ℂ[X]) (k : ℕ) (x : ℂ) (τ : ℂ × ℝ × ℕ × ℝ) (H : ℂ → ℂ) (u : ℂ) : Prop where
  b : Branch P Q τ.1 τ.2.1 τ.2.2.1 k H
  inj : InjOn H (ball 0 1)
  hu : τ.2.1 * ‖u‖ ^ τ.2.2.1 < τ.2.2.2 / 2
  hx : H u = x

theorem JJ_iter (hinv : ∀ x, ratMap P Q x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q)) (k : ℕ) (x : Sph) :
    (ratMap P Q)^[k] x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', hinv, ih]

section

variable (D : Pcf P Q n) (hinv : ∀ x, ratMap P Q x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q))
include D hinv

theorem infty_notMem : (∞ : Sph) ∉ frontier (ratBasin P Q) := by
  intro h
  rw [D.isOpen_ratBasin.frontier_eq] at h
  exact h.2 infty_mem_ratBasin

theorem coe_It {x : ℂ} (hx : x ∈ JJ P Q) (k : ℕ) : (ratMap P Q)^[k] (x : Sph) = (It P Q k x : Sph) :=
  (coe_low fun h => infty_notMem D hinv (h ▸ (JJ_iter hinv k x).2 hx)).symm

theorem It_mem {x : ℂ} (hx : x ∈ JJ P Q) (k : ℕ) : It P Q k x ∈ JJ P Q := by
  change (It P Q k x : Sph) ∈ frontier (ratBasin P Q)
  rw [← coe_It D hinv hx]; exact (JJ_iter hinv k x).2 hx

/-- **The finite cover** -/
theorem exists_locs (hloc : ∀ η > 0, ∃ σ > 0, ∀ x ∈ JJ P Q, ∀ y ∈ JJ P Q, dist x y < σ → ∃ E ⊆ JJ P Q, IsPreconnected E ∧ y ∈ E ∧ x ∈ E ∧ E ⊆ ball y η)
    {ε' : ℝ} (hε' : 0 < ε') : ∃ T : Set (ℂ × ℝ × ℕ × ℝ), T.Finite ∧ (∀ τ ∈ T, GoodDisc P Q ε' τ) ∧
      ∀ k, ∀ x ∈ JJ P Q, ∃ τ ∈ T, ∃ H u, Loc P Q k x τ H u := by
  have h1 : ∀ y ∈ JJ P Q, ∃ (N : ℕ) (ε σ : ℝ), Disc P Q y ε N ∧ 0 < σ ∧ σ ≤ ε * (1 / 4) ^ N ∧
      ∀ x ∈ JJ P Q, dist x y < σ → ∃ E ⊆ JJ P Q, IsPreconnected E ∧ y ∈ E ∧ x ∈ E ∧ E ⊆ ball y (min ε' (ε * (1 / 2) ^ N)) := by
    intro y hy
    obtain ⟨N, ε, hε, h⟩ := D.exists_disc hy
    obtain ⟨σ, hσ, h2⟩ := hloc (min ε' (ε * (1 / 2) ^ N)) (by positivity)
    exact ⟨N, ε, min σ (ε * (1 / 4) ^ N), h ε hε le_rfl, by positivity, min_le_right _ _,
      fun x hx hxy => h2 x hx y hy (hxy.trans_le (min_le_left _ _))⟩
  choose! N ε σ hD hσ hσε hE using h1
  obtain ⟨-, -, hJc⟩ : True ∧ True ∧ IsCompact (JJ P Q) := ⟨trivial, trivial, by
    have := D.toRatData.JJ_facts fun x hx => (hinv x).2 hx
    exact this.1⟩
  obtain ⟨t, ht, hcov⟩ := hJc.elim_nhds_subcover (fun y => ball y (σ y / 2)) fun y hy => ball_mem_nhds _ (half_pos (hσ y hy))
  refine ⟨⋃ y ∈ t, (fun e => (y, ε y, e, σ y)) '' Icc 1 (N y), t.finite_toSet.biUnion fun y _ => (finite_Icc _ _).image _, ?_, ?_⟩
  · intro τ hτ
    simp only [mem_iUnion] at hτ
    obtain ⟨y, hyt, e, ⟨he1, he2⟩, rfl⟩ := hτ
    have hy := ht y hyt
    have hεy := (hD y hy).hε
    refine ⟨hy, hεy, he1, hσ y hy, (hσε y hy).trans ?_, fun x hx hxy => ?_⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) he2) hεy.le
    · obtain ⟨E, hEJ, hEc, hyE, hxE, hEb⟩ := hE y hy x hx hxy
      exact ⟨E, hEJ, hEc, hyE, hxE, hEb.trans (ball_subset_ball (min_le_left _ _)), hEb.trans (ball_subset_ball ((min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) he2) hεy.le)))⟩
  · intro k x hx
    have h2 := It_mem D hinv hx k
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hcov h2)
    have hy := ht y hyt
    have hεy := (hD y hy).hε
    have hN := (hD y hy).hN
    have hε0 : (ε y : ℂ) ≠ 0 := by exact_mod_cast hεy.ne'
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((It P Q k x - y) / ε y) hN
    have hs1 : It P Q k x = y + ε y * s ^ N y := by rw [hs, mul_div_cancel₀ _ hε0]; ring
    have hs2 : ε y * ‖s‖ ^ N y < σ y / 2 := by
      rw [hs1, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hεy.le] at hxy
      exact hxy
    have hs3 : s ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      by_contra hcon
      have h3 : 1 ≤ ‖s‖ ^ N y := one_le_pow₀ (not_lt.1 hcon)
      have h4 : (1 / 4 : ℝ) ^ N y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [hσε y hy, hσ y hy]
    obtain ⟨G, B, hG⟩ := (hD y hy).ex k s hs3 x (by rw [coe_It D hinv hx, hs1])
    obtain ⟨e, j, H, he, hj, hej, B', hi, hGH⟩ := B.univalent D.toRatData hεy hN
    refine ⟨(y, ε y, e, σ y), mem_iUnion₂.2 ⟨y, hyt, e, ⟨he, Nat.le_of_dvd hN ⟨j, hej.symm⟩⟩, rfl⟩, H, s ^ j, B', hi, ?_, ?_⟩
    · change ε y * ‖s ^ j‖ ^ e < σ y / 2
      rwa [← norm_pow, ← pow_mul, mul_comm j e, hej, norm_pow]
    · rw [← hGH s hs3, hG]

end

namespace Loc

variable {k : ℕ} {x : ℂ} {τ : ℂ × ℝ × ℕ × ℝ} {H : ℂ → ℂ} {u : ℂ} {ε' : ℝ}

theorem u_le (L : Loc P Q k x τ H u) (Gd : GoodDisc P Q ε' τ) : ‖u‖ ≤ 1 / 4 := by
  by_contra hcon
  have h1 : (1 / 4 : ℝ) ^ τ.2.2.1 ≤ ‖u‖ ^ τ.2.2.1 := pow_le_pow_left₀ (by norm_num) (not_le.1 hcon).le _
  have h2 := mul_le_mul_of_nonneg_left h1 Gd.hε.le
  linarith [L.hu, Gd.hσε, Gd.hσ]

theorem ne (L : Loc P Q k x τ H u) (Gd : GoodDisc P Q ε' τ) (D : RatData P Q n) : ∀ s ∈ ball (0 : ℂ) 1, deriv H s ≠ 0 :=
  L.b.deriv_ne_of_inj D Gd.hε Gd.he L.inj

theorem pos (L : Loc P Q k x τ H u) (Gd : GoodDisc P Q ε' τ) (D : RatData P Q n) : 0 < ‖deriv H u‖ :=
  norm_pos_iff.2 (L.ne Gd D u (mem_ball_zero_iff.2 (by linarith [L.u_le Gd])))

/-- the upper estimate -/
theorem up (L : Loc P Q k x τ H u) (Gd : GoodDisc P Q ε' τ) (D : RatData P Q n) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) :
    ‖H v - x‖ ≤ KK ^ 4 * ‖deriv H u‖ * ‖v - u‖ := by
  have hu := L.u_le Gd
  rw [← L.hx]
  refine (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => L.b.d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hw]))))
    (fun w hw => distort L.b.d L.inj (L.ne Gd D) (mem_closedBall_zero_iff.1 hw) (by linarith)) (mem_closedBall_zero_iff.2 (by linarith)) (mem_closedBall_zero_iff.2 hv)

/-- the image of a disc contains a disc -/
theorem cov (L : Loc P Q k x τ H u) (Gd : GoodDisc P Q ε' τ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) {a : ℂ}
    (ha : 800 * ‖a - x‖ < ρ * ‖deriv H u‖) : ∃ w, ‖w - u‖ < ρ ∧ H w = a := by
  have hu := L.u_le Gd
  have hsub : ∀ s ∈ ball (0 : ℂ) 1, u + ρ * s ∈ ball (0 : ℂ) 1 := by
    intro s hs
    rw [mem_ball_zero_iff] at hs ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    nlinarith
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hin : ∀ s : ℂ, HasDerivAt (fun s : ℂ => u + ρ * s) ρ s := fun s => by simpa using ((hasDerivAt_id s).const_mul (ρ : ℂ)).const_add u
  have hd : ∀ s ∈ ball (0 : ℂ) 1, HasDerivAt (fun s => H (u + ρ * s)) (deriv H (u + ρ * s) * ρ) s := fun s hs =>
    (L.b.d.differentiableAt (isOpen_ball.mem_nhds (hsub s hs))).hasDerivAt.comp s (hin s)
  obtain ⟨s, hs, h1⟩ := covering (g := fun s => H (u + ρ * s)) (b := a) (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs t ht h => mul_left_cancel₀ hρ0 (add_left_cancel (L.inj (hsub s hs) (hsub t ht) h)))
    (by rw [(hd 0 (mem_ball_self one_pos)).deriv, mul_zero, add_zero, L.hx, norm_mul, norm_real, Real.norm_of_nonneg hρ.le, mul_comm _ ρ]; exact ha)
  refine ⟨u + ρ * s, ?_, h1⟩
  rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
  exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hs)

/-- a connected set through `x` with a small image lies in the image of the smaller disc -/
theorem capture (L : Loc P Q k x τ H u) (Gd : GoodDisc P Q ε' τ) (D : RatData P Q n) {A : Set ℂ} (hA : IsPreconnected A) (hxA : x ∈ A)
    (hAf : ∀ y ∈ A, ∃ w : ℂ, (ratMap P Q)^[k] (y : Sph) = w ∧ ‖w - (τ.1 + τ.2.1 * u ^ τ.2.2.1)‖ < τ.2.1 * (1 / 4) ^ τ.2.2.1) :
    A ⊆ H '' ball 0 (1 / 2) := by
  have hu := L.u_le Gd
  refine L.b.contains D Gd.hε Gd.he (by norm_num) (by norm_num) hA (fun y hy => ?_) ⟨x, hxA, u, mem_ball_zero_iff.2 (by linarith), L.hx⟩
  obtain ⟨w, h1, h2⟩ := hAf y hy
  refine ⟨w, ?_, h1⟩
  rw [mem_ball, dist_eq_norm]
  have h3 : w - τ.1 = (w - (τ.1 + τ.2.1 * u ^ τ.2.2.1)) + τ.2.1 * u ^ τ.2.2.1 := by ring
  have h4 : ‖(τ.2.1 : ℂ) * u ^ τ.2.2.1‖ < τ.2.1 * (1 / 4) ^ τ.2.2.1 := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg Gd.hε.le]
    linarith [L.hu, Gd.hσε, Gd.hσ]
  have h5 : 2 * (1 / 4 : ℝ) ^ τ.2.2.1 ≤ (1 / 2) ^ τ.2.2.1 := by
    have h6 : (1 / 4 : ℝ) ^ τ.2.2.1 = (1 / 2) ^ τ.2.2.1 * (1 / 2) ^ τ.2.2.1 := by rw [← mul_pow]; norm_num
    have h7 : (1 / 2 : ℝ) ^ τ.2.2.1 ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) Gd.he.ne'
    have h8 : (0 : ℝ) < (1 / 2) ^ τ.2.2.1 := by positivity
    rw [h6]; nlinarith
  rw [h3]
  refine (norm_add_le _ _).trans_lt ?_
  have h9 := mul_le_mul_of_nonneg_left h5 Gd.hε.le
  linarith

theorem it_eq (L : Loc P Q k x τ H u) (Gd : GoodDisc P Q ε' τ) : (ratMap P Q)^[k] (x : Sph) = ((τ.1 + τ.2.1 * u ^ τ.2.2.1 : ℂ) : Sph) := by
  rw [← L.hx]; exact L.b.e u (mem_ball_zero_iff.2 (by linarith [L.u_le Gd]))

end Loc


/-- finitely many conditions, each of which holds for all small numbers, hold together for a number -/
theorem exists_small {α : Type*} {T : Set α} (hT : T.Finite) {p : α → ℝ → Prop} (h : ∀ τ ∈ T, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → p τ s) :
    ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∀ τ ∈ T, p τ s := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ ∈ T, p τ s := by
    refine (eventually_all_finite hT).2 fun τ hτ => ?_
    obtain ⟨s₀, hs₀, h2⟩ := h τ hτ
    filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs using h2 s hs.1 hs.2
  obtain ⟨s₀, hs₀, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  exact ⟨s₀, hs₀, fun s h3 h4 => h2 ⟨h3, h4⟩⟩

/-- `v ↦ y + ε v^e` is uniformly continuous on the unit disc -/
theorem pow_uniform (y : ℂ) (ε : ℝ) (e : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖v - u‖ < s → ‖(y + ε * v ^ e) - (y + ε * u ^ e)‖ < δ := by
  have h1 : UniformContinuousOn (fun v : ℂ => y + ε * v ^ e) (closedBall 0 1) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (by fun_prop)
  obtain ⟨s₀, hs₀, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 δ hδ
  refine ⟨s₀, hs₀, fun s _ hs u v hu hv h => ?_⟩
  have := h2 v (mem_closedBall_zero_iff.2 hv) u (mem_closedBall_zero_iff.2 hu) (by rw [dist_eq_norm]; exact h.trans_le hs)
  rwa [dist_eq_norm] at this

/-- branches over a disc centred in the Julia set are uniformly small -/
theorem Pcf.uniform_shrink (D : Pcf P Q n) (hinv : ∀ x, ratMap P Q x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q)) {y : ℂ}
    (hy : y ∈ JJ P Q) (ε : ℝ) {e : ℕ} (he : 0 < e) {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ m in atTop, ∀ G, Branch P Q y ε e m G → ∀ s s' : ℂ, ‖s‖ ≤ 1 / 2 → ‖s'‖ ≤ 1 / 2 → ‖G s - G s'‖ < ω := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨m, hm, h⟩ := extraction_of_frequently_atTop hcon
  push Not at h
  choose G hG s s' hs hs' hge using h
  have h1 := shrink_seq (g := G) (k := m) (h := fun s => y + ε * s ^ e) (M := ‖y‖ + |ε|) D.toRatData (fun s hs => ?_) hm.tendsto_atTop (fun j => (hG j).d) (fun j => (hG j).e)
    (mem_ball_self one_pos) (fun j => ?_) (r := 1 / 2) (by norm_num) hω
  · obtain ⟨j, hj⟩ := h1.exists
    exact absurd (hj _ (mem_closedBall_zero_iff.2 (hs j)) _ (mem_closedBall_zero_iff.2 (hs' j))) (not_lt.2 (hge j))
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    have : ‖s‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hs).le
    nlinarith [abs_nonneg ε]
  · refine frontier_subset_closure ((JJ_iter hinv (m j) _).1 ?_)
    rw [(hG j).e 0 (mem_ball_self one_pos), zero_pow he.ne', mul_zero, add_zero]
    exact hy

/-- the map is uniformly continuous near the Julia set -/
theorem Pcf.near (D : Pcf P Q n) (hinv : ∀ x, ratMap P Q x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q)) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ > 0, ∀ X ∈ JJ P Q, ∀ w : ℂ, ‖w - X‖ < δ → ∃ w' : ℂ, ratMap P Q (w : Sph) = w' ∧ ‖w' - It P Q 1 X‖ < ω := by
  have hJc : IsCompact (JJ P Q) := (D.toRatData.JJ_facts fun x hx => (hinv x).2 hx).1
  have hne : ∀ X ∈ JJ P Q, ratMap P Q (X : Sph) ≠ ∞ := fun X hX h => infty_notMem D hinv (h ▸ (hinv _).2 hX)
  have h1 : IsOpen {w : ℂ | ratMap P Q (w : Sph) ≠ ∞} := isOpen_ne.preimage (D.ratMap_continuous.comp continuous_coe)
  obtain ⟨δ₁, hδ₁, h2⟩ := hJc.exists_thickening_subset_open h1 hne
  have h3 := hJc.uniformContinuousAt_of_continuousAt (fun w : ℂ => It P Q 1 w)
    (fun X hX => (D.toRatData.iter_analytic 1 (hne X hX)).continuousAt) (dist_mem_uniformity hω)
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.mem_uniformity_dist.1 h3
  refine ⟨min δ₁ δ₂, by positivity, fun X hX w hw => ⟨It P Q 1 w, (coe_low (h2 (mem_thickening_iff.2 ⟨X, hX, ?_⟩))).symm, ?_⟩⟩
  · rw [dist_eq_norm]; exact hw.trans_le (min_le_left _ _)
  · have h5 := h4 (a := X) (b := w) (by rw [dist_comm, dist_eq_norm]; exact hw.trans_le (min_le_right _ _)) hX
    rw [← dist_eq_norm, dist_comm]; exact h5

theorem It_succ (D : Pcf P Q n) (hinv : ∀ x, ratMap P Q x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q)) {x : ℂ} (hx : x ∈ JJ P Q) (k : ℕ) :
    It P Q 1 (It P Q k x) = It P Q (k + 1) x := by
  change low (ratMap P Q (It P Q k x : Sph)) = low ((ratMap P Q)^[k + 1] (x : Sph))
  rw [← coe_It D hinv hx, iterate_succ_apply']

/-- **The scales of the Julia set** -/
theorem Pcf.scales (D : Pcf P Q n) (hinv : ∀ x, ratMap P Q x ∈ frontier (ratBasin P Q) ↔ x ∈ frontier (ratBasin P Q))
    (hloc : ∀ η > 0, ∃ σ > 0, ∀ x ∈ JJ P Q, ∀ y ∈ JJ P Q, dist x y < σ → ∃ E ⊆ JJ P Q, IsPreconnected E ∧ y ∈ E ∧ x ∈ E ∧ E ⊆ ball y η)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ r : ℂ → ℕ → ℝ, (∀ x ∈ JJ P Q, ∀ k, 0 < r x k) ∧
      -- points which are joined by a set with a small image
      (∃ C > 0, ∃ ε₁ > 0, ∀ k, ∀ S ⊆ JJ P Q, IsPreconnected S → ∀ x ∈ S, (∀ y ∈ S, dist (It P Q k y) (It P Q k x) < ε₁) → ∀ b ∈ S, dist x b ≤ C * r x k) ∧
      -- near points are joined by a set with a small image
      (∃ c > 0, ∀ k, ∀ x ∈ JJ P Q, ∀ a ∈ JJ P Q, dist x a < c * r x k → ∃ S ⊆ JJ P Q, IsPreconnected S ∧ x ∈ S ∧ a ∈ S ∧
        ∀ y ∈ S, ∀ y' ∈ S, dist (It P Q k y) (It P Q k y') < 2 * ε') ∧
      (∃ l > 0, ∀ x ∈ JJ P Q, ∀ k, l * r x k ≤ r x (k + 1)) ∧
      (∃ m, ∀ x ∈ JJ P Q, ∀ k, 2 * r x (k + m) ≤ r x k) ∧
      ∃ r₀ > 0, ∀ x ∈ JJ P Q, r₀ ≤ r x 0 := by
  obtain ⟨T, hT, hG, hL⟩ := exists_locs D hinv hloc hε'
  have hL' : ∀ k x, ∃ τ, ∃ H u, x ∈ JJ P Q → τ ∈ T ∧ Loc P Q k x τ H u := fun k x => by
    by_cases hx : x ∈ JJ P Q
    · obtain ⟨τ, h1, H, u, h2⟩ := hL k x hx; exact ⟨τ, H, u, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, 0, 0, 0), id, 0, fun h => absurd h hx⟩
  choose τ H u hLL using hL'
  have hτ : ∀ k x, x ∈ JJ P Q → τ k x ∈ T := fun k x hx => (hLL k x hx).1
  have L : ∀ k x, x ∈ JJ P Q → Loc P Q k x (τ k x) (H k x) (u k x) := fun k x hx => (hLL k x hx).2
  have hKK : 0 < KK ^ 4 := by have := KK_ge; positivity
  obtain ⟨ε₁, hε₁, hε₁T⟩ : ∃ ε₁ > 0, ∀ τ ∈ T, ε₁ ≤ τ.2.1 * (1 / 4) ^ τ.2.2.1 := by
    obtain ⟨s, hs, h⟩ := exists_small (p := fun (τ : ℂ × ℝ × ℕ × ℝ) s => s ≤ τ.2.1 * (1 / 4) ^ τ.2.2.1) hT
      (fun τ hτ => ⟨τ.2.1 * (1 / 4) ^ τ.2.2.1, by have := (hG τ hτ).hε; positivity, fun s _ h => h⟩)
    exact ⟨s, hs, h s hs le_rfl⟩
  -- the value of the iterate
  have hit : ∀ k x (hx : x ∈ JJ P Q), It P Q k x = (τ k x).1 + (τ k x).2.1 * (u k x) ^ (τ k x).2.2.1 := fun k x hx => by
    unfold It; rw [(L k x hx).it_eq (hG _ (hτ k x hx)), low_coe]
  have hcap : ∀ k x (hx : x ∈ JJ P Q) (A : Set ℂ), IsPreconnected A → x ∈ A →
      (∀ y ∈ A, ∃ w : ℂ, (ratMap P Q)^[k] (y : Sph) = w ∧ ‖w - It P Q k x‖ < ε₁) → A ⊆ H k x '' ball 0 (1 / 2) := by
    intro k x hx A hA hxA h
    refine (L k x hx).capture (hG _ (hτ k x hx)) D.toRatData hA hxA fun y hy => ?_
    obtain ⟨w, h1, h2⟩ := h y hy
    rw [hit k x hx] at h2
    exact ⟨w, h1, h2.trans_le (hε₁T _ (hτ k x hx))⟩
  have hu4 : ∀ k x (hx : x ∈ JJ P Q), ‖u k x‖ ≤ 1 / 4 := fun k x hx => (L k x hx).u_le (hG _ (hτ k x hx))
  have hup : ∀ k x (hx : x ∈ JJ P Q) (v : ℂ), ‖v‖ ≤ 1 / 2 → ‖H k x v - x‖ ≤ KK ^ 4 * ‖deriv (H k x) (u k x)‖ * ‖v - u k x‖ := fun k x hx v hv =>
    (L k x hx).up (hG _ (hτ k x hx)) D.toRatData hv
  have hcov : ∀ k x (hx : x ∈ JJ P Q) {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 4 → ∀ a, 800 * ‖a - x‖ < ρ * ‖deriv (H k x) (u k x)‖ → ∃ w, ‖w - u k x‖ < ρ ∧ H k x w = a :=
    fun k x hx ρ h1 h2 a ha => (L k x hx).cov (hG _ (hτ k x hx)) h1 h2 ha
  have hpos : ∀ k x (hx : x ∈ JJ P Q), 0 < ‖deriv (H k x) (u k x)‖ := fun k x hx => (L k x hx).pos (hG _ (hτ k x hx)) D.toRatData
  -- a point at a given distance
  have hpt : ∀ (x : ℂ) {t : ℝ}, 0 < t → ‖(x + t : ℂ) - x‖ = t := fun x t ht => by rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg ht.le]
  refine ⟨fun x k => ‖deriv (H k x) (u k x)‖, fun x hx k => hpos k x hx, ⟨KK ^ 4, hKK, ε₁, hε₁, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k S hSJ hS x hxS h b hb
    obtain ⟨v, hv, rfl⟩ := hcap k x (hSJ hxS) S hS hxS (fun y hy => ⟨It P Q k y, coe_It D hinv (hSJ hy) k, by rw [← dist_eq_norm]; exact h y hy⟩) hb
    have hv' := (mem_ball_zero_iff.1 hv).le
    have h1 := hup k x (hSJ hxS) v hv'
    rw [dist_comm, dist_eq_norm]
    refine h1.trans (mul_le_of_le_one_right (mul_nonneg hKK.le (norm_nonneg _)) ?_)
    linarith [norm_sub_le v (u k x), hu4 k x (hSJ hxS)]
  · obtain ⟨s, hs, hsT⟩ := exists_small (p := fun (τ : ℂ × ℝ × ℕ × ℝ) s => ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖v - u‖ < s →
      ‖(τ.1 + τ.2.1 * v ^ τ.2.2.1) - (τ.1 + τ.2.1 * u ^ τ.2.2.1)‖ < τ.2.2.2 / 2) hT (fun τ hτ => pow_uniform _ _ _ (half_pos (hG τ hτ).hσ))
    set ρ := min s (1 / 4) with hρ
    have hρ0 : 0 < ρ := by positivity
    refine ⟨ρ / 800, by positivity, fun k x hx a ha h => ?_⟩
    have Gd := hG _ (hτ k x hx)
    have B := (L k x hx).b
    obtain ⟨w, hw, hwa⟩ := hcov k x hx hρ0 (min_le_right _ _) a (by rw [dist_comm, dist_eq_norm] at h; linarith)
    have hw1 : ‖w‖ ≤ 1 / 2 := by
      have h1 := norm_le_norm_add_norm_sub' w (u k x)
      linarith [hu4 k x hx, min_le_right s (1 / 4)]
    have h2 := hsT ρ hρ0 (min_le_left _ _) _ (hτ k x hx) (u k x) w (by linarith [hu4 k x hx]) (by linarith) hw
    have h3 : ‖((τ k x).2.1 : ℂ) * (u k x) ^ (τ k x).2.2.1‖ < (τ k x).2.2.2 / 2 := by
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg Gd.hε.le]; exact (L k x hx).hu
    have hia : (ratMap P Q)^[k] (a : Sph) = (((τ k x).1 + (τ k x).2.1 * w ^ (τ k x).2.2.1 : ℂ) : Sph) := by
      rw [← hwa]; exact B.e w (mem_ball_zero_iff.2 (by linarith))
    have hia' : It P Q k a = (τ k x).1 + (τ k x).2.1 * w ^ (τ k x).2.2.1 := by unfold It; rw [hia, low_coe]
    obtain ⟨E, hEJ, hEc, hyE, hxE, hE1, hE2⟩ := Gd.conn _ (It_mem D hinv hx k) (by
      rw [hit k x hx, dist_eq_norm, add_sub_cancel_left]; linarith [Gd.hσ])
    obtain ⟨E', hEJ', hEc', hyE', haE, hE1', hE2'⟩ := Gd.conn _ (It_mem D hinv ha k) (by
      rw [hia', dist_eq_norm]
      calc _ = ‖((τ k x).1 + (τ k x).2.1 * w ^ (τ k x).2.2.1 - ((τ k x).1 + (τ k x).2.1 * (u k x) ^ (τ k x).2.2.1) : ℂ) + (τ k x).2.1 * (u k x) ^ (τ k x).2.2.1‖ := by
            congr 1; ring
        _ < _ := (norm_add_le _ _).trans_lt (by linarith))
    have hFc : IsPreconnected (E ∪ E') := hEc.union _ hyE hyE' hEc'
    have hε0 : ((τ k x).2.1 : ℂ) ≠ 0 := by exact_mod_cast Gd.hε.ne'
    set g : ℂ → ℂ := fun X => (X - (τ k x).1) / (τ k x).2.1 with hg
    have hgi : ∀ t, g ((τ k x).1 + (τ k x).2.1 * t) = t := fun t => by rw [hg]; simp only; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε0]
    have hgi' : ∀ X, (τ k x).1 + (τ k x).2.1 * g X = X := fun X => by rw [hg]; simp only; rw [mul_div_cancel₀ _ hε0]; ring
    have hF₀ : IsPreconnected (g '' (E ∪ E')) := hFc.image _ (by rw [hg]; fun_prop)
    have hV := root_connected Gd.he hF₀ ⟨_, Or.inl hyE, by rw [hg]; simp⟩
    have hVs : ∀ v : ℂ, v ^ (τ k x).2.2.1 ∈ g '' (E ∪ E') → ‖v‖ < 1 / 2 ∧ (τ k x).1 + (τ k x).2.1 * v ^ (τ k x).2.2.1 ∈ E ∪ E' := by
      rintro v ⟨X, hX, hXv⟩
      rw [← hXv, hgi']
      refine ⟨?_, hX⟩
      have h4 : X ∈ ball (τ k x).1 ((τ k x).2.1 * (1 / 2) ^ (τ k x).2.2.1) := hX.elim (fun h => hE2 h) fun h => hE2' h
      rw [← hgi' X, hXv, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg Gd.hε.le] at h4
      exact lt_of_pow_lt_pow_left₀ _ (by norm_num) (lt_of_mul_lt_mul_left h4 Gd.hε.le)
    have hval : ∀ v : ℂ, v ^ (τ k x).2.2.1 ∈ g '' (E ∪ E') → (ratMap P Q)^[k] (H k x v : Sph) = (((τ k x).1 + (τ k x).2.1 * v ^ (τ k x).2.2.1 : ℂ) : Sph) :=
      fun v hv => B.e v (mem_ball_zero_iff.2 (by linarith [(hVs v hv).1]))
    refine ⟨H k x '' {v | v ^ (τ k x).2.2.1 ∈ g '' (E ∪ E')}, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      refine (JJ_iter hinv k _).1 ?_
      rw [hval v hv]
      exact (hVs v hv).2.elim (fun h => hEJ h) fun h => hEJ' h
    · exact hV.image _ (B.d.continuousOn.mono fun v hv => mem_ball_zero_iff.2 (by linarith [(hVs v hv).1]))
    · refine ⟨u k x, ?_, (L k x hx).hx⟩
      rw [mem_ofPred_eq, ← hgi ((u k x) ^ _), ← hit k x hx]; exact mem_image_of_mem _ (Or.inl hxE)
    · refine ⟨w, ?_, hwa⟩
      rw [mem_ofPred_eq, ← hgi (w ^ _), ← hia']; exact mem_image_of_mem _ (Or.inr haE)
    · have h5 : ∀ v : ℂ, v ^ (τ k x).2.2.1 ∈ g '' (E ∪ E') → dist (It P Q k (H k x v)) (τ k x).1 < ε' := by
        intro v hv
        unfold It; rw [hval v hv, low_coe]
        exact (hVs v hv).2.elim (fun h => hE1 h) fun h => hE1' h
      rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
      linarith [dist_triangle_right (It P Q k (H k x v)) (It P Q k (H k x v')) (τ k x).1, h5 v hv, h5 v' hv']
  · obtain ⟨δ, hδ, hnear⟩ := D.near hinv hε₁
    obtain ⟨s, hs, hsT⟩ := exists_small (p := fun (τ : ℂ × ℝ × ℕ × ℝ) s => ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖v - u‖ < s →
      ‖(τ.1 + τ.2.1 * v ^ τ.2.2.1) - (τ.1 + τ.2.1 * u ^ τ.2.2.1)‖ < δ) hT (fun τ hτ => pow_uniform _ _ _ hδ)
    set ρ := min s (1 / 4) with hρ
    have hρ0 : 0 < ρ := by positivity
    refine ⟨ρ / 1600 / KK ^ 4, by positivity, fun x hx k => ?_⟩
    have B := (L k x hx).b
    have hub := hu4 k x hx
    have hb1 : ∀ v ∈ ball (u k x) ρ, ‖v‖ < 1 := fun v hv => by
      rw [mem_ball, dist_eq_norm] at hv
      linarith [norm_le_norm_add_norm_sub' v (u k x), min_le_right s (1 / 4)]
    have h1 := hcap (k + 1) x hx (H k x '' ball (u k x) ρ) ((convex_ball _ _).isPreconnected.image _ (B.d.continuousOn.mono fun v hv => mem_ball_zero_iff.2 (hb1 v hv)))
      ⟨u k x, mem_ball_self hρ0, (L k x hx).hx⟩ (by
        rintro _ ⟨v, hv, rfl⟩
        have h2 := hsT ρ hρ0 (min_le_left _ _) _ (hτ k x hx) (u k x) v (by linarith) (hb1 v hv).le (by rw [← dist_eq_norm]; exact hv)
        rw [← hit k x hx] at h2
        obtain ⟨w', h3, h4⟩ := hnear _ (It_mem D hinv hx k) _ h2
        rw [It_succ D hinv hx] at h4
        exact ⟨w', by rw [iterate_succ_apply', B.e v (mem_ball_zero_iff.2 (hb1 v hv)), h3], h4⟩)
    have hr := hpos k x hx
    have ht : 0 < ρ * ‖deriv (H k x) (u k x)‖ / 1600 := by positivity
    obtain ⟨w, hw, hw'⟩ := hcov k x hx hρ0 (min_le_right _ _) (x + (ρ * ‖deriv (H k x) (u k x)‖ / 1600 : ℝ)) (by rw [hpt x ht]; linarith)
    obtain ⟨v, hv, hv'⟩ := h1 ⟨w, by rw [mem_ball, dist_eq_norm]; exact hw, rfl⟩
    have h5 := hup (k + 1) x hx v (mem_ball_zero_iff.1 hv).le
    rw [hv', hw', hpt x ht] at h5
    have h6 : ‖v - u (k + 1) x‖ ≤ 1 := by linarith [norm_sub_le v (u (k + 1) x), hu4 (k + 1) x hx, mem_ball_zero_iff.1 hv]
    have h7 : ρ * ‖deriv (H k x) (u k x)‖ / 1600 ≤ KK ^ 4 * ‖deriv (H (k + 1) x) (u (k + 1) x)‖ :=
      h5.trans (mul_le_of_le_one_right (mul_nonneg hKK.le (norm_nonneg _)) h6)
    beta_reduce
    calc ρ / 1600 / KK ^ 4 * ‖deriv (H k x) (u k x)‖ = (ρ * ‖deriv (H k x) (u k x)‖ / 1600) / KK ^ 4 := by ring
      _ ≤ _ := (div_le_iff₀' hKK).2 h7
  · -- the constants
    set s₀ : ℝ := 1 / (12800 * KK ^ 4) with hs₀
    have hs₀0 : 0 < s₀ := by positivity
    obtain ⟨ω, hω, hωT⟩ := exists_small (p := fun (τ : ℂ × ℝ × ℕ × ℝ) s => ∀ (K : Set ℂ) (u : ℂ), IsPreconnected K → u ∈ K →
        (∀ v ∈ K, ‖(τ.1 + τ.2.1 * v ^ τ.2.2.1) - (τ.1 + τ.2.1 * u ^ τ.2.2.1)‖ < s) → ∀ v ∈ K, ‖v - u‖ < s₀) hT (fun τ hτ => by
      obtain ⟨ω, hω, h⟩ := root_near (hG τ hτ).he hs₀0
      have hε := (hG τ hτ).hε
      refine ⟨τ.2.1 * ω, by positivity, fun s _ hs K u hK hu h1 => h K u hK hu fun v hv => ?_⟩
      have h2 := (h1 v hv).trans_le hs
      rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hε.le] at h2
      exact lt_of_mul_lt_mul_left h2 hε.le)
    set ω' := min ω ε₁ with hω'
    have hω'0 : 0 < ω' := by positivity
    obtain ⟨m, hm⟩ := ((eventually_all_finite hT).2 fun τ hτ => D.uniform_shrink hinv (hG τ hτ).hy τ.2.1 (hG τ hτ).he hω'0).exists
    refine ⟨m, fun x hx k => ?_⟩
    have B := (L k x hx).b
    have B' := (L (k + m) x hx).b
    have Gd := hG _ (hτ (k + m) x hx)
    set H' := H (k + m) x with hH'
    set u' := u (k + m) x with hu'
    have hb1 : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → v ∈ ball (0 : ℂ) 1 := fun v hv => mem_ball_zero_iff.2 (by linarith)
    -- the image under the iterate is a branch
    have hfin : ∀ s ∈ ball (0 : ℂ) 1, (ratMap P Q)^[k] (H' s : Sph) ≠ ∞ := fun s hs h => by
      have h1 := B'.e s hs
      rw [add_comm k m, iterate_add_apply, h, ratMap_iter_infty] at h1
      exact coe_ne_infty _ h1.symm
    have hBr : Branch P Q (τ (k + m) x).1 (τ (k + m) x).2.1 (τ (k + m) x).2.2.1 m fun s => It P Q k (H' s) := by
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · exact (DifferentiableAt.comp (g := fun w : ℂ => low ((ratMap P Q)^[k] (w : Sph))) s (D.toRatData.iter_analytic k (hfin s hs)).differentiableAt
          (B'.d.differentiableAt (isOpen_ball.mem_nhds hs))).differentiableWithinAt
      · beta_reduce; unfold It; rw [coe_low (hfin s hs), ← iterate_add_apply, add_comm m k]; exact B'.e s hs
    have hu'4 : ‖u'‖ ≤ 1 / 4 := hu4 (k + m) x hx
    have hsm : ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → ‖It P Q k (H' s) - It P Q k x‖ < ω' := fun s hs => by
      have := hm _ (hτ (k + m) x hx) _ hBr s u' hs (by linarith)
      beta_reduce at this
      rwa [show H' u' = x from (L (k + m) x hx).hx] at this
    set A := H' '' ball 0 (1 / 2) with hA
    have hAc : IsPreconnected A := (convex_ball _ _).isPreconnected.image _ (B'.d.continuousOn.mono (ball_subset_ball (by norm_num)))
    have hxA : x ∈ A := ⟨u', mem_ball_zero_iff.2 (by linarith), (L (k + m) x hx).hx⟩
    have hAsub := hcap k x hx A hAc hxA (by
      rintro _ ⟨s, hs, rfl⟩
      have hs' := (mem_ball_zero_iff.1 hs).le
      exact ⟨It P Q k (H' s), (coe_low (hfin s (hb1 s hs'))).symm, (hsm s hs').trans_le (min_le_right _ _)⟩)
    -- the preimage in the disc
    set h := invFunOn (H k x) (ball (0 : ℂ) 1) with hh
    have hinvf : ∀ z ∈ ball (0 : ℂ) 1, h (H k x z) = z := fun z hz => (L k x hx).inj.leftInvOn_invFunOn hz
    have hAsub1 : A ⊆ H k x '' ball 0 1 := hAsub.trans (image_mono (ball_subset_ball (by norm_num)))
    have hKc : IsPreconnected (h '' A) := hAc.image _ ((inv_contOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected B.d (L k x hx).inj).mono hAsub1)
    have huK : u k x ∈ h '' A := ⟨x, hxA, by
      conv_lhs => rw [← (L k x hx).hx]
      exact hinvf _ (hb1 _ (by linarith [hu4 k x hx]))⟩
    have h2 := hωT ω' hω'0 (min_le_left _ _) _ (hτ k x hx) _ _ hKc huK (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hAsub1 ha
      rw [hinvf v hv, ← hit k x hx]
      obtain ⟨s, hs, hs'⟩ := ha
      have h3 : It P Q k (H k x v) = (τ k x).1 + (τ k x).2.1 * v ^ (τ k x).2.2.1 := by unfold It; rw [B.e v hv, low_coe]
      rw [← h3, ← hs']; exact hsm s (mem_ball_zero_iff.1 hs).le)
    have hr' := hpos (k + m) x hx
    have ht : 0 < ‖deriv H' u'‖ / 6400 := by positivity
    obtain ⟨w, hw, hw'⟩ := hcov (k + m) x hx (ρ := 1 / 4) (by norm_num) le_rfl (x + (‖deriv H' u'‖ / 6400 : ℝ)) (by rw [hpt x ht]; linarith)
    have hwA : H' w ∈ A := ⟨w, mem_ball_zero_iff.2 (by linarith [norm_le_norm_add_norm_sub' w u']), rfl⟩
    obtain ⟨v, hv, hv'⟩ := hAsub hwA
    have h4 : ‖v - u k x‖ < s₀ := h2 v ⟨_, hwA, (congrArg h hv').symm.trans (hinvf v (hb1 v (mem_ball_zero_iff.1 hv).le))⟩
    have h5 := hup k x hx v (mem_ball_zero_iff.1 hv).le
    rw [hv', show H' w = _ from hw', hpt x ht] at h5
    have h6 : KK ^ 4 * ‖deriv (H k x) (u k x)‖ * ‖v - u k x‖ ≤ KK ^ 4 * ‖deriv (H k x) (u k x)‖ * s₀ := by gcongr
    have h7 : KK ^ 4 * ‖deriv (H k x) (u k x)‖ * s₀ = ‖deriv (H k x) (u k x)‖ / 12800 := by
      have hK0 : KK ≠ 0 := by linarith [KK_ge]
      rw [hs₀]; field_simp
    beta_reduce
    linarith
  · refine ⟨ε₁ / (2 * KK ^ 4), by positivity, fun x hx => ?_⟩
    have Gd := hG _ (hτ 0 x hx)
    have B := (L 0 x hx).b
    have hval : ∀ v ∈ ball (0 : ℂ) 1, H 0 x v = (τ 0 x).1 + (τ 0 x).2.1 * v ^ (τ 0 x).2.2.1 := fun v hv => coe_injective (B.e v hv)
    have h0 := hup 0 x hx 0 (by simp)
    have h1 := hup 0 x hx (1 / 4) (by norm_num)
    have hr := hpos 0 x hx
    rw [hval 0 (by simp)] at h0
    rw [hval _ (mem_ball_zero_iff.2 (by norm_num))] at h1
    have hu := hu4 0 x hx
    have h2 : ‖(0 : ℂ) - u 0 x‖ ≤ 1 := by rw [zero_sub, norm_neg]; linarith
    have h3 : ‖(1 / 4 : ℂ) - u 0 x‖ ≤ 1 := by
      have := norm_sub_le (1 / 4 : ℂ) (u 0 x)
      have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      linarith
    have hM : 0 ≤ KK ^ 4 * ‖deriv (H 0 x) (u 0 x)‖ := by positivity
    have h4 : (τ 0 x).2.1 * (1 / 4) ^ (τ 0 x).2.2.1 ≤ 2 * (KK ^ 4 * ‖deriv (H 0 x) (u 0 x)‖) := by
      have h5 : ‖((τ 0 x).2.1 : ℂ) * (1 / 4) ^ (τ 0 x).2.2.1‖ = (τ 0 x).2.1 * (1 / 4) ^ (τ 0 x).2.2.1 := by
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg Gd.hε.le]; norm_num
      rw [← h5]
      have h6 : ((τ 0 x).2.1 : ℂ) * (1 / 4) ^ (τ 0 x).2.2.1 = ((τ 0 x).1 + (τ 0 x).2.1 * (1 / 4) ^ (τ 0 x).2.2.1 - x) - ((τ 0 x).1 + (τ 0 x).2.1 * 0 ^ (τ 0 x).2.2.1 - x) := by
        rw [zero_pow Gd.he.ne']; ring
      rw [h6]
      refine (norm_sub_le _ _).trans ?_
      have h7 := h0.trans (mul_le_of_le_one_right hM h2)
      have h8 := h1.trans (mul_le_of_le_one_right hM h3)
      linarith
    have h5 := (hε₁T _ (hτ 0 x hx)).trans h4
    rw [div_le_iff₀ (by positivity)]
    linarith

end Gasket
