import Gasket.Main
import Gasket.Flip
import Gasket.FlipFormulas
import Gasket.Reflect
import Gasket.ArcPieces

/-!
# Example 6.6 for the maps `R_{λ,n,n}` with `n` even and `λ < 0`
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology GasketSystem
open OnePoint hiding some

/-- the word `l l ⋯ l` -/
theorem pre_const {A : Type*} (l : A) (k : ℕ) : pre (fun _ => l) k = List.replicate k l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, ← ih]; rfl

/-- the pieces `J_{l^k l'}` shrink to the point with the address `l l l ⋯` -/
theorem shrink_const {J : Type*} [TopologicalSpace J] [T2Space J] [CompactSpace J] {N n m : ℕ} {S : GasketSystem J N n m}
    (hS : Shrinks S) (l l' : ZMod N) :
    ∃ x₀, (∀ k, x₀ ∈ range (S.G (List.replicate k l))) ∧ ∀ U ∈ 𝓝 x₀, ∀ᶠ k in atTop, S.P l l' k ⊆ U := by
  obtain ⟨x₀, h0⟩ := exists_point hS fun _ => l
  have h1 : ∀ k, x₀ ∈ range (S.G (List.replicate k l)) := fun k => pre_const l k ▸ h0 k
  refine ⟨x₀, h1, fun U hU => ?_⟩
  obtain ⟨k, hk⟩ := hS.shrink x₀ U hU
  filter_upwards [eventually_ge_atTop k] with k' hk'
  refine Subset.trans ?_ (hk _ List.length_replicate (h1 k))
  rintro _ ⟨y, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
  beta_reduce
  rw [S.G_rep_add]; exact ⟨_, rfl⟩

/-- If the critical values take only two values and `N ≥ 4`, two letters have pieces without critical values. -/
theorem two_letters {J : Type*} {N n m : ℕ} {S : GasketSystem J N n m} (hN : 4 ≤ N)
    (h2 : ∀ a, S.v a = S.v 0 ∨ S.v a = S.v 1) : ∃ l l', l ≠ l' ∧ S.NoCV l ∧ S.NoCV l' := by
  have := S.neZero
  obtain ⟨p, hp⟩ := S.cover (S.v 0)
  obtain ⟨q, hq⟩ := S.cover (S.v 1)
  have key : ∀ l, l ≠ p → l ≠ q → S.NoCV l := by
    intro l h1 h3 a ha
    change S.v a ∈ _ at ha
    rcases h2 a with e | e
    · rw [e] at ha; exact v_orbit 0 0 (S.inter_crit h1 ha ⟨_, hp⟩)
    · rw [e] at ha; exact v_orbit 1 0 (S.inter_crit h3 ha ⟨_, hq⟩)
  have hc : 1 < (Finset.univ \ {p, q} : Finset (ZMod N)).card := by
    have h3 := Finset.le_card_sdiff ({p, q} : Finset (ZMod N)) Finset.univ
    have h4 : ({p, q} : Finset (ZMod N)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, ZMod.card] at h3; omega
  obtain ⟨l, hl, l', hl', hne⟩ := Finset.one_lt_card.1 hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hl hl'
  exact ⟨l, l', hne, key l hl.1 hl.2, key l' hl'.1 hl'.2⟩

section

variable {n : ℕ} {a : ℝ}

/-- the parameter `λ = -aⁿ` -/
noncomputable def lamA (a : ℝ) (n : ℕ) : ℂ := (-(a ^ n : ℝ) : ℂ)

theorem lamA_ne (ha : 0 < a) : lamA a n ≠ 0 := by
  rw [lamA, neg_ne_zero, ofReal_ne_zero]; positivity

theorem lamA_conj : conj (lamA a n) = lamA a n := by rw [lamA, map_neg, conj_ofReal]

theorem neg_pow_one (n : ℕ) : (-1 : ℂ) ^ (n + n) = 1 := (Even.add_self n).neg_one_pow

theorem norm_neg_one' : ‖(-1 : ℂ)‖ = 1 := by simp

/-- `R(a / z̄) = -conj(R(z))` on the sphere -/
theorem Rhat_inversion (hn : 2 ≤ n) (he : Even n) (ha : 0 < a) (x : Sph) :
    Rhat (lamA a n) n n (inversion a ha x) = refl (-1) norm_neg_one' (Rhat (lamA a n) n n x) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  change Rhat (lamA a n) n n (invFun a x) = _
  induction x using OnePoint.rec with
  | infty => rw [invFun_infty, Rhat_zero, Rhat_infty, refl_infty]
  | coe z =>
    by_cases hz : z = 0
    · subst hz; rw [invFun_zero, Rhat_zero, Rhat_infty, refl_infty]
    · have hz' : conj z ≠ 0 := by simpa using hz
      rw [invFun_coe _ hz, Rhat_coe (div_ne_zero ha' hz'), Rhat_coe hz, refl_coe, lamA, R_iota he ha hz, neg_one_mul]

variable {lam : ℂ} (hL : lam = lamA a n) (hlam : lam ≠ 0) (hn : 2 ≤ n) (he : Even n) (ha : 0 < a) [NeZero (n + n)] (I : Input lam n n)

include hL he ha in
/-- The data of Example 6.6 exist for `R_{λ,n,n}`, `λ = -aⁿ`, `n` even. -/
theorem flipData (hcont : ∀ j, ContinuousOn (I.g j) (Julia lam n n))
    (Z : I.Shrink hlam hn (by omega)) :
    ∃ l l' σ, FlipData (S := I.sys hlam hn (by omega)) l l' σ := by
  have hconj : conj lam = lam := by rw [hL, lamA_conj]
  have hinv : ∀ x, Rhat lam n n (inversion a ha x) = refl (-1) norm_neg_one' (Rhat lam n n x) := by
    rw [hL]; exact Rhat_inversion hn he ha
  have hn1 : 1 ≤ n := by omega
  set A := I.toAngleData hlam hn hn1 with hA
  set S := I.sys hlam hn hn1 with hS
  have hg : ∀ j, Continuous (S.g j) := I.sys_g_continuous hlam hn hn1 hcont
  have hR : Continuous S.R := Continuous.subtype_mk ((Rhat_continuous hlam hn1 hn1).comp continuous_subtype_val) _
  have hShr : Shrinks S := ⟨hg, hR, Z⟩
  have hNval : ∀ x : Julia lam n n, ((S.R x : Julia lam n n) : Sph) = Rhat lam n n x := fun _ => rfl
  -- the critical points and values
  have hcz : ∀ j, ∃ z ∈ Crit lam n n, ((S.c j : Julia lam n n) : Sph) = (z : Sph) := fun j => (I.sys_crit hlam hn hn1 _).1 ⟨j, rfl⟩
  have hc0 : ∀ {z}, z ∈ Crit lam n n → z ≠ 0 := fun hz => crit_ne_zero hlam hn1 hn1 hz
  -- `σ(z) = -z̄`
  have hbσ := refl_mem_basin (lam := lam) (n := n) (m := n) hconj norm_neg_one' (neg_pow_one n)
  let σ : Julia lam n n → Julia lam n n := fun x => ⟨refl (-1) norm_neg_one' x, (homeo_Julia hbσ _).2 x.2⟩
  -- `ι(z) = a / z̄`
  have hbι : ∀ x, inversion a ha x ∈ basin lam n n ↔ x ∈ basin lam n n := fun x => by
    rw [← R_mem_basin, hinv, hbσ, R_mem_basin]
  let ι : Julia lam n n → Julia lam n n := fun x => ⟨inversion a ha x, (homeo_Julia hbι _).2 x.2⟩
  have hιc : Continuous ι := Continuous.subtype_mk ((inversion a ha).continuous.comp continuous_subtype_val) _
  have hιι : ∀ x, ι (ι x) = x := fun x => Subtype.ext (invFun_invFun ha _)
  have hιR : ∀ x, S.R (ι x) = σ (S.R x) := fun x => Subtype.ext (hinv _)
  have hιfix : ∀ j, ι (S.c j) = S.c j := by
    intro j
    obtain ⟨z, hz, h⟩ := hcz j
    apply Subtype.ext
    change invFun a ((S.c j : Julia lam n n) : Sph) = _
    rw [h, invFun_coe _ (hc0 hz)]
    exact congrArg _ (iota_crit hn1 ha (by rw [hL] at hz; exact hz))
  have hιτ : ∀ x, x ∈ S.τ → ι x ∈ S.β := by
    intro x hx
    rw [I.sys_τ hlam hn hn1] at hx
    rw [I.sys_β hlam hn hn1]
    have h := homeo_component hbι (a := ((0 : ℂ) : Sph)) zero_mem_basin (x : Sph)
    have e : inversion a ha ((0 : ℂ) : Sph) = ∞ := invFun_zero _
    rw [e] at h
    exact h.2 hx
  -- only two critical values
  have hval : ∀ a, S.v a = S.v 0 ∨ S.v a = S.v 1 := by
    have hneg : ∀ j, ((S.v (j + 1 + 1) : Julia lam n n) : Sph) = S.v j := by
      intro j
      have hstep : ∀ j, ∃ z ∈ Crit lam n n, ((S.c j : Julia lam n n) : Sph) = (z : Sph) ∧
          ((S.c (j + 1) : Julia lam n n) : Sph) = ((omega (n + n) * z : ℂ) : Sph) := by
        intro j
        refine ⟨I.γ (I.θ₀ + ang (n + n) j), (I.crit_eq hn).2 ⟨j, rfl⟩, rfl, ?_⟩
        change ((I.γ (I.θ₀ + ang (n + n) (j + 1)) : ℂ) : Sph) = _
        rw [ang_add, AngleData.ang_one, ← add_assoc, I.rays.rot_γ]
      obtain ⟨z, hz, h1, h2⟩ := hstep j
      obtain ⟨z', hz', h3, h4⟩ := hstep (j + 1)
      have hz2 : z' = omega (n + n) * z := coe_injective (h3.symm.trans h2)
      change Rhat lam n n (S.c (j + 1 + 1)) = Rhat lam n n (S.c j)
      rw [h1, h4, hz2]
      have w0 := omega_ne_zero (n + n)
      rw [Rhat_coe (mul_ne_zero w0 (mul_ne_zero w0 (hc0 hz))), Rhat_coe (hc0 hz), crit_value_neg hn1, crit_value_neg hn1, neg_neg]
    have hk : ∀ k : ℕ, S.v (k : ZMod (n + n)) = S.v 0 ∨ S.v (k : ZMod (n + n)) = S.v 1 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => left; rw [Nat.cast_zero]
        | 1 => right; rw [Nat.cast_one]
        | k + 2 =>
          have e : ((k + 2 : ℕ) : ZMod (n + n)) = (k : ZMod (n + n)) + 1 + 1 := by push_cast; ring
          rw [e, Subtype.ext (hneg _)]; exact ih k (by omega)
    intro a
    have := hk a.val
    rwa [ZMod.natCast_zmod_val] at this
  obtain ⟨l, l', hll, hl, hl'⟩ := two_letters (S := S) (by omega) hval
  refine ⟨l, l', σ, ?_⟩
  exact {
    hg := hg
    hR := hR
    hσc := Continuous.subtype_mk ((refl (-1) norm_neg_one').continuous.comp continuous_subtype_val) _
    hσ := fun x => Subtype.ext (refl_refl _ _ _)
    hσv := fun b => by
      rw [← hιR, hιfix]
    hll := hll
    hl := hl
    hl' := hl'
    hshr := shrink_const hShr l l'
    hswap := fun y hy => by
      -- the path `ι(e_{l'})`
      have hx : S.g l' y ∈ range (A.g l') ∩ range A.δ := ⟨⟨y, rfl⟩, hy⟩
      rw [A.arc_τ] at hx
      obtain ⟨s, hs, h⟩ := hx
      have hδc : Continuous A.δ := Continuous.subtype_mk (continuous_coe.comp I.rays.cont_δ) _
      have hN0 : (0 : ℝ) < 1 / (n + n : ℕ) := one_div_pos.2 (Nat.cast_pos.2 (by omega))
      have hp := piece_of_path (S := S) hg (f := fun s : ℝ => ι (A.δ (A.t₀ - ang (n + n) l' - (s : UnitAddCircle)))) hN0
        ((hιc.comp (hδc.comp (continuous_const.sub (AddCircle.continuous_mk' 1)))).continuousOn)
        (fun s hs => by
          rintro ⟨i, hi⟩
          apply A.arc_δ_not_crit (j := l') hs
          have h1 := congrArg ι hi
          rw [hιfix, hιι] at h1
          exact ⟨i, h1⟩)
        (j := l') (Or.inl ⟨by beta_reduce; rw [A.δ_start]; exact hιfix l', by beta_reduce; rw [A.δ_end]; exact hιfix (l' + 1)⟩)
        s hs
      beta_reduce at hp h
      rw [h] at hp
      obtain ⟨w, hw⟩ := hp
      have h2 : w = σ y := by rw [← S.R_g l' w, hw, hιR, S.R_g]
      rw [← h2, hw]; exact hιτ _ hy
    hinf := fun i => A.edge_infinite i }

include hL he ha in
/-- **Example 6.6** for `R_{λ,n,n}` with `n` even and `λ = -aⁿ < 0` (given `I`, i.e. (G), the continuity of the inverse branches and
Proposition 5.6): uncountably many homeomorphisms of `J` onto itself do not map every curve `β`, `∂U_w` onto such a curve. -/
theorem example_6_6_main (hcont : ∀ j, ContinuousOn (I.g j) (Julia lam n n)) (Z : I.Shrink hlam hn (by omega)) :
    ¬ {h : Julia lam n n ≃ₜ Julia lam n n | ¬ ∀ E : Comp (n + n), ∃ E' : Comp (n + n),
      h '' (I.sys hlam hn (by omega)).bd E = (I.sys hlam hn (by omega)).bd E'}.Countable := by
  obtain ⟨l, l', σ, D⟩ := flipData hL hlam hn he ha I hcont Z
  exact uncountably_many D (by omega)

end

end Gasket
