import Gasket.RealMS

/-!
# Example 6.6 in blocks

`example_6_6_block4` is Block 4 in the proof of the example, and so on. Example 6.6, Block 7 is in `StepsMore.lean` and `StepsFinal.lean`.
-/

namespace Gasket
namespace BlocksFlip

open Complex ComplexConjugate Function Set Filter Topology GasketSystem
open OnePoint hiding some

section System
variable {J : Type*} {N n m : ℕ} {S : GasketSystem J N n m} [TopologicalSpace J] [T2Space J] [CompactSpace J]

/-- **Example 6.6, Block 2** (Extension by the identity): let `f` be a homeomorphism of `J` which fixes all critical values. Then `g_l ∘ f ∘ R` on `J_l` and the identity elsewhere is a
homeomorphism; if `J_l` contains no critical value, it fixes all critical values again -/
theorem example_6_6_block2 (hg : ∀ j, Continuous (S.g j)) (hR : Continuous S.R) (l : ZMod N) (f : J ≃ₜ J) (hf : ∀ a, f (S.R (S.c a)) = S.R (S.c a)) :
    ∃ F : J ≃ₜ J, (∀ y, F (S.g l y) = S.g l (f y)) ∧ (∀ i ≠ l, ∀ x ∈ range (S.g i), F x = x) ∧ (S.NoCV l → ∀ a, F (S.R (S.c a)) = S.R (S.c a)) := by
  have hf' : ∀ a, f.symm (S.R (S.c a)) = S.R (S.c a) := fun a => by rw [f.symm_apply_eq, hf]
  have inv : ∀ (f g : J → J), (∀ x, g (f x) = x) → ∀ x, S.lift l g (S.lift l f x) = x := by
    intro f g h x
    by_cases hx : x ∈ range (S.g l)
    · obtain ⟨y, rfl⟩ := hx; rw [S.lift_g, S.lift_g, h]
    · rw [S.lift_of_notMem hx, S.lift_of_notMem hx]
  exact ⟨{ toFun := S.lift l f, invFun := S.lift l f.symm, left_inv := inv _ _ f.symm_apply_apply, right_inv := inv _ _ f.apply_symm_apply
           continuous_toFun := S.lift_continuous hg hR f.continuous hf, continuous_invFun := S.lift_continuous hg hR f.symm.continuous hf' },
    fun y => S.lift_g l f y, fun i hi x hx => S.lift_of_mem_other hi hf hx, fun hl a => S.lift_fixes hl f a⟩

variable {l l' : ZMod N} {σ : J → J} (D : S.FlipData l l' σ)
include D

/-- **Example 6.6, Block 4** (A homeomorphism supported on one small piece): `f_k` is a homeomorphism, an involution, it is the identity outside `J_{l^k l'}`, and there `f_k(G_w(y)) = G_w(σ(y))` with `w = l^k l'` -/
theorem example_6_6_block4 (k : ℕ) : Continuous (S.fk l l' σ k) ∧ Involutive (S.fk l l' σ k) ∧ (∀ x ∉ S.P l l' k, S.fk l l' σ k x = x) ∧
    ∀ y, S.fk l l' σ k (S.G (List.replicate k l ++ [l']) y) = S.G (List.replicate k l ++ [l']) (σ y) :=
  ⟨(fk_props D k).1, (fk_props D k).2.1, fun _ h => fk_of_notMem h, fun y => by rw [S.G_append, S.G_append]; exact fk_apply k y⟩

omit [T2Space J] [CompactSpace J] in
/-- **Example 6.6, Block 5** (The pieces J_{w_k} are disjoint and shrink to a point): they are pairwise disjoint, and they shrink to a point which lies in none of them -/
theorem example_6_6_block5 : (∀ i k, i ≠ k → Disjoint (S.P l l' i) (S.P l l' k)) ∧ ∃ x₀, (∀ k, x₀ ∉ S.P l l' k) ∧ ∀ U ∈ 𝓝 x₀, ∀ᶠ k in atTop, S.P l l' k ⊆ U := by
  refine ⟨fun i k h => Set.disjoint_left.2 fun x h1 h2 => h (P_disjoint D h1 h2), ?_⟩
  obtain ⟨x₀, h0, h1⟩ := D.hshr
  exact ⟨x₀, notMem_P D h0, h1⟩

/-- **Example 6.6, Block 6** (Uncountably many homeomorphisms): for every `A ⊆ ℕ` there is a homeomorphism `f_A` which is `f_k` on `J_{l^k l'}` for `k ∈ A` and the identity elsewhere;
different sets give different maps -/
theorem example_6_6_block6 : ∃ f : Set ℕ → J ≃ₜ J, Injective f ∧ (∀ A, ∀ k ∈ A, ∀ x ∈ S.P l l' k, f A x = S.fk l l' σ k x) ∧ ∀ A x, (∀ k ∈ A, x ∉ S.P l l' k) → f A x = x :=
  ⟨homeoA D, fun _ _ h => fA_injective D (congrArg (fun h : J ≃ₜ J => (h : J → J)) h), fun _ _ hk _ hx => fA_of_mem D hk hx, fun _ _ h => fA_of_notMem h⟩

/-- **Example 6.6, Block 8** (Images of boundaries are not boundaries): for `k ∈ A` the image of `∂U_{l^k}` under `f_A` is not the boundary of a Fatou component -/
theorem example_6_6_block8 (hN : 4 ≤ N) {A : Set ℕ} {k : ℕ} (hk : k ∈ A) :
    ¬ ∃ E' : Comp N, homeoA D A '' S.bd (some (List.replicate k l)) = S.bd E' := by
  rintro ⟨E', hE'⟩
  change fA S l l' σ A '' _ = _ at hE'
  have := S.neZero
  obtain ⟨i, hil, hil'⟩ : ∃ i : ZMod N, i ≠ l ∧ i ≠ l' := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod N)) ⊆ {l, l'} := by
      intro i _
      by_cases hi : i = l
      · simp [hi]
      · simp [h i hi]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ, ZMod.card] at this; omega
  -- `f_A` is the identity on the edge `G_{l^k}(e_i)` up to finitely many points
  set Bad : Set J := range S.c ∪ range (fun a => S.R (S.c a)) with hBad
  have hBadfin : Bad.Finite := S.crit_finite.union (finite_range _)
  have hginj : ∀ j, Injective (S.g j) := fun j x y h => by rw [← S.R_g j x, h, S.R_g]
  have hfix : ∀ y, S.g i y ∉ Bad → fA S l l' σ A (S.G (List.replicate k l) (S.g i y))
      = S.G (List.replicate k l) (S.g i y) := by
    intro y hy
    apply fA_of_notMem
    rintro k' _ ⟨z, hz⟩
    rcases Nat.lt_trichotomy k' k with h | h | h
    · obtain ⟨d, rfl⟩ : ∃ d, k = k' + (d + 1) := ⟨k - k' - 1, by omega⟩
      beta_reduce at hz
      rw [S.G_rep_add] at hz
      have h1 := S.G_injective _ hz
      rw [List.replicate_succ, G_cons] at h1
      obtain ⟨a, ha⟩ := S.inter_crit D.hll.symm ⟨z, h1⟩ ⟨_, rfl⟩
      have h2 : S.R (S.c a) = S.G (List.replicate d l) (S.g i y) := by rw [ha, S.R_g]
      cases d with
      | zero => exact hy (Or.inr ⟨a, h2⟩)
      | succ d => exact D.hl a ⟨_, h2.symm⟩
    · subst h
      have h1 := S.G_injective _ hz
      exact hy (Or.inl (S.inter_crit hil' ⟨y, rfl⟩ ⟨z, h1⟩))
    · obtain ⟨d, rfl⟩ : ∃ d, k' = k + (d + 1) := ⟨k' - k - 1, by omega⟩
      beta_reduce at hz
      rw [S.G_rep_add] at hz
      have h1 := S.G_injective _ hz
      rw [List.replicate_succ, G_cons] at h1
      exact hy (Or.inl (S.inter_crit hil ⟨y, rfl⟩ ⟨_, h1⟩))
  have hEE : some (List.replicate k l) = E' := by
    by_contra hne
    apply (contacts_finite S hne).not_infinite
    have h1 : ({y | S.g i y ∈ S.τ} \ (S.g i ⁻¹' Bad)).Infinite :=
      (D.hinf i).sdiff (hBadfin.preimage (hginj i).injOn)
    refine (h1.image (f := fun y => S.G (List.replicate k l) (S.g i y))
      ((S.G_injective _).comp (hginj i)).injOn).mono ?_
    rintro _ ⟨y, ⟨hy, hyB⟩, rfl⟩
    refine ⟨⟨_, hy, rfl⟩, ?_⟩
    rw [← hE']
    exact ⟨_, ⟨_, hy, rfl⟩, hfix y hyB⟩
  -- but the edge `G_{l^k}(e_{l'})` is moved to `β`-type points
  subst hEE
  apply (D.hinf l')
  apply Finite.of_finite_image (f := fun y => S.g l' (σ y)) _ ((hginj l').comp D.hσ.injective).injOn
  refine S.crit_finite.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← S.contact]
  refine ⟨D.hswap y hy, ?_⟩
  have h1 : S.G (List.replicate k l) (S.g l' (σ y)) ∈ S.bd (some (List.replicate k l)) := by
    rw [← hE']
    refine ⟨_, ⟨_, hy, rfl⟩, ?_⟩
    rw [fA_of_mem D hk ⟨y, rfl⟩, fk_apply]
  obtain ⟨z, hz, hz'⟩ := h1
  have := S.G_injective _ hz'
  subst this; exact hz

omit D [TopologicalSpace J] [T2Space J] [CompactSpace J] in
/-- **Example 6.6, Block 8** (Images of boundaries are not boundaries) for `β`: flipping one piece `J_j`, where `j` is any letter, maps `β` onto a curve which is not the boundary of a Fatou component -/
theorem example_6_6_block8_beta {S : GasketSystem J N n m} (hN : 3 ≤ N) {σ : J → J} (hσ : Involutive σ) (hσv : ∀ a, σ (S.R (S.c a)) = S.R (S.c a)) (j : ZMod N)
    (h1 : ∀ y, S.g j y ∈ S.β → S.g j (σ y) ∈ S.τ) (h2 : ∀ i, {y | S.g i y ∈ S.β}.Infinite) : ¬ ∃ E : Comp N, S.lift j σ '' S.bd none = S.bd E := by
  rintro ⟨E, hE⟩
  have : Fact (1 < N) := ⟨by omega⟩
  have hginj : ∀ j, Injective (S.g j) := fun j x y h => by rw [← S.R_g j x, h, S.R_g]
  have hEE : (none : Comp N) = E := by
    by_contra hne
    apply (contacts_finite S hne).not_infinite
    refine ((h2 (j + 1)).image (f := S.g (j + 1)) (hginj _).injOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hy, ?_⟩
    rw [← hE]
    exact ⟨_, hy, S.lift_of_mem_other (by simp) hσv ⟨y, rfl⟩⟩
  subst hEE
  apply h2 j
  apply Finite.of_finite_image (f := fun y => S.g j (σ y)) _ ((hginj j).comp hσ.injective).injOn
  refine S.crit_finite.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← S.contact]
  refine ⟨?_, h1 y hy⟩
  change _ ∈ S.bd none
  rw [← hE]; exact ⟨_, hy, S.lift_g _ _ _⟩

end System

section Map
variable {n : ℕ} {a : ℝ}

/-- **Example 6.6, Block 1** (A symmetry which fixes the critical values): for even `n` and `λ = -aⁿ` we have `R(a/z̄) = -conj(R(z))`, the
inversion fixes every free critical point, and so `σ(z) = -z̄` fixes every critical value -/
theorem example_6_6_block1 (hn : 1 ≤ n) (he : Even n) (ha : 0 < a) : (∀ z : ℂ, z ≠ 0 → R (lamA a n) n n (a / conj z) = -conj (R (lamA a n) n n z)) ∧
    ∀ c ∈ Crit (lamA a n) n n, (a / conj c : ℂ) = c ∧ -conj (R (lamA a n) n n c) = R (lamA a n) n n c := by
  have h1 : ∀ z : ℂ, z ≠ 0 → R (lamA a n) n n (a / conj z) = -conj (R (lamA a n) n n z) := fun z hz => R_iota he ha hz
  refine ⟨h1, fun c hc => ?_⟩
  have h2 : (a / conj c : ℂ) = c := iota_crit hn ha hc
  have h0 : c ≠ 0 := crit_ne_zero (lamA_ne ha) hn hn hc
  exact ⟨h2, by rw [← h1 c h0, h2]⟩

/-- **Example 6.6, Block 3** (Two pieces without critical values): the free critical values are `v` and `-v`; and if there are at most two critical values and `N ≥ 4`, two pieces contain none of them -/
theorem example_6_6_block3_values (hn : 1 ≤ n) {lam c c' : ℂ} (hlam : lam ≠ 0) (hc : c ∈ Crit lam n n) (hc' : c' ∈ Crit lam n n) : R lam n n c' = R lam n n c ∨ R lam n n c' = -R lam n n c := by
  have e : (c' ^ n) ^ 2 = (c ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_two]; exact (show c' ^ (n + n) = _ from hc').trans (show c ^ (n + n) = _ from hc).symm
  rw [crit_value hn hn (crit_ne_zero hlam hn hn hc) hc, crit_value hn hn (crit_ne_zero hlam hn hn hc') hc']
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · left; rw [h]
  · right; rw [h]; ring

theorem example_6_6_block3 {J : Type*} {N n m : ℕ} {S : GasketSystem J N n m} (hN : 4 ≤ N) (h2 : ∀ a, S.v a = S.v 0 ∨ S.v a = S.v 1) : ∃ l l', l ≠ l' ∧ S.NoCV l ∧ S.NoCV l' :=
  two_letters hN h2

variable {lam : ℂ} (hL : lam = lamA a n) (hlam : lam ≠ 0) (hn : 2 ≤ n) (he : Even n) (ha : 0 < a) [NeZero (n + n)] (I : Input lam n n)

include hL he ha in
/-- **Example 6.6, Blocks 1, 3 and 7** for the map itself (the proof is the one of `flipData`, the statement keeps the formula for `σ`): with `σ(z) = -z̄` there are two letters `l ≠ l'`
whose pieces contain no critical value; `σ` is an involution of `J` which fixes the critical values; `ι(z) = a/z̄` maps `J` onto itself and exchanges `β` and `τ`; and
`ι(g_j(y)) = g_j(σ(y))` for all points `g_j(y)` of `β ∪ τ` and all letters `j` -/
theorem data (hcont : ∀ j, ContinuousOn (I.g j) (Julia lam n n))
    (Z : I.Shrink hlam hn (by omega)) :
    ∃ l l' σ, FlipData (S := I.sys hlam hn (by omega)) l l' σ ∧ (∀ x : Julia lam n n, ((σ x : Julia lam n n) : Sph) = refl (-1) norm_neg_one' x) ∧
      ∃ ι : Julia lam n n → Julia lam n n, (∀ x : Julia lam n n, ((ι x : Julia lam n n) : Sph) = inversion a ha x) ∧ Involutive ι ∧
        (∀ x, ι x ∈ (I.sys hlam hn (by omega)).β ↔ x ∈ (I.sys hlam hn (by omega)).τ) ∧
        ∀ j y, (I.sys hlam hn (by omega)).g j y ∈ (I.sys hlam hn (by omega)).β ∪ (I.sys hlam hn (by omega)).τ →
          ι ((I.sys hlam hn (by omega)).g j y) = (I.sys hlam hn (by omega)).g j (σ y) := by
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
  have hιβτ : ∀ x, ι x ∈ S.β ↔ x ∈ S.τ := by
    intro x
    rw [I.sys_τ hlam hn hn1, I.sys_β hlam hn hn1]
    have h := homeo_component hbι (a := ((0 : ℂ) : Sph)) zero_mem_basin (x : Sph)
    have e : inversion a ha ((0 : ℂ) : Sph) = ∞ := invFun_zero _
    rw [e] at h
    exact h
  have hιτ : ∀ x, x ∈ S.τ → ι x ∈ S.β := fun x hx => (hιβτ x).2 hx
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
  have hN0 : (0 : ℝ) < 1 / (n + n : ℕ) := one_div_pos.2 (Nat.cast_pos.2 (by omega))
  have hιg : ∀ j y, S.g j y ∈ S.β ∪ S.τ → ι (S.g j y) = S.g j (σ y) := by
    intro j y hy
    have fin : ι (S.g j y) ∈ range (S.g j) → ι (S.g j y) = S.g j (σ y) := by
      rintro ⟨w, hw⟩
      have h2 : w = σ y := by rw [← S.R_g j w, hw, hιR, S.R_g]
      rw [← h2, hw]
    apply fin
    rcases hy with hy | hy
    · have hx : S.g j y ∈ range (A.g j) ∩ range A.γ := ⟨⟨y, rfl⟩, hy⟩
      rw [A.arc_β] at hx
      obtain ⟨s, hs, h⟩ := hx
      have hγc : Continuous A.γ := Continuous.subtype_mk (continuous_coe.comp I.rays.cont_γ) _
      have hp := piece_of_path (S := S) hg (f := fun s : ℝ => ι (A.γ (A.θ₀ + ang (n + n) j + (s : UnitAddCircle)))) hN0
        ((hιc.comp (hγc.comp (continuous_const.add (AddCircle.continuous_mk' 1)))).continuousOn)
        (fun s hs => by
          rintro ⟨i, hi⟩
          apply A.arc_γ_not_crit (j := j) hs
          have h1 := congrArg ι hi
          rw [hιfix, hιι] at h1
          exact ⟨i, h1⟩)
        (j := j) (Or.inl ⟨by beta_reduce; rw [A.γ_start]; exact hιfix j, by
          beta_reduce
          have e : A.γ (A.θ₀ + ang (n + n) j + ((1 / (n + n : ℕ) : ℝ) : UnitAddCircle)) = A.c (j + 1) := by
            rw [AngleData.c, ang_add, AngleData.ang_one, add_assoc]
          rw [e]; exact hιfix (j + 1)⟩)
        s hs
      beta_reduce at hp h
      rwa [h] at hp
    · have hx : S.g j y ∈ range (A.g j) ∩ range A.δ := ⟨⟨y, rfl⟩, hy⟩
      rw [A.arc_τ] at hx
      obtain ⟨s, hs, h⟩ := hx
      have hδc : Continuous A.δ := Continuous.subtype_mk (continuous_coe.comp I.rays.cont_δ) _
      have hp := piece_of_path (S := S) hg (f := fun s : ℝ => ι (A.δ (A.t₀ - ang (n + n) j - (s : UnitAddCircle)))) hN0
        ((hιc.comp (hδc.comp (continuous_const.sub (AddCircle.continuous_mk' 1)))).continuousOn)
        (fun s hs => by
          rintro ⟨i, hi⟩
          apply A.arc_δ_not_crit (j := j) hs
          have h1 := congrArg ι hi
          rw [hιfix, hιι] at h1
          exact ⟨i, h1⟩)
        (j := j) (Or.inl ⟨by beta_reduce; rw [A.δ_start]; exact hιfix j, by beta_reduce; rw [A.δ_end]; exact hιfix (j + 1)⟩)
        s hs
      beta_reduce at hp h
      rwa [h] at hp
  refine ⟨l, l', σ, ?_, fun _ => rfl, ι, fun _ => rfl, hιι, hιβτ, hιg⟩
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
    hswap := fun y hy => by rw [← hιg l' y (Or.inr hy)]; exact hιτ _ hy
    hinf := fun i => A.edge_infinite i }

include hL he ha in
/-- **Example 6.6, Block 8** (Images of boundaries are not boundaries) for `β` and the map itself: for every letter `j` the flip of the piece `J_j` maps `β` onto a curve which is not the boundary of a Fatou component -/
theorem example_6_6_block8_beta_map (hcont : ∀ j, ContinuousOn (I.g j) (Julia lam n n)) (Z : I.Shrink hlam hn (by omega)) : ∃ σ : Julia lam n n → Julia lam n n,
    (∀ x : Julia lam n n, ((σ x : Julia lam n n) : Sph) = refl (-1) norm_neg_one' x) ∧ ∀ j, Continuous ((I.sys hlam hn (by omega)).lift j σ) ∧ Involutive ((I.sys hlam hn (by omega)).lift j σ) ∧
      ¬ ∃ E : Comp (n + n), (I.sys hlam hn (by omega)).lift j σ '' (I.sys hlam hn (by omega)).bd none = (I.sys hlam hn (by omega)).bd E := by
  obtain ⟨l, l', σ, D, h0, ι, -, h1, h2, h3⟩ := data hL hlam hn he ha I hcont Z
  refine ⟨σ, h0, fun j => ⟨GasketSystem.lift_continuous _ D.hg D.hR D.hσc D.hσv, GasketSystem.lift_involutive _ D.hσ, example_6_6_block8_beta (by omega) D.hσ D.hσv j ?_ ?_⟩⟩
  · intro y hy
    rw [← h3 j y (Or.inl hy), ← h2, h1]; exact hy
  · intro i
    refine ((D.hinf i).image (f := σ) D.hσ.injective.injOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    change _ ∈ _
    rw [mem_ofPred_eq, ← h3 i y (Or.inr hy), h2]; exact hy

end Map

/-- **Example 6.6, Block 9** (No extension to the sphere), first sentence: for `A ≠ ∅` the homeomorphism `f_A` is not the restriction of a homeomorphism of the sphere -/
theorem example_6_6_block9_each (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) {n : ℕ} {a : ℝ} {lam : ℂ} (hL : lam = lamA a n) (hn : 2 ≤ n) (he : Even n) (ha : 0 < a)
    (h : IsMS lam n n) [NeZero (n + n)] : ∃ (hlam : lam ≠ 0) (I : Input lam n n) (l l' : ZMod (n + n)) (σ : Julia lam n n → Julia lam n n)
      (D : FlipData (S := I.sys hlam hn (by omega)) l l' σ), (∀ x : Julia lam n n, ((σ x : Julia lam n n) : Sph) = refl (-1) norm_neg_one' x) ∧
      ∀ A : Set ℕ, A.Nonempty → ¬ ∃ H : Sph ≃ₜ Sph, ∀ x : Julia lam n n, H (x : Sph) = homeoA D A x := by
  have hlam : lam ≠ 0 := hL ▸ lamA_ne ha
  obtain ⟨I, d, M, Z, hc⟩ := model_MS hlam hn (show 1 ≤ n by omega) hB hS hM hNI h
  have C := M.comps
  obtain ⟨l, l', σ, D, h0, -⟩ := data hL hlam hn he ha I M.plane.cont Z
  refine ⟨hlam, I, l, l', σ, D, h0, ?_⟩
  rintro A ⟨k, hk⟩ ⟨H, hH⟩
  have hJ : H '' Julia lam n n = Julia lam n n := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hH ⟨y, hy⟩]; exact Subtype.coe_prop _
    · intro hx
      exact ⟨(homeoA D A).symm ⟨x, hx⟩, Subtype.coe_prop _, by rw [hH, (homeoA D A).apply_symm_apply]⟩
  obtain ⟨E', hE'⟩ := C.mem_FC.1 (image_FC H (image_basin hJ hc hc) (C.mem_FC.2 ⟨some (List.replicate k l), rfl⟩))
  refine example_6_6_block8 D (by omega) hk ⟨E', Subtype.val_injective.image_injective ?_⟩
  rw [← C.fr, hE', ← H.image_frontier, C.fr, ← image_comp, ← image_comp]
  exact image_congr fun x _ => (hH x).symm

/-- **Example 6.6, Block 9** (No extension to the sphere): for even `n` the Julia set of `R_{λ_*,n,n}` has uncountably many homeomorphisms onto itself which are not the restriction of a homeomorphism of the
sphere -/
theorem example_6_6_block9 (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) {n : ℕ} (hn : 2 ≤ n) (he : Even n) : ¬ {f : Julia (lamstar n n (by omega) (by omega) : ℂ) n n ≃ₜ Julia (lamstar n n (by omega) (by omega) : ℂ) n n |
    ¬ ∃ H : Sph ≃ₜ Sph, ∀ x : Julia (lamstar n n (by omega) (by omega) : ℂ) n n, H (x : Sph) = f x}.Countable := example_6_6_lamstar hB hS hM hNI hn he

end BlocksFlip
end Gasket
