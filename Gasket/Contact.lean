import Gasket.Fatou
import Gasket.Angles
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Theorem A(c): `β ∩ τ = {c ∈ Crit : R(c) ∈ β}`

The proof counts preimages. For `φ ∈ ℝ` the `n` points `γ((φ+j)/n)` and the `m` points `δ((φ+i)/m)` are preimages of `γ(φ)`,
and the equation `R(z) = γ(φ)` has degree `N = n + m`. If `γ(φ)` is not a critical value, these are all the `N` simple roots;
so
`z^N - γ(φ) z^m + λ = ∏_j (z - γ((φ+j)/n)) ∏_i (z - δ((φ+i)/m))`,
and by continuity in `φ` this holds for every `φ` (`factorization`). Therefore the multiplicity of the root `x` is the number of
the curves `β`, `τ` on which `x` lies.
-/

namespace Gasket

open Complex Function Set Filter Topology OnePoint Polynomial

variable {lam : ℂ} {n m : ℕ} {γ δ : UnitAddCircle → ℂ}

/-- The polynomial `z^N - y z^m + λ`, whose roots are the solutions of `R(z) = y`. -/
noncomputable def P (lam : ℂ) (n m : ℕ) (y : ℂ) : ℂ[X] := X ^ (n + m) + (C lam - C y * X ^ m)

theorem eval_P (y z : ℂ) : (P lam n m y).eval z = z ^ (n + m) + (lam - y * z ^ m) := by simp [P]

theorem degree_rest (hn : 1 ≤ n) (y : ℂ) : (C lam - C y * X ^ m : ℂ[X]).degree < (n + m : ℕ) := by
  refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n + m))
  · exact (degree_C_mul_X_pow_le m y).trans_lt (by exact_mod_cast (by omega : m < n + m))

theorem monic_P (hn : 1 ≤ n) (y : ℂ) : (P lam n m y).Monic := monic_X_pow_add (degree_rest hn y)

theorem natDegree_P (hn : 1 ≤ n) (y : ℂ) : (P lam n m y).natDegree = n + m :=
  natDegree_eq_of_degree_eq_some (by
    rw [P, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_rest hn y), degree_X_pow])

theorem root_ne_zero (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {y z : ℂ} (h : (P lam n m y).eval z = 0) : z ≠ 0 := by
  rintro rfl
  rw [eval_P, zero_pow (by omega), zero_pow (by omega)] at h
  apply hlam; simpa using h

theorem root_iff (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {y z : ℂ} :
    (P lam n m y).eval z = 0 ↔ z ≠ 0 ∧ R lam n m z = y := by
  have key : ∀ z : ℂ, z ≠ 0 → ((P lam n m y).eval z = (R lam n m z - y) * z ^ m) := by
    intro z hz
    have := pow_ne_zero m hz
    rw [eval_P, R]; field_simp; ring
  constructor
  · intro h
    have hz := root_ne_zero hlam hn hm h
    rw [key z hz] at h
    exact ⟨hz, sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ hz))⟩
  · rintro ⟨hz, h⟩
    rw [key z hz, h, sub_self, zero_mul]

/-- A root of `P` is multiple if and only if it is a free critical point. -/
theorem multiple_iff (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {y z : ℂ} (h : (P lam n m y).eval z = 0) :
    1 < (P lam n m y).rootMultiplicity z ↔ z ∈ Crit lam n m := by
  have hP := (monic_P (lam := lam) (m := m) hn y).ne_zero
  have hz := root_ne_zero hlam hn hm h
  rw [one_lt_rootMultiplicity_iff_isRoot hP]
  have hd : z * (derivative (P lam n m y)).eval z = n * z ^ (n + m) - m * lam := by
    have e1 : z * z ^ (n + m - 1) = z ^ (n + m) := by rw [← pow_succ']; congr 1; omega
    have e2 : z * z ^ (m - 1) = z ^ m := by rw [← pow_succ']; congr 1; omega
    rw [eval_P] at h
    have : (derivative (P lam n m y)).eval z = (n + m : ℕ) * z ^ (n + m - 1) - y * (m * z ^ (m - 1)) := by
      simp only [P, derivative_add, derivative_sub, derivative_C, derivative_C_mul, derivative_X_pow, eval_add,
        eval_neg, eval_mul, eval_pow, eval_X, eval_C, zero_sub]
      ring
    rw [this]
    calc z * ((n + m : ℕ) * z ^ (n + m - 1) - y * (m * z ^ (m - 1)))
        = (n + m : ℕ) * (z * z ^ (n + m - 1)) - m * (y * (z * z ^ (m - 1))) := by ring
      _ = n * z ^ (n + m) - m * lam := by rw [e1, e2]; push_cast; linear_combination m * h
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  change (_ ∧ (derivative (P lam n m y)).eval z = 0) ↔ z ^ (n + m) = m * lam / n
  constructor
  · rintro ⟨-, h2⟩
    rw [h2, mul_zero] at hd
    rw [eq_div_iff hn']; linear_combination -hd
  · intro hc
    refine ⟨h, ?_⟩
    rw [hc, mul_div_cancel₀ _ hn', sub_self] at hd
    exact (mul_eq_zero.1 hd).resolve_left hz

/-- The preimages of `γ(φ)` on `β` and on `τ`. -/
noncomputable def pt (γ δ : UnitAddCircle → ℂ) (n m : ℕ) (φ : ℝ) : Fin n ⊕ Fin m → ℂ
  | .inl j => γ (((φ + j) / n : ℝ) : UnitAddCircle)
  | .inr i => δ (((φ + i) / m : ℝ) : UnitAddCircle)

theorem nsmul_ang {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) (j : ℕ) :
    k • (((φ + j) / k : ℝ) : UnitAddCircle) = (φ : UnitAddCircle) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hk', AddCircle.coe_add]
  have : ((j : ℝ) : UnitAddCircle) = 0 := by
    have := AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (j : ℝ))
    exact this.2 ⟨j, by simp⟩
  rw [this, add_zero]

/-- the `k`-th parts of the angle `φ` -/
theorem exists_part {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) (a : UnitAddCircle) (h : k • a = (φ : UnitAddCircle)) :
    ∃ j : Fin k, a = (((φ + j) / k : ℝ) : UnitAddCircle) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  change k • (x : UnitAddCircle) = _ at h
  rw [← AddCircle.coe_nsmul, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨q, hq⟩ := h
  simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hq
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have h1 := Int.emod_nonneg q hk0.ne'
  have h2 := Int.emod_lt_of_pos q hk0
  refine ⟨⟨(q % k).toNat, by omega⟩, ?_⟩
  change (x : UnitAddCircle) = _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨q / k, ?_⟩
  have h3 : (((q % k).toNat : ℕ) : ℝ) = ((q % k : ℤ) : ℝ) := by
    have : (((q % k).toNat : ℕ) : ℤ) = q % k := Int.toNat_of_nonneg h1
    exact_mod_cast this
  have h4 : (q : ℝ) = (q % k : ℤ) + k * (q / k : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv q k).symm
  simp only [zsmul_eq_mul, mul_one]
  rw [h3]
  field_simp
  linarith

theorem part_inj {k : ℕ} (φ : ℝ) {i j : Fin k}
    (h : (((φ + i) / k : ℝ) : UnitAddCircle) = (((φ + j) / k : ℝ) : UnitAddCircle)) : i = j := by
  have hk : 0 < k := i.pos
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨q, hq⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hq
  have h1 : (q : ℝ) * k = (i : ℕ) - (j : ℕ) := by rw [hq]; field_simp; ring
  have h2 : q * k = (i : ℕ) - (j : ℕ) := by exact_mod_cast h1
  have hi := i.2; have hj := j.2
  have hq0 : q = 0 := by
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with h | h
    · have : q * k ≤ -1 * k := by gcongr; omega
      omega
    · have : 1 * (k : ℤ) ≤ q * k := by gcongr; omega
      omega
  rw [hq0, zero_mul] at h2
  ext; omega

section

variable (h : RayData lam n m γ δ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
  (hβ : range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m))
  (hτ : range (fun t => (δ t : Sph)) = frontier (Trap lam n m))

include h hn hm in
theorem R_pt (φ : ℝ) (i : Fin n ⊕ Fin m) : pt γ δ n m φ i ≠ 0 ∧ R lam n m (pt γ δ n m φ i) = γ (φ : UnitAddCircle) := by
  cases i with
  | inl j => exact ⟨h.ne_γ _, by rw [pt, h.R_γ, nsmul_ang (by omega)]⟩
  | inr j => exact ⟨h.ne_δ _, by rw [pt, h.R_δ, nsmul_ang hm]⟩

include h hlam hn hm hβ hτ in
/-- Every preimage of `γ(φ)` is one of the points `pt`. -/
theorem exists_pt (φ : ℝ) {z : ℂ} (hz : z ≠ 0) (hR : R lam n m z = γ (φ : UnitAddCircle)) :
    ∃ i, pt γ δ n m φ i = z := by
  have hA := theoremA hn hm h
  have h1 : Rhat lam n m (z : Sph) ∈ frontier (Bas lam n m) := by
    rw [Rhat_coe hz, hR, ← hβ]; exact mem_range_self (f := fun θ => (γ θ : Sph)) _
  rcases (preimage_frontier_Bas hlam hn hm _).1 h1 with h2 | h2
  · rw [← hβ] at h2
    obtain ⟨a, ha⟩ := h2
    have ha' : γ a = z := coe_injective ha
    have h3 : n • a = (φ : UnitAddCircle) := hA.1.injective (by rw [← h.R_γ, ha', hR])
    obtain ⟨j, hj⟩ := exists_part (by omega) φ a h3
    exact ⟨.inl j, by rw [pt, ← hj, ha']⟩
  · rw [← hτ] at h2
    obtain ⟨a, ha⟩ := h2
    have ha' : δ a = z := coe_injective ha
    have h3 : m • a = (φ : UnitAddCircle) := hA.1.injective (by rw [← h.R_δ, ha', hR])
    obtain ⟨j, hj⟩ := exists_part hm φ a h3
    exact ⟨.inr j, by rw [pt, ← hj, ha']⟩

include h hlam hn hm hβ hτ in
/-- The factorisation at a value which is not critical. -/
theorem factorization_aux (φ : ℝ) (hφ : ∀ c ∈ Crit lam n m, R lam n m c ≠ γ (φ : UnitAddCircle)) :
    P lam n m (γ (φ : UnitAddCircle)) = ∏ i, (X - C (pt γ δ n m φ i)) := by
  classical
  set y := γ (φ : UnitAddCircle)
  have hmon := monic_P (lam := lam) (m := m) (show 1 ≤ n by omega) y
  have hs : (P lam n m y).Splits := IsAlgClosed.splits _
  have hnd : (P lam n m y).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra hc
    have hr : (P lam n m y).eval z = 0 := by
      by_contra h0
      rw [rootMultiplicity_eq_zero h0] at hc; omega
    have := (multiple_iff hlam (by omega) hm hr).1 (not_le.1 hc)
    exact hφ z this ((root_iff hlam (by omega) hm).1 hr).2
  have hcard : (P lam n m y).roots.toFinset.card = n + m := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hs.natDegree_eq_card_roots, natDegree_P (by omega)]
  have himg : (P lam n m y).roots.toFinset ⊆ Finset.univ.image (pt γ δ n m φ) := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hmon.ne_zero] at hz
    obtain ⟨h0, hR⟩ := (root_iff hlam (by omega) hm).1 hz
    obtain ⟨i, hi⟩ := exists_pt h hlam hn hm hβ hτ φ h0 hR
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have hle : (Finset.univ.image (pt γ δ n m φ)).card ≤ n + m := by
    refine Finset.card_image_le.trans ?_
    simp
  have heq := Finset.eq_of_subset_of_card_le himg (by rw [hcard]; exact hle)
  have hinj : Set.InjOn (pt γ δ n m φ) (Finset.univ : Finset (Fin n ⊕ Fin m)) := by
    rw [← Finset.card_image_iff, ← heq, hcard]; simp
  calc P lam n m y = ((P lam n m y).roots.map (X - C ·)).prod := hs.eq_prod_roots_of_monic hmon
    _ = ∏ z ∈ (P lam n m y).roots.toFinset, (X - C z) := by
        rw [Finset.prod, Multiset.toFinset_val, hnd.dedup]
    _ = _ := by rw [heq, Finset.prod_image hinj]

include h hlam hn hm hβ hτ in
/-- **The factorisation**, for every angle `φ`. -/
theorem factorization (φ : ℝ) : P lam n m (γ (φ : UnitAddCircle)) = ∏ i, (X - C (pt γ δ n m φ i)) := by
  have hA := theoremA hn hm h
  have hcoe : Continuous fun x : ℝ => (x : UnitAddCircle) := AddCircle.continuous_mk' 1
  have hcγ : Continuous fun x : ℝ => γ (x : UnitAddCircle) := h.cont_γ.comp hcoe
  -- the exceptional angles are countably many
  have hCrit : (Crit lam n m).Finite := by
    have h0 : (X ^ (n + m) - C (m * lam / n) : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by omega) _
    refine (((X ^ (n + m) - C (m * lam / n) : ℂ[X]).roots.toFinset).finite_toSet).subset fun z hz => ?_
    have hz' : z ^ (n + m) = m * lam / n := hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hz', sub_self]
  have hcount : {φ : ℝ | ∃ c ∈ Crit lam n m, R lam n m c = γ (φ : UnitAddCircle)}.Countable := by
    have h1 : (R lam n m '' Crit lam n m).Countable := (hCrit.image _).countable
    have h2 : (γ ⁻¹' (R lam n m '' Crit lam n m)).Countable := h1.preimage_of_injOn hA.1.injective.injOn
    have h3 : {φ : ℝ | ∃ c ∈ Crit lam n m, R lam n m c = γ (φ : UnitAddCircle)}
        ⊆ ⋃ a ∈ γ ⁻¹' (R lam n m '' Crit lam n m), (fun x : ℝ => (x : UnitAddCircle)) ⁻¹' {a} := by
      rintro x ⟨c, hc, hx⟩
      exact mem_iUnion₂.2 ⟨(x : UnitAddCircle), ⟨c, hc, hx⟩, rfl⟩
    refine (h2.biUnion fun a _ => ?_).mono h3
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine (countable_range fun q : ℤ => r + q).mono fun x hx => ?_
    have hx' : (x : UnitAddCircle) = (r : UnitAddCircle) := hx
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hx'
    obtain ⟨q, hq⟩ := hx'
    simp only [zsmul_eq_mul, mul_one] at hq
    exact ⟨q, by change r + q = x; rw [hq]; ring⟩
  have hdense := hcount.dense_compl ℝ
  refine Polynomial.funext fun z => ?_
  have hL : Continuous fun φ : ℝ => (P lam n m (γ (φ : UnitAddCircle))).eval z := by
    simp only [eval_P]
    exact continuous_const.add (continuous_const.sub (hcγ.mul continuous_const))
  have hR : Continuous fun φ : ℝ => (∏ i, (X - C (pt γ δ n m φ i))).eval z := by
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    refine continuous_finsetProd _ fun i _ => continuous_const.sub ?_
    cases i with
    | inl j => exact hcγ.comp ((continuous_id.add continuous_const).div_const _)
    | inr j => exact (h.cont_δ.comp hcoe).comp ((continuous_id.add continuous_const).div_const _)
  refine congrFun (hL.ext_on hdense hR fun φ hφ => ?_) φ
  simp only
  rw [factorization_aux h hlam hn hm hβ hτ φ fun c hc he => hφ ⟨c, hc, he⟩]

include h hlam hn hm hβ hτ in
/-- **Theorem A(c)**: `β ∩ τ = {c ∈ Crit : R(c) ∈ β}`. -/
theorem theoremA_c : frontier (Bas lam n m) ∩ frontier (Trap lam n m)
    = (↑) '' {c ∈ Crit lam n m | (R lam n m c : Sph) ∈ frontier (Bas lam n m)} := by
  classical
  have hA := theoremA hn hm h
  -- the multiplicity of a root is the number of the curves on which it lies
  have hmult : ∀ (φ : ℝ) (z : ℂ), 1 < (P lam n m (γ (φ : UnitAddCircle))).rootMultiplicity z ↔
      ∃ (j : Fin n) (i : Fin m), pt γ δ n m φ (.inl j) = z ∧ pt γ δ n m φ (.inr i) = z := by
    intro φ z
    rw [factorization h hlam hn hm hβ hτ φ, ← count_roots, Finset.prod,
      show (fun i => X - C (pt γ δ n m φ i)) = (fun a => X - C a) ∘ pt γ δ n m φ from rfl,
      ← Multiset.map_map (fun a => X - C a) (pt γ δ n m φ), roots_multiset_prod_X_sub_C, Multiset.count_map]
    change 1 < (Finset.univ.filter fun i => z = pt γ δ n m φ i).card ↔ _
    rw [Finset.one_lt_card]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      cases a with
      | inl a =>
        cases b with
        | inl b => exact absurd (congrArg Sum.inl (part_inj φ (hA.1.injective (ha'.symm.trans hb')))) hab
        | inr b => exact ⟨a, b, ha'.symm, hb'.symm⟩
      | inr a =>
        cases b with
        | inl b => exact ⟨b, a, hb'.symm, ha'.symm⟩
        | inr b => exact absurd (congrArg Sum.inr (part_inj φ (hA.2.injective (ha'.symm.trans hb')))) hab
    · rintro ⟨j, i, h1, h2⟩
      exact ⟨.inl j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.symm⟩, .inr i,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.symm⟩, by simp⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have hRx := (preimage_frontier_Bas hlam hn hm x).2 (Or.inl h1)
    rw [← hβ] at h1; rw [← hτ] at h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have hab : δ b = γ a := coe_injective hb
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (n • a)
    have hφ' : n • a = (φ : UnitAddCircle) := hφ.symm
    have hb' : m • b = (φ : UnitAddCircle) := by
      rw [← hφ']; exact hA.1.injective (by rw [← h.R_δ, hab, h.R_γ])
    obtain ⟨j, hj⟩ := exists_part (by omega) φ a hφ'
    obtain ⟨i, hi⟩ := exists_part hm φ b hb'
    have h3 := (hmult φ (γ a)).2 ⟨j, i, by rw [pt, ← hj], by rw [pt, ← hi, hab]⟩
    have hroot : (P lam n m (γ (φ : UnitAddCircle))).eval (γ a) = 0 :=
      (root_iff hlam (by omega) hm).2 ⟨h.ne_γ a, by rw [h.R_γ, hφ']⟩
    refine ⟨γ a, ⟨(multiple_iff hlam (by omega) hm hroot).1 h3, ?_⟩, rfl⟩
    change Rhat lam n m ((γ a : ℂ) : Sph) ∈ _ at hRx
    rwa [Rhat_coe (h.ne_γ a)] at hRx
  · rintro ⟨c, ⟨hc, hRc⟩, rfl⟩
    have hc0 := crit_ne_zero hlam (show 1 ≤ n by omega) hm hc
    rw [← hβ] at hRc
    obtain ⟨a, ha⟩ := hRc
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective a
    have ha' : γ (φ : UnitAddCircle) = R lam n m c := coe_injective ha
    have hroot : (P lam n m (γ (φ : UnitAddCircle))).eval c = 0 :=
      (root_iff hlam (by omega) hm).2 ⟨hc0, ha'.symm⟩
    obtain ⟨j, i, h1, h2⟩ := (hmult φ c).1 ((multiple_iff hlam (by omega) hm hroot).2 hc)
    rw [← hβ, ← hτ]
    exact ⟨⟨_, congrArg _ h1⟩, ⟨_, congrArg _ h2⟩⟩

include h hlam hn hm hβ hτ in
/-- **Corollary 3.4**: under hypothesis (G), `β ∩ τ = Crit`. -/
theorem corollary_3_4 (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) :
    frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m := by
  rw [theoremA_c h hlam hn hm hβ hτ]
  congr 1
  ext c
  refine ⟨fun hc => hc.1, fun hc => ⟨hc, ?_⟩⟩
  rw [← Rhat_coe (crit_ne_zero hlam (show 1 ≤ n by omega) hm hc)]
  exact (preimage_frontier_Bas hlam hn hm _).2 (Or.inl (hG c hc))

include h hlam hn hm hβ hτ in
/-- **Theorem A(c)**, the dichotomy: `β ∩ τ` is empty or equal to `Crit`. -/
theorem theoremA_dichotomy : frontier (Bas lam n m) ∩ frontier (Trap lam n m) = ∅ ∨
    frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m := by
  rcases eq_empty_or_nonempty (frontier (Bas lam n m) ∩ frontier (Trap lam n m)) with h0 | ⟨x, hx⟩
  · exact Or.inl h0
  right
  have hN : n + m ≠ 0 := by omega
  have hx' := hx
  rw [theoremA_c h hlam hn hm hβ hτ] at hx'
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := hx'
  refine corollary_3_4 h hlam hn hm hβ hτ fun c' hc' => ?_
  have hc0 := crit_ne_zero hlam (show 1 ≤ n by omega) hm hc
  have hu : (c' / c) ^ (n + m) = 1 := by
    have e1 : c ^ (n + m) = m * lam / n := hc
    have e2 : c' ^ (n + m) = m * lam / n := hc'
    rw [div_pow, e1, e2, div_self]
    rw [← e1]; exact pow_ne_zero _ hc0
  have : NeZero (n + m) := ⟨hN⟩
  obtain ⟨i, -, hi⟩ := (omega_prim hN).eq_pow_of_pow_eq_one hu
  have h1 := hx.1
  rw [← hβ] at h1 ⊢
  obtain ⟨θ, hθ⟩ := h1
  refine ⟨θ + ((i / (n + m : ℕ) : ℝ) : UnitAddCircle), congrArg _ ?_⟩
  rw [rot_iterate h.rot_γ i θ, hi, show γ θ = c from coe_injective hθ, div_mul_cancel₀ _ hc0]

end

end Gasket
