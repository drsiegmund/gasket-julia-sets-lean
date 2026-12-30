import Gasket.Blocks

/-!
# The reasons in the proof of Theorem F(a), step by step

`Blocks.lean` contains the statements of the six blocks. Here the steps of their *reasons* are theorems, too, in the order of the text; also those of Lemma 6.5(b) and of the
formulas after Lemma 6.5, which the proof uses.
`theoremF_a_block3_step2` is the second step in the reason of Block 3. The theorems with `route` in their names prove the statements of the blocks again
on the way of the text, from these steps; no theorem on the blocks of the first file is used. The results which the text cites (Lemmas 2.8, 6.4, 6.5, Propositions 4.2, 6.2) are used as such.
As in `Blocks.lean`, sequences are numbered from `0`.
-/

namespace Gasket.BlocksReasons

open GasketSystem Set Function
open Gasket.Blocks hiding digits dseq_mem fseq_mem PC_β theoremF_a_block1 theoremF_a_block2 induced index_diff exponent_congruence theoremF_a_block3_digits theoremF_a_block3 theoremF_a_block4 theoremF_a_block4_unique step theoremF_a_block5 theoremF_a_block5_half theoremF_a_block6 theoremF_a_block6_digits signs_agree kappa_half_of_reflection

/-! ### Theorem F(a), Block 1 -/

section objects
variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

/-- Theorem F(a), Block 1, step 1: in the coordinate `x = N(θ - θ₀)` the critical point `c_l` is at `x = l`. -/
theorem theoremF_a_block1_step1 : (∀ θ : ℝ, P A (N * (θ - A.θ₀)) = A.γ (θ : UnitAddCircle)) ∧ ∀ l : ℤ, A.toSystem.c (l : ZMod N) = P A l := by
  have hN := AngleData.N_pos (N := N)
  refine ⟨fun θ => ?_, c_eq A⟩
  rw [P]; congr 2; field_simp; ring

/-- Theorem F(a), Block 1, step 2: `N(n-1)θ₀ ≡ κ` modulo 1, so `R` is `x ↦ nx + s + κ` with a fixed integer `s`. -/
theorem theoremF_a_block1_step2 : ∃ s : ℤ, N * (n - 1) * A.θ₀ = s + kappa A ∧ ∀ x, A.toSystem.R (P A x) = P A (n * x + s + kappa A) := by
  have h := Int.floor_add_fract A.kap
  refine ⟨⌊A.kap⌋, ?_, fun x => ?_⟩
  · rw [kappa, h]; rfl
  · rw [R_P, add_assoc, kappa, h]

/-- Theorem F(a), Block 1, step 3: with this `s`, `v_l` is at `nl + s + κ`, and for `y` on the arc from `c_l` at the fraction `f`, `R(y)` is at `nl + s + (nf + κ)`. -/
theorem theoremF_a_block1_step3 {s : ℤ} (hs : ∀ x, A.toSystem.R (P A x) = P A (n * x + s + kappa A)) (l : ℤ) :
    A.toSystem.v (l : ZMod N) = P A (n * l + s + kappa A) ∧
      ∀ f y, OnArc A (l : ZMod N) f y → A.toSystem.R y = P A (n * l + s + (n * f + kappa A)) := by
  refine ⟨by rw [← hs, ← c_eq]; rfl, fun f y h => ?_⟩
  have e : y = P A (l + f) := by
    rw [h.2.2, ang_intCast, ← AddCircle.coe_add, ← AddCircle.coe_add, P]; congr 2; ring
  rw [e, hs]; congr 1; ring

/-- Theorem F(a), Block 1, step 4: `v_l ∉ Crit`, so `κ ≠ 0`. -/
theorem theoremF_a_block1_step4 : (∀ l, A.toSystem.v l ∉ range A.toSystem.c) ∧ (kappa A = 0 → A.toSystem.v 0 ∈ range A.toSystem.c) := by
  obtain ⟨s, -, hs⟩ := theoremF_a_block1_step2 A
  refine ⟨fun l => v_orbit l 0, fun h => ?_⟩
  have := (theoremF_a_block1_step3 A hs 0).1
  rw [Int.cast_zero] at this
  rw [this, h, P_crit]; exact ⟨s, by simp⟩

/-- Theorem F(a), Block 1, step 5: "take integer parts": the point at `k + g` with an integer `k` and `0 < g < 1` has the index `k` and lies at the fraction `g`; and `0 < nf + κ < n + 1`. -/
theorem theoremF_a_block1_step5 : (∀ (k : ℤ) (g : ℝ), 0 < g → g < 1 → ix A.toSystem (P A (k + g)) = k ∧ OnArc A (k : ZMod N) g (P A (k + g))) ∧
    ∀ f κ : ℝ, 0 < f → f < 1 → 0 < κ → κ < 1 → 0 < n * f + κ ∧ n * f + κ < n + 1 := by
  have hn : (0 : ℝ) < n := by have := A.hn; exact_mod_cast (by omega : 0 < n)
  refine ⟨fun k g h0 h1 => ⟨(onArc_P A k h0 h1).ix, onArc_P A k h0 h1⟩, fun f κ a b c d => ⟨by positivity, ?_⟩⟩
  have := mul_lt_mul_of_pos_left b hn; linarith

/-- The idea: the image of each arc meets exactly `n + 1` consecutive arcs: the digits of the points of an arc are exactly `0, …, n`. -/
theorem idea_arcs (d : ℤ) : (∃ f : ℝ, 0 < f ∧ f < 1 ∧ (∀ k : ℤ, n * f + kappa A ≠ k) ∧ ⌊n * f + kappa A⌋ = d) ↔ 0 ≤ d ∧ d ≤ n := by
  have hn : (0 : ℝ) < n := by have := A.hn; exact_mod_cast (by omega : 0 < n)
  have k1 : kappa A < 1 := Int.fract_lt_one _
  have k0 : 0 < kappa A := lt_of_le_of_ne (Int.fract_nonneg _) fun e => (theoremF_a_block1_step4 A).1 0 ((theoremF_a_block1_step4 A).2 e.symm)
  constructor
  · rintro ⟨f, h0, h1, -, rfl⟩
    obtain ⟨a, b⟩ := (theoremF_a_block1_step5 A).2 f _ h0 h1 k0 k1
    refine ⟨Int.floor_nonneg.2 a.le, ?_⟩
    have := Int.floor_lt.2 (show n * f + kappa A < (n + 1 : ℤ) by push_cast; exact b); omega
  · rintro ⟨h0, h1⟩
    have h0' : (0 : ℝ) ≤ d := by exact_mod_cast h0
    have h1' : (d : ℝ) ≤ n := by exact_mod_cast h1
    obtain ⟨t, t0, t1⟩ := exists_between (show max (d : ℝ) (kappa A) < min (d + 1 : ℝ) (n + kappa A) by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    rw [max_lt_iff] at t0; rw [lt_min_iff] at t1
    have e : n * ((t - kappa A) / n) + kappa A = t := by field_simp; ring
    refine ⟨(t - kappa A) / n, div_pos (by linarith) hn, by rw [div_lt_one hn]; linarith, ?_, ?_⟩
    · rw [e]; rintro k rfl
      have a : d < k := by exact_mod_cast t0.1
      have b : k < d + 1 := by exact_mod_cast t1.1
      omega
    · rw [e, Int.floor_eq_iff]; exact ⟨t0.1.le, t1.1⟩

/-- Theorem F(a), Block 1 on the way of the text, the part on `R(y)`; the complete block is `theoremF_a_block1_route`. -/
theorem theoremF_a_block1_route_image {l : ZMod N} {f y} (h : OnArc A l f y) (hR : A.toSystem.R y ∉ range A.toSystem.c) :
    (0 ≤ ⌊n * f + kappa A⌋ ∧ ⌊n * f + kappa A⌋ ≤ n) ∧ ix A.toSystem (A.toSystem.R y) - ix A.toSystem (A.toSystem.v l) = ⌊n * f + kappa A⌋ ∧
      OnArc A (ix A.toSystem (A.toSystem.R y)) (n * f + kappa A - ⌊n * f + kappa A⌋) (A.toSystem.R y) := by
  obtain ⟨s, -, hs⟩ := theoremF_a_block1_step2 A
  obtain ⟨L, rfl⟩ : ∃ L : ℤ, (L : ZMod N) = l := ⟨l.val, by simp⟩
  obtain ⟨a1, a2⟩ := theoremF_a_block1_step3 A hs L
  have a2 := a2 f y h
  have hk1 : kappa A < 1 := Int.fract_lt_one _
  have hk : 0 < kappa A := lt_of_le_of_ne (Int.fract_nonneg _) fun e => (theoremF_a_block1_step4 A).1 0 ((theoremF_a_block1_step4 A).2 e.symm)
  set d := ⌊n * f + kappa A⌋ with hd
  obtain ⟨b1, b2⟩ := (theoremF_a_block1_step5 A).2 f _ h.1 h.2.1 hk hk1
  have e : A.toSystem.R y = P A ((n * L + s + d : ℤ) + (n * f + kappa A - d)) := by rw [a2]; congr 1; push_cast; ring
  have g0 : n * f + kappa A - d ≠ 0 := fun h0 => hR (by rw [e, P_crit]; exact ⟨_, by rw [h0, add_zero]⟩)
  obtain ⟨c1, c2⟩ := (theoremF_a_block1_step5 A).1 (n * L + s + d) (n * f + kappa A - d) (lt_of_le_of_ne (by linarith [Int.floor_le (n * f + kappa A)]) g0.symm)
    (by linarith [Int.lt_floor_add_one (n * f + kappa A)])
  rw [← e] at c1 c2
  have e' : A.toSystem.v (L : ZMod N) = P A ((n * L + s : ℤ) + kappa A) := by rw [a1]; congr 1; push_cast; ring
  have c3 := ((theoremF_a_block1_step5 A).1 (n * L + s) _ hk hk1).1
  rw [← e'] at c3
  refine ⟨⟨Int.floor_nonneg.2 b1.le, ?_⟩, by rw [c1, c3]; push_cast; ring, by rw [c1]; exact c2⟩
  have := Int.floor_lt.2 (show n * f + kappa A < (n + 1 : ℤ) by push_cast; exact b2); omega

/-- **Theorem F(a), Block 1**, complete, on the way of the text; the statement is that of `Blocks.theoremF_a_block1`. -/
theorem theoremF_a_block1_route : (0 < kappa A ∧ kappa A < 1) ∧ (∀ j, OnArc A (ix A.toSystem (A.toSystem.v j)) (kappa A) (A.toSystem.v j)) ∧
    (∀ l, ix A.toSystem (A.toSystem.v (l + 1)) - ix A.toSystem (A.toSystem.v l) = n) ∧
    ∀ l f y, OnArc A l f y → A.toSystem.R y ∉ range A.toSystem.c → ∀ d : ℤ, d = ⌊n * f + kappa A⌋ →
      (0 ≤ d ∧ d ≤ n) ∧ ix A.toSystem (A.toSystem.R y) - ix A.toSystem (A.toSystem.v l) = d ∧
        OnArc A (ix A.toSystem (A.toSystem.R y)) (n * f + kappa A - d) (A.toSystem.R y) := by
  obtain ⟨s, -, hs⟩ := theoremF_a_block1_step2 A
  have hk1 : kappa A < 1 := Int.fract_lt_one _
  have hk : 0 < kappa A := lt_of_le_of_ne (Int.fract_nonneg _) fun e => (theoremF_a_block1_step4 A).1 0 ((theoremF_a_block1_step4 A).2 e.symm)
  have hv : ∀ L : ℤ, ix A.toSystem (A.toSystem.v (L : ZMod N)) = ((n * L + s : ℤ) : ZMod N) ∧
      OnArc A ((n * L + s : ℤ) : ZMod N) (kappa A) (A.toSystem.v (L : ZMod N)) := fun L => by
    have e : A.toSystem.v (L : ZMod N) = P A ((n * L + s : ℤ) + kappa A) := by rw [(theoremF_a_block1_step3 A hs L).1]; congr 1; push_cast; ring
    rw [e]; exact (theoremF_a_block1_step5 A).1 _ _ hk hk1
  refine ⟨⟨hk, hk1⟩, fun j => ?_, fun l => ?_, ?_⟩
  · obtain ⟨L, rfl⟩ : ∃ L : ℤ, (L : ZMod N) = j := ⟨j.val, by simp⟩
    rw [(hv L).1]; exact (hv L).2
  · obtain ⟨L, rfl⟩ : ∃ L : ℤ, (L : ZMod N) = l := ⟨l.val, by simp⟩
    have := (hv (L + 1)).1
    rw [Int.cast_add, Int.cast_one] at this
    rw [this, (hv L).1]; push_cast; ring
  · rintro l f y h hR d rfl; exact theoremF_a_block1_route_image A h hR

/-! ### The digits, formula (7.1) -/

/-- The digits: `R^i(v_j)` lies at the fraction `f_i` of its arc and has the digit `d_i`, by Theorem F(a), Block 1; the numbers do not depend on `j`. -/
theorem digits (j : ZMod N) (i : ℕ) :
    OnArc A (ix A.toSystem (A.toSystem.R^[i] (A.toSystem.v j))) (fseq n (kappa A) i) (A.toSystem.R^[i] (A.toSystem.v j)) ∧
      digit A (A.toSystem.R^[i] (A.toSystem.v j)) = dseq n (kappa A) i := by
  have key : ∀ i, OnArc A (ix A.toSystem (A.toSystem.R^[i] (A.toSystem.v j))) (fseq n (kappa A) i) (A.toSystem.R^[i] (A.toSystem.v j)) := by
    intro i
    induction i with
    | zero => exact (theoremF_a_block1_route A).2.1 j
    | succ i ih =>
      have h := ((theoremF_a_block1_route A).2.2.2 _ _ _ ih (by rw [← iterate_succ_apply' A.toSystem.R]; exact v_orbit j (i + 1)) _ rfl).2.2
      rwa [← iterate_succ_apply' A.toSystem.R] at h
  exact ⟨key i, digit_eq A (key i)⟩

theorem dseq_mem (i : ℕ) : 0 ≤ dseq n (kappa A) i ∧ dseq n (kappa A) i ≤ n :=
  ((theoremF_a_block1_route A).2.2.2 _ _ _ (digits A 0 i).1 (by rw [← iterate_succ_apply' A.toSystem.R]; exact v_orbit 0 (i + 1)) _ rfl).1

theorem fseq_mem (i : ℕ) : 0 < fseq n (kappa A) i ∧ fseq n (kappa A) i < 1 := ⟨(digits A 0 i).1.1, (digits A 0 i).1.2.1⟩

theorem PC_β {y : J} (hy : y ∈ A.toSystem.PC) : y ∈ A.toSystem.β := by
  obtain ⟨k, j, rfl⟩ := hy; exact (digits A j k).1.mem.2

/-! ### The examples for `n = 2` after (7.1) -/

theorem ex_half (i : ℕ) : dseq 2 (1 / 2) i = 1 := by
  have h : ∀ i, fseq 2 (1 / 2) i = 1 / 2 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [fseq, ih, show ((2 : ℕ) : ℝ) * (1 / 2) + 1 / 2 = 3 / 2 by norm_num, show ⌊(3 / 2 : ℝ)⌋ = 1 by norm_num]; norm_num
  rw [dseq, h]; norm_num

theorem ex_quarter : dseq 2 (1 / 4) 0 = 0 ∧ ∀ i, dseq 2 (1 / 4) (i + 1) = 1 := by
  have h : ∀ i, fseq 2 (1 / 4) (i + 1) = 3 / 4 := by
    intro i
    induction i with
    | zero => simp only [fseq]; norm_num
    | succ i ih => rw [fseq, ih, show ((2 : ℕ) : ℝ) * (3 / 4) + 1 / 4 = 7 / 4 by norm_num, show ⌊(7 / 4 : ℝ)⌋ = 1 by norm_num]; norm_num
  exact ⟨by simp only [dseq, fseq]; norm_num, fun i => by rw [dseq, h]; norm_num⟩

theorem ex_three_quarters : dseq 2 (3 / 4) 0 = 2 ∧ ∀ i, dseq 2 (3 / 4) (i + 1) = 1 := by
  have h : ∀ i, fseq 2 (3 / 4) (i + 1) = 1 / 4 := by
    intro i
    induction i with
    | zero => simp only [fseq]; norm_num
    | succ i ih => rw [fseq, ih, show ((2 : ℕ) : ℝ) * (1 / 4) + 3 / 4 = 5 / 4 by norm_num, show ⌊(5 / 4 : ℝ)⌋ = 1 by norm_num]; norm_num
  exact ⟨by simp only [dseq, fseq]; norm_num, fun i => by rw [dseq, h]; norm_num⟩

/-! ### Theorem F(a), Block 2 -/

/-- Theorem F(a), Block 2, step 1, first case: `δ_i = f'_i - f_i` satisfies `δ_{i+1} = nδ_i + δ_0`. -/
theorem theoremF_a_block2_step1 (n : ℕ) (κ κ' : ℝ) (h : ∀ i, dseq n κ' i = dseq n κ i) (i : ℕ) :
    fseq n κ' (i + 1) - fseq n κ (i + 1) = n * (fseq n κ' i - fseq n κ i) + (fseq n κ' 0 - fseq n κ 0) := by
  have s : ∀ κ i, fseq n κ (i + 1) = n * fseq n κ i + κ - dseq n κ i := fun _ _ => rfl
  rw [s, s, h]; simp only [fseq]; ring

/-- Theorem F(a), Block 2, step 2, second case: `δ_i = f'_i + f_i - 1` satisfies `δ_{i+1} = nδ_i + δ_0`. -/
theorem theoremF_a_block2_step2 (n : ℕ) (κ κ' : ℝ) (h : ∀ i, dseq n κ' i = n - dseq n κ i) (i : ℕ) :
    fseq n κ' (i + 1) + fseq n κ (i + 1) - 1 = n * (fseq n κ' i + fseq n κ i - 1) + (fseq n κ' 0 + fseq n κ 0 - 1) := by
  have s : ∀ κ i, fseq n κ (i + 1) = n * fseq n κ i + κ - dseq n κ i := fun _ _ => rfl
  rw [s, s, h]; simp only [fseq]; push_cast; ring

/-- Theorem F(a), Block 2, step 3: then `δ_i = (1 + n + ⋯ + n^i) δ_0` (numbered from `0`). -/
theorem theoremF_a_block2_step3 {n : ℕ} {δ : ℕ → ℝ} (h : ∀ i, δ (i + 1) = n * δ i + δ 0) (i : ℕ) : δ i = (∑ j ∈ Finset.range (i + 1), (n : ℝ) ^ j) * δ 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [h, ih, Finset.sum_range_succ' _ (i + 1), add_mul, pow_zero, one_mul, ← mul_assoc, Finset.mul_sum]; simp only [pow_succ']

/-- Theorem F(a), Block 2, step 4: `|δ_i| < 1` in both cases, because the fractions lie in `(0,1)`. -/
theorem theoremF_a_block2_step4 {J' : Type*} {N' m' : ℕ} [NeZero N'] (A' : AngleData J' N' n m') (i) : |fseq n (kappa A') i - fseq n (kappa A) i| < 1 ∧
    |fseq n (kappa A') i + fseq n (kappa A) i - 1| < 1 := by
  have b := fseq_mem A i; have b' := fseq_mem A' i
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [b.1, b.2, b'.1, b'.2]

/-- Theorem F(a), Block 2, step 5: "hence `δ_0 = 0`": bounded, but the factors `1 + n + ⋯ + n^i` are not. -/
theorem theoremF_a_block2_step5 {n : ℕ} (hn : 1 ≤ n) {δ : ℕ → ℝ} (h : ∀ i, δ i = (∑ j ∈ Finset.range (i + 1), (n : ℝ) ^ j) * δ 0) (hb : ∀ i, |δ i| < 1) : δ 0 = 0 := by
  by_contra hne
  have hpos : 0 < |δ 0| := abs_pos.2 hne
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / |δ 0|)
  rw [div_lt_iff₀ hpos] at hi
  have h1 : (i : ℝ) ≤ ∑ j ∈ Finset.range (i + 1), (n : ℝ) ^ j := by
    have h2 : ∑ j ∈ Finset.range (i + 1), (1 : ℝ) ≤ ∑ j ∈ Finset.range (i + 1), (n : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => one_le_pow₀ (by exact_mod_cast hn)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2; push_cast at h2; linarith
  have h3 := hb i
  rw [h i, abs_mul, abs_of_nonneg (le_trans (Nat.cast_nonneg i) h1)] at h3
  nlinarith

/-- **Theorem F(a), Block 2** on the way of the text -/
theorem theoremF_a_block2_route {J' : Type*} {N' m' : ℕ} [NeZero N'] (A' : AngleData J' N' n m') :
    ((∀ i, dseq n (kappa A') i = dseq n (kappa A) i) → kappa A' = kappa A) ∧
    ((∀ i, dseq n (kappa A') i = n - dseq n (kappa A) i) → kappa A' = 1 - kappa A) := by
  have hn : 1 ≤ n := by have := A.hn; omega
  constructor <;> intro h
  · have := theoremF_a_block2_step5 hn (δ := fun i => fseq n (kappa A') i - fseq n (kappa A) i) (theoremF_a_block2_step3 (theoremF_a_block2_step1 n _ _ h)) fun i => (theoremF_a_block2_step4 A A' i).1
    simp only [fseq] at this; linarith
  · have := theoremF_a_block2_step5 hn (δ := fun i => fseq n (kappa A') i + fseq n (kappa A) i - 1) (theoremF_a_block2_step3 (theoremF_a_block2_step2 n _ _ h)) fun i => (theoremF_a_block2_step4 A A' i).2
    simp only [fseq] at this; linarith

end objects

/-! ### Lemma 6.5(b) -/

theorem act_sg {N : ℕ} (s : Aut N) (l : ZMod N) : act s l = sg N s.1 * l + s.2 := by
  rcases s with ⟨_ | _, r⟩ <;> simp [act, sg]

section induced
variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] {N n m n' m' : ℕ}

omit [CompactSpace J] [T2Space J] [PreconnectedSpace J] in
/-- Lemma 6.5(b), step 1: `Crit` is the only set of `N` points of `J` any two of which disconnect `J`. -/
theorem lemma_6_5_b_step1 {S : GasketSystem J N n m} (H : S.Plane) (Q : Set J) (hQ : Q.ncard = N) :
    (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → CutPair x y) ↔ Q = range S.c := by
  constructor
  · intro h
    exact (cut_clique_card H (P := Q) (by rw [hQ]; exact S.N_ge) h).2 hQ
  · rintro rfl x hx y hy hne; exact crit_cut H hx hy hne

/-- Lemma 6.5(b), step 2: `h(Crit) = Crit'`, `h(J_l) = J'_{εl+r}`. -/
theorem lemma_6_5_b_step2 {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') :
    h '' range S.c = range S'.c ∧ ∃ (b : Bool) (r : ZMod N), ∀ l, h '' range (S.g l) = range (S'.g (sg N b * l + r)) := by
  obtain ⟨σ, hσ⟩ := pieces_canonical H H' h
  refine ⟨(crit_invariant H H' h).2, σ.1, σ.2, fun l => ?_⟩
  rw [hσ, act_sg]

omit [PreconnectedSpace J] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] [T2Space J] [CompactSpace J] in
/-- Lemma 6.5(b), step 3: if `h(J_l) = J'_a`, then `g_l : J → J_l`, `h : J_l → J'_a` and `R' : J'_a → J'` are bijective with continuous inverses
(`R`, `h⁻¹`, `g'_a`), so `R' ∘ h ∘ g_l` is a homeomorphism. -/
theorem lemma_6_5_b_step3 {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') {l a : ZMod N}
    (hl : h '' range (S.g l) = range (S'.g a)) :
    (∀ x, S.R (S.g l x) = x) ∧ (∀ y ∈ range (S.g l), S.g l (S.R y) = y) ∧ (∀ y ∈ range (S'.g a), S'.g a (S'.R y) = y) ∧
      ∃ q : J ≃ₜ J', (∀ x, q x = S'.R (h (S.g l x))) ∧ ∀ y, q.symm y = S.R (h.symm (S'.g a y)) := by
  have m1 : ∀ x, h (S.g l x) ∈ range (S'.g a) := fun x => by rw [← hl]; exact ⟨_, ⟨x, rfl⟩, rfl⟩
  have m2 : ∀ y, h.symm (S'.g a y) ∈ range (S.g l) := fun y => by
    obtain ⟨x, hx, e⟩ : S'.g a y ∈ h '' range (S.g l) := by rw [hl]; exact ⟨y, rfl⟩
    rw [← e, h.symm_apply_apply]; exact hx
  exact ⟨S.R_g l, fun y hy => g_R hy, fun y hy => g_R hy,
    { toFun := fun x => S'.R (h (S.g l x)), invFun := fun y => S.R (h.symm (S'.g a y))
      left_inv := fun x => by change S.R (h.symm (S'.g a (S'.R (h (S.g l x))))) = x; rw [g_R (m1 x), h.symm_apply_apply, S.R_g]
      right_inv := fun y => by change S'.R (h (S.g l (S.R (h.symm (S'.g a y))))) = y; rw [g_R (m2 y), h.apply_symm_apply, S'.R_g]
      continuous_toFun := H'.hR.comp (h.continuous.comp (H.hg l)), continuous_invFun := H.hR.comp (h.symm.continuous.comp (H'.hg a)) }, fun _ => rfl, fun _ => rfl⟩

omit [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J] in
/-- Lemma 6.5(b), step 4: `c_l` is the common point of `J_{l-1}` and `J_l`. -/
theorem lemma_6_5_b_step4 (S : GasketSystem J N n m) (l : ZMod N) : range (S.g (l - 1)) ∩ range (S.g l) = {S.c l} := by
  have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    rcases common_point (by simp) h1 h2 with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · exfalso; apply two_ne (S := S); linear_combination -e
  · rintro rfl; exact ⟨by simpa using c_mem_left (S := S) (l - 1), c_mem_right l⟩

omit [CompactSpace J] [T2Space J] [PreconnectedSpace J] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] in
/-- Lemma 6.5(b), step 5: so `h` maps `c_l` to `c'_a` for `ε = 1` and to `c'_{a+1}` for `ε = -1`, and `c_{l+1}` to the other one; here `a = εl + r`. Proved from step 4 only. -/
theorem lemma_6_5_b_step5 {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'} (h : J ≃ₜ J') {b : Bool} {r : ZMod N}
    (hl : ∀ l, h '' range (S.g l) = range (S'.g (sg N b * l + r))) (l a : ZMod N) (ha : a = sg N b * l + r) :
    (b = true → h (S.c l) = S'.c a ∧ h (S.c (l + 1)) = S'.c (a + 1)) ∧ (b = false → h (S.c l) = S'.c (a + 1) ∧ h (S.c (l + 1)) = S'.c a) := by
  have key : ∀ l, h (S.c l) = if b then S'.c (sg N b * l + r) else S'.c (sg N b * l + r + 1) := by
    intro l
    have h1 : h (S.c l) ∈ range (S'.g (sg N b * (l - 1) + r)) ∩ range (S'.g (sg N b * l + r)) := by
      rw [← hl, ← hl, ← image_inter h.injective, lemma_6_5_b_step4]; exact mem_image_of_mem _ rfl
    cases b
    · simp only [sg, if_false, Bool.false_eq_true] at h1 ⊢
      have := lemma_6_5_b_step4 S' (-1 * l + r + 1)
      rw [add_sub_cancel_right] at this
      rw [show -1 * (l - 1) + r = -1 * l + r + 1 by ring, inter_comm, this] at h1; exact h1
    · simp only [sg, if_true] at h1 ⊢
      rw [show 1 * (l - 1) + r = 1 * l + r - 1 by ring, lemma_6_5_b_step4] at h1; exact h1
  subst ha
  constructor <;> rintro rfl <;> rw [key, key] <;> simp only [sg, if_true, if_false, Bool.false_eq_true]
  · exact ⟨trivial, by congr 1; ring⟩
  · exact ⟨trivial, by congr 1; ring⟩

omit [CompactSpace J] [T2Space J] [PreconnectedSpace J] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] in
/-- **Lemma 6.5(b)** on the way of the text, from the steps 2 to 5 (the values of `h_l` at `v_l`, `v_{l+1}`) -/
theorem lemma_6_5_b_route_values {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'} (h : J ≃ₜ J') {b : Bool} {r : ZMod N}
    (hl : ∀ l, h '' range (S.g l) = range (S'.g (sg N b * l + r))) (l a : ZMod N) (ha : a = sg N b * l + r) (q : J ≃ₜ J') (hq : ∀ x, q x = S'.R (h (S.g l x))) :
    (∀ y ∈ range (S.g l), q (S.R y) = S'.R (h y)) ∧
      (b = true → q (S.v l) = S'.v a ∧ q (S.v (l + 1)) = S'.v (a + 1)) ∧ (b = false → q (S.v l) = S'.v (a + 1) ∧ q (S.v (l + 1)) = S'.v a) := by
  have h1 : ∀ y ∈ range (S.g l), q (S.R y) = S'.R (h y) := fun y hy => by rw [hq, g_R hy]
  have e1 : q (S.v l) = S'.R (h (S.c l)) := h1 _ (c_mem_right l)
  have e2 : q (S.v (l + 1)) = S'.R (h (S.c (l + 1))) := h1 _ (c_mem_left l)
  obtain ⟨p1, p2⟩ := lemma_6_5_b_step5 h hl l a ha
  exact ⟨h1, fun hb => ⟨by rw [e1, (p1 hb).1]; rfl, by rw [e2, (p1 hb).2]; rfl⟩, fun hb => ⟨by rw [e1, (p2 hb).1]; rfl, by rw [e2, (p2 hb).2]; rfl⟩⟩

/-- **Lemma 6.5(b)**, complete, on the way of the text (`N = N'` and the first part are Lemma 6.5(a)); the statement is that of `Blocks.induced`. -/
theorem lemma_6_5_b_route {N n m N' n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N' n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') :
    N = N' ∧ h '' range S.c = range S'.c ∧ ∃ (b : Bool) (r : ZMod N'), ∀ l : ℤ, h '' range (S.g l) = range (S'.g (sg N' b * l + r)) ∧
      ∃ hl : J ≃ₜ J', (∀ x, hl x = S'.R (h (S.g l x))) ∧ (∀ y ∈ range (S.g l), hl (S.R y) = S'.R (h y)) ∧
        ∀ a, a = sg N' b * l + r →
          (b = true → hl (S.v l) = S'.v a ∧ hl (S.v (l + 1)) = S'.v (a + 1)) ∧
          (b = false → hl (S.v l) = S'.v (a + 1) ∧ hl (S.v (l + 1)) = S'.v a) := by
  obtain rfl := (crit_invariant H H' h).1
  obtain ⟨hC, b, r, hb⟩ := lemma_6_5_b_step2 H H' h
  refine ⟨rfl, hC, b, r, fun l => ⟨hb l, ?_⟩⟩
  obtain ⟨-, -, -, q, hq, -⟩ := lemma_6_5_b_step3 H H' h (hb l)
  exact ⟨q, hq, (lemma_6_5_b_route_values h hb l _ rfl q hq).1, fun a ha => (lemma_6_5_b_route_values h hb l a ha q hq).2⟩

/-- The signs `ε(h)` and the maps `h_l` for all `h` at once, from the steps 2 to 5 of `lemma_6_5_b`. -/
theorem route_tree {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) :
    ∃ (σ : (J ≃ₜ J') → Aut N) (ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')), Tree S S' σ ch := by
  choose b r hb using fun h => (lemma_6_5_b_step2 H H' h).2
  choose q hq using fun h l => (lemma_6_5_b_step3 H H' h (hb h l)).2.2.2
  have k := fun h l => (lemma_6_5_b_route_values h (hb h) l _ rfl (q h l) (hq h l).1).2
  refine ⟨fun h => (b h, r h), q, fun h l => by rw [hb, act_sg], fun h l => (hq h l).1, fun h l => ?_, fun h l => ?_⟩
  · rw [cor_eq, act_sg]
    cases e : b h
    · rw [((k h l).2 e).1]; simp [e]
    · rw [((k h l).1 e).1]; simp [e]
  · rw [cor_succ, cor_eq, act_sg]
    cases e : b h
    · rw [((k h l).2 e).2]; simp [e, sg]
    · rw [((k h l).1 e).2]; simp [e, sg]

end induced

section tree
variable {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J']
variable {N n m n' m' : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n' m'} {σ : (J ≃ₜ J') → Aut N} {ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')}
  (T : Tree A.toSystem A'.toSystem σ ch)

/-- the maps `h_w`, built up letter by letter -/
def hw (_ : Tree A.toSystem A'.toSystem σ ch) (h : J ≃ₜ J') : List (ZMod N) → (J ≃ₜ J')
  | [] => h
  | l :: w => hw ‹_› (ch h l) w

include T

/-- The maps `h_w`: `h_w = R'^{|w|} ∘ h ∘ G_w`, `h_{wl} = (h_w)_l`, and the maps `h_w` with `w ≠ ∅` are derived. -/
theorem lemma_6_5_b_step6 (h : J ≃ₜ J') : (∀ w x, hw T h w x = A'.toSystem.R^[w.length] (h (A.toSystem.G w x))) ∧ (∀ w l, hw T h (w ++ [l]) = ch (hw T h w) l) ∧
    ∀ w, w ≠ [] → Derived T (hw T h w) := by
  have h2 : ∀ (w : List (ZMod N)) (h : J ≃ₜ J') l, hw T h (w ++ [l]) = ch (hw T h w) l := by
    intro w
    induction w with
    | nil => intro h l; rfl
    | cons a w ih => intro h l; exact ih _ l
  refine ⟨fun w => ?_, fun w l => h2 w h l, fun w hne => ?_⟩
  · induction w generalizing h with
    | nil => intro x; rfl
    | cons a w ih => intro x; change hw T (ch h a) w x = _; rw [ih, T.res]; rfl
  · obtain ⟨w, l, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hne
    rw [List.concat_eq_append, h2]; exact ⟨_, _, rfl⟩

/-! ### Differences of indices, and Theorem F(a), Block 3 -/

/-- Differences of indices, step 1: `ix'(h(y)) = ε(h) ix(y) + r`. -/
theorem index_diff_step1 (h : J ≃ₜ J') : ∃ r : ZMod N, ∀ y, y ∉ range A.toSystem.c → ix A'.toSystem (h y) = sg N (σ h).1 * ix A.toSystem y + r :=
  ⟨(σ h).2, fun y hy => by rw [ix_map T h hy, act_sg]⟩

/-- **Differences of indices** on the way of the text -/
theorem index_diff_route (h : J ≃ₜ J') {y z : J} (hy : y ∉ range A.toSystem.c) (hz : z ∉ range A.toSystem.c) :
    ix A'.toSystem (h y) - ix A'.toSystem (h z) = sg N (σ h).1 * (ix A.toSystem y - ix A.toSystem z) := by
  obtain ⟨r, hr⟩ := index_diff_step1 T h
  rw [hr y hy, hr z hz]; ring

/-- Theorem F(a), Block 3, step 1: `h_l` carries `R(y)` to `R'(h(y))` and the ends `v_l`, `v_{l+1}` to the two ends `v'_a`, `v'_{a+1}`, where `J'_a = h(J_l)`. -/
theorem theoremF_a_block3_step1 (h : J ≃ₜ J') (l : ZMod N) : (∀ y ∈ range (A.toSystem.g l), ch h l (A.toSystem.R y) = A'.toSystem.R (h y)) ∧
    ((σ h).1 = true → ch h l (A.toSystem.v l) = A'.toSystem.v (act (σ h) l) ∧ ch h l (A.toSystem.v (l + 1)) = A'.toSystem.v (act (σ h) l + 1)) ∧
    ((σ h).1 = false → ch h l (A.toSystem.v l) = A'.toSystem.v (act (σ h) l + 1) ∧ ch h l (A.toSystem.v (l + 1)) = A'.toSystem.v (act (σ h) l)) :=
  lemma_6_5_b_route_values h (b := (σ h).1) (r := (σ h).2) (fun l => by rw [T.im, act_sg]) l _ (act_sg _ _) _ (T.res h l)

/-- Theorem F(a), Block 3, step 2: seen from `v_l`, the points `v_{l+1}` and `R(y)` are `n` and `d` steps away; seen from `h_l(v_l)`, their images are `ε(h)n'` and `ε(h)D` steps away. -/
theorem theoremF_a_block3_step2 (h : J ≃ₜ J') {l : ZMod N} :
    ix A.toSystem (A.toSystem.v (l + 1)) - ix A.toSystem (A.toSystem.v l) = n ∧
    ix A'.toSystem (ch h l (A.toSystem.v (l + 1))) - ix A'.toSystem (ch h l (A.toSystem.v l)) = sg N (σ h).1 * n' ∧
    ∀ y ∈ range (A.toSystem.g l), y ∈ A.toSystem.PC → h y ∈ A'.toSystem.PC →
      ix A.toSystem (A.toSystem.R y) - ix A.toSystem (A.toSystem.v l) = digit A y ∧
      ix A'.toSystem (ch h l (A.toSystem.R y)) - ix A'.toSystem (ch h l (A.toSystem.v l)) = sg N (σ h).1 * rd n' (σ h).1 (digit A' (h y)) := by
  obtain ⟨e0, e1, e2⟩ := theoremF_a_block3_step1 T h l
  have s' := (theoremF_a_block1_route A').2.2.1 (act (σ h) l)
  refine ⟨(theoremF_a_block1_route A).2.2.1 l, ?_, fun y hl hy hy' => ?_⟩
  · cases hb : (σ h).1 <;> simp only [sg, if_true, if_false, Bool.false_eq_true]
    · rw [(e2 hb).1, (e2 hb).2, ← s']; ring
    · rw [(e1 hb).1, (e1 hb).2, s']; ring
  · obtain ⟨f, hf⟩ := exists_onArc A hl (PC_β A hy) (PC_orbit hy 0)
    have hl' : h y ∈ range (A'.toSystem.g (act (σ h) l)) := by rw [← T.im]; exact mem_image_of_mem _ hl
    obtain ⟨f', hf'⟩ := exists_onArc A' hl' (PC_β A' hy') (PC_orbit hy' 0)
    have d1 := (theoremF_a_block1_route_image A hf (PC_orbit hy 1)).2.1
    have d2 := (theoremF_a_block1_route_image A' hf' (PC_orbit hy' 1)).2.1
    rw [← digit_eq A hf] at d1; rw [← digit_eq A' hf'] at d2
    refine ⟨d1, ?_⟩
    rw [e0 y hl]
    cases hb : (σ h).1 <;> simp only [rd, sg, if_true, if_false, Bool.false_eq_true]
    · rw [(e2 hb).1]; push_cast; rw [← d2, ← s']; ring
    · rw [(e1 hb).1, d2]; ring

/-- Theorem F(a), Block 3, step 3: by `index_diff` for `h_l`, `ε(h)n' ≡ ε(h_l)n` and `ε(h)D ≡ ε(h_l)d`. -/
theorem theoremF_a_block3_step3 (h : J ≃ₜ J') {l : ZMod N} : sg N (σ h).1 * (n' : ZMod N) = sg N (σ (ch h l)).1 * n ∧
    ∀ y ∈ range (A.toSystem.g l), y ∈ A.toSystem.PC → h y ∈ A'.toSystem.PC →
      sg N (σ h).1 * (rd n' (σ h).1 (digit A' (h y)) : ZMod N) = sg N (σ (ch h l)).1 * digit A y := by
  obtain ⟨a, b, c⟩ := theoremF_a_block3_step2 T h (l := l)
  have hv : ∀ j, A.toSystem.v j ∉ range A.toSystem.c := fun j => v_orbit j 0
  refine ⟨by rw [← b, index_diff_route T _ (hv _) (hv _), a], fun y hl hy hy' => ?_⟩
  obtain ⟨c1, c2⟩ := c y hl hy hy'
  have e := index_diff_route T (ch h l) (y := A.toSystem.R y) (z := A.toSystem.v l) (PC_orbit hy 1) (hv _)
  rw [← c2, e, c1]

/-- **Theorem F(a), Block 3** on the way of the text -/
theorem theoremF_a_block3_route (h : J ≃ₜ J') {l : ZMod N} : (n' : ZMod N) = sg N ((σ h).1 == (σ (ch h l)).1) * n ∧
    ∀ y ∈ range (A.toSystem.g l), y ∈ A.toSystem.PC → h y ∈ A'.toSystem.PC →
      (rd n' (σ h).1 (digit A' (h y)) : ZMod N) = sg N ((σ h).1 == (σ (ch h l)).1) * digit A y := by
  obtain ⟨a, b⟩ := theoremF_a_block3_step3 T h (l := l)
  refine ⟨?_, fun y hl hy hy' => ?_⟩
  · rw [sg_mul, mul_assoc, ← a, ← mul_assoc, sg_sq, one_mul]
  · rw [sg_mul, mul_assoc, ← b y hl hy hy', ← mul_assoc, sg_sq, one_mul]

end tree

/-! ### Theorem F(a), Block 4 -/

section count
variable {N n m n' m' : ℕ} (hN : N = n + m) (hN' : N = n' + m') (hn : 1 ≤ n) (hm : 1 ≤ m) (hn' : 1 ≤ n') (hm' : 1 ≤ m') {d D : ℤ}
  (h0 : 0 ≤ d) (h1 : d ≤ n) (h2 : 0 ≤ D) (h3 : D ≤ n')
include hN hN' hn hm hn' hm'

include h0 h1 h2 h3 in
omit hn hn' in
/-- Theorem F(a), Block 4, step 1: all four numbers lie in `{0, …, N-1}`, where congruent means equal. -/
theorem theoremF_a_block4_step1 : (∀ a ∈ ({(n : ℤ), (n' : ℤ), d, D} : Set ℤ), 0 ≤ a ∧ a < N) ∧
    ∀ a b : ℤ, 0 ≤ a → a < N → 0 ≤ b → b < N → (a : ZMod N) = b → a = b := by
  refine ⟨?_, fun a b _ _ _ _ h => int_eq h (by omega) (by omega)⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  rintro a (rfl | rfl | rfl | rfl) <;> constructor <;> omega

/-- Theorem F(a), Block 4, step 2: for `η = -1`, `n + n' ≡ 0` and `0 < n + n' < 2N`, so `n + n' = N`. -/
theorem theoremF_a_block4_step2 (e : (n' : ZMod N) = -n) : ((n + n' : ℕ) : ZMod N) = 0 ∧ 0 < n + n' ∧ n + n' < 2 * N ∧ n + n' = N := by
  have a : ((n + n' : ℕ) : ZMod N) = 0 := by push_cast; rw [e]; ring
  refine ⟨a, by omega, by omega, ?_⟩
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 a
  have k1 : k < 2 := by by_contra hc; have := Nat.mul_le_mul_left N (not_lt.1 hc); omega
  have k0 : k ≠ 0 := by rintro rfl; omega
  obtain rfl : k = 1 := by omega
  omega

include h0 h1 h2 h3 in
/-- Theorem F(a), Block 4, step 3: `d + D` is a multiple of `N` with `0 ≤ d + D ≤ n + n' = N`, so it is `0` or `N`; this means `(0,0)` or `(n,n')`. -/
theorem theoremF_a_block4_step3 (e : (n' : ZMod N) = -n) (e' : (D : ZMod N) = -d) : (N : ℤ) ∣ d + D ∧ d + D ≤ n + n' ∧ (d + D = 0 ∨ d + D = N) ∧
    (d + D = 0 → d = 0 ∧ D = 0) ∧ (d + D = N → d = n ∧ D = n') := by
  have a := (theoremF_a_block4_step2 hN hN' hn hm hn' hm' e).2.2.2
  have b : (N : ℤ) ∣ d + D := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; rw [e']; ring)
  refine ⟨b, by omega, ?_, fun _ => by omega, fun _ => by omega⟩
  obtain ⟨k, hk⟩ := b
  have hNp : (0 : ℤ) < N := by omega
  have k0 : 0 ≤ k := by by_contra hc; have := mul_neg_of_pos_of_neg hNp (not_le.1 hc); omega
  have k1 : k ≤ 1 := by by_contra hc; have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ k by omega) hNp.le; omega
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · left; simpa using hk
  · right; simpa using hk

include h0 h1 h2 h3 in
/-- **Theorem F(a), Block 4** on the way of the text -/
theorem theoremF_a_block4_route {η : Bool} (e1 : (n' : ZMod N) = sg N η * n) (e2 : (D : ZMod N) = sg N η * d) :
    (η = true → n' = n ∧ D = d) ∧ (η = false → n' = m ∧ (d = 0 ∧ D = 0 ∨ d = n ∧ D = n')) := by
  constructor <;> rintro rfl <;> simp only [sg, if_true, if_false, Bool.false_eq_true, one_mul, neg_mul] at e1 e2
  · obtain ⟨a, b⟩ := theoremF_a_block4_step1 hN hN' hm hm' h0 h1 h2 h3
    have x1 := a n (by simp); have x2 := a n' (by simp); have x3 := a d (by simp); have x4 := a D (by simp)
    exact ⟨by exact_mod_cast b n' n x2.1 x2.2 x1.1 x1.2 (by exact_mod_cast e1), b D d x4.1 x4.2 x3.1 x3.2 e2⟩
  · obtain ⟨-, -, c, d1, d2⟩ := theoremF_a_block4_step3 hN hN' hn hm hn' hm' h0 h1 h2 h3 e1 e2
    exact ⟨by have := (theoremF_a_block4_step2 hN hN' hn hm hn' hm' e1).2.2.2; omega, c.imp d1 d2⟩

include h0 h1 in
/-- Theorem F(a), Block 4, step 4: if both signs are possible for the same `d`, then `n' = n`, and both give `D = d`. -/
theorem theoremF_a_block4_step4 (e1 : (n' : ZMod N) = n) (e2 : (n' : ZMod N) = -n) {D₁ D₂ : ℤ} (a0 : 0 ≤ D₁) (a1 : D₁ ≤ n') (b0 : 0 ≤ D₂) (b1 : D₂ ≤ n')
    (f1 : (D₁ : ZMod N) = d) (f2 : (D₂ : ZMod N) = -d) : n' = n ∧ D₁ = d ∧ D₂ = d := by
  obtain ⟨x, y⟩ := (theoremF_a_block4_route hN hN' hn hm hn' hm' h0 h1 a0 a1 (η := true) (by simpa [sg] using e1) (by simpa [sg] using f1)).1 rfl
  obtain ⟨-, z⟩ := (theoremF_a_block4_route hN hN' hn hm hn' hm' h0 h1 b0 b1 (η := false) (by simpa [sg] using e2) (by simpa [sg] using f2)).2 rfl
  exact ⟨x, y, by omega⟩

include h0 h1 in
/-- Theorem F(a), Block 4, step 5: `D` is determined by `d` alone. -/
theorem theoremF_a_block4_step5 {D₁ D₂ : ℤ} (a0 : 0 ≤ D₁) (a1 : D₁ ≤ n') (b0 : 0 ≤ D₂) (b1 : D₂ ≤ n') {η₁ η₂ : Bool}
    (e1 : (n' : ZMod N) = sg N η₁ * n) (e2 : (D₁ : ZMod N) = sg N η₁ * d) (f1 : (n' : ZMod N) = sg N η₂ * n) (f2 : (D₂ : ZMod N) = sg N η₂ * d) : D₁ = D₂ := by
  have p := theoremF_a_block4_route hN hN' hn hm hn' hm' h0 h1 a0 a1 e1 e2
  have q := theoremF_a_block4_route hN hN' hn hm hn' hm' h0 h1 b0 b1 f1 f2
  cases η₁ <;> cases η₂
  · obtain ⟨-, x⟩ := p.2 rfl; obtain ⟨-, y⟩ := q.2 rfl
    rcases x with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases y with ⟨y1, y2⟩ | ⟨y1, y2⟩ <;> omega
  · obtain ⟨-, x, y⟩ := theoremF_a_block4_step4 hN hN' hn hm hn' hm' h0 h1 (by simpa [sg] using f1) (by simpa [sg] using e1) b0 b1 a0 a1 (by simpa [sg] using f2) (by simpa [sg] using e2)
    rw [x, y]
  · obtain ⟨-, x, y⟩ := theoremF_a_block4_step4 hN hN' hn hm hn' hm' h0 h1 (by simpa [sg] using e1) (by simpa [sg] using f1) a0 a1 b0 b1 (by simpa [sg] using e2) (by simpa [sg] using f2)
    rw [x, y]
  · rw [(p.1 rfl).2, (q.1 rfl).2]

end count

/-! ### Theorem F(a), Blocks 5 and 6 -/

section tree
variable {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J']
variable {N n m n' m' : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n' m'} {σ : (J ≃ₜ J') → Aut N} {ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')}
  (T : Tree A.toSystem A'.toSystem σ ch)
include T

/-- "Following an orbit": `u` maps some `v_j` to some `v'_{j'}`; all `u_i` are derived, and `u_i` maps `R^i(v_j)` to `R'^i(v'_{j'})`. -/
theorem step_along {u : J ≃ₜ J'} (hu : Derived T u) : (∃ j j', u (A.toSystem.v j) = A'.toSystem.v j') ∧
    ∀ j j', u (A.toSystem.v j) = A'.toSystem.v j' → ∀ i, Derived T (follow T u j i) ∧
      follow T u j i (A.toSystem.R^[i] (A.toSystem.v j)) = A'.toSystem.R^[i] (A'.toSystem.v j') :=
  ⟨derived_v T hu, fun _ _ h i => follow_orbit T hu h i⟩

/-- the congruences of Theorem F(a), Block 3 along the orbit, with the digits `d_i`, `d'_i`, which do not depend on `u` -/
theorem theoremF_a_block5_step0 {u : J ≃ₜ J'} (hu : Derived T u) {j j'} (h : u (A.toSystem.v j) = A'.toSystem.v j') (i) :
    (n' : ZMod N) = sg N ((σ (follow T u j i)).1 == (σ (follow T u j (i + 1))).1) * n ∧
    (rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) : ZMod N) = sg N ((σ (follow T u j i)).1 == (σ (follow T u j (i + 1))).1) * dseq n (kappa A) i := by
  have ho := (follow_orbit T hu h i).2
  obtain ⟨a, b⟩ := theoremF_a_block3_route T (follow T u j i) (l := ix A.toSystem (A.toSystem.R^[i] (A.toSystem.v j)))
  have b := b _ (mem_ix (v_orbit (S := A.toSystem) j i)).1 ⟨i, j, rfl⟩ (by rw [ho]; exact ⟨i, j', rfl⟩)
  rw [ho, (digits A j i).2, (digits A' j' i).2] at b
  exact ⟨a, b⟩

omit T [TopologicalSpace J'] in
theorem rd_mem (i) (b) : 0 ≤ rd n' b (dseq n' (kappa A') i) ∧ rd n' b (dseq n' (kappa A') i) ≤ n' := by
  have := dseq_mem A' i; unfold rd; split <;> omega

/-- Theorem F(a), Block 5, step 1: if all derived homeomorphisms have the same sign, there is nothing to prove. -/
theorem theoremF_a_block5_step1 (hall : ∀ u w, Derived T u → Derived T w → (σ u).1 = (σ w).1) {u : J ≃ₜ J'} (hu : Derived T u) {j j'}
    (h : u (A.toSystem.v j) = A'.toSystem.v j') (i) : (σ (follow T u j (i + 1))).1 = (σ (follow T u j i)).1 :=
  hall _ _ (follow_orbit T hu h (i + 1)).1 (follow_orbit T hu h i).1

/-- Theorem F(a), Block 5, step 2: let `ε(u⁺_i) = 1` and `ε(u⁻_i) = -1`. Then `D` is `d'_i` for `u⁺_i` and `n' - d'_i` for `u⁻_i`; both are determined by `d_i`, so they are equal, and `2d'_i = n'`. -/
theorem theoremF_a_block5_step2 {u w : J ≃ₜ J'} (hu : Derived T u) (hw : Derived T w) {j j' q q'} (h : u (A.toSystem.v j) = A'.toSystem.v j') (h' : w (A.toSystem.v q) = A'.toSystem.v q') {i}
    (h1 : (σ (follow T u j i)).1 = true) (h2 : (σ (follow T w q i)).1 = false) :
    rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = dseq n' (kappa A') i ∧ rd n' (σ (follow T w q i)).1 (dseq n' (kappa A') i) = n' - dseq n' (kappa A') i ∧
      dseq n' (kappa A') i = n' - dseq n' (kappa A') i ∧ 2 * dseq n' (kappa A') i = n' := by
  have hn := A.hn; have hm := A.hm; have hn' := A'.hn; have hm' := A'.hm
  obtain ⟨a1, a2⟩ := theoremF_a_block5_step0 T hu h i; obtain ⟨b1, b2⟩ := theoremF_a_block5_step0 T hw h' i
  have m1 := rd_mem (A' := A') i (σ (follow T u j i)).1; have m2 := rd_mem (A' := A') i (σ (follow T w q i)).1
  have e := theoremF_a_block4_step5 A.hN A'.hN (by omega) (by omega) (by omega) (by omega) (dseq_mem A i).1 (dseq_mem A i).2 m1.1 m1.2 m2.1 m2.2 a1 a2 b1 b2
  have r1 : rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = dseq n' (kappa A') i := by rw [h1]; rfl
  have r2 : rd n' (σ (follow T w q i)).1 (dseq n' (kappa A') i) = n' - dseq n' (kappa A') i := by rw [h2]; rfl
  rw [r1, r2] at e
  exact ⟨r1, r2, e, by omega⟩

/-- Theorem F(a), Block 5, step 3: a change of sign at the step `i` needs `D ∈ {0, n'}`, hence `d'_i ∈ {0, n'}`. -/
theorem theoremF_a_block5_step3 {u : J ≃ₜ J'} (hu : Derived T u) {j j'} (h : u (A.toSystem.v j) = A'.toSystem.v j') {i}
    (hc : (σ (follow T u j (i + 1))).1 ≠ (σ (follow T u j i)).1) :
    (rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = 0 ∨ rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = n') ∧
      (dseq n' (kappa A') i = 0 ∨ dseq n' (kappa A') i = n') := by
  have hn := A.hn; have hm := A.hm; have hn' := A'.hn; have hm' := A'.hm
  obtain ⟨a1, a2⟩ := theoremF_a_block5_step0 T hu h i
  have m1 := rd_mem (A' := A') i (σ (follow T u j i)).1
  have := ((theoremF_a_block4_route A.hN A'.hN (by omega) (by omega) (by omega) (by omega) (dseq_mem A i).1 (dseq_mem A i).2 m1.1 m1.2 a1 a2).2
    (by simpa using fun e => hc e.symm)).2
  have k : rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = 0 ∨ rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = n' := this.imp And.right And.right
  refine ⟨k, ?_⟩
  unfold rd at k; split at k <;> omega

/-- Theorem F(a), Block 5, step 4: `n'/2` is neither `0` nor `n'`, so neither sign changes; by induction the signs stay different for ever, and `d'_i = n'/2` for all `i`. -/
theorem theoremF_a_block5_step4 {u w : J ≃ₜ J'} (hu : Derived T u) (hw : Derived T w) {j j' q q'} (h : u (A.toSystem.v j) = A'.toSystem.v j') (h' : w (A.toSystem.v q) = A'.toSystem.v q')
    (h1 : (σ u).1 = true) (h2 : (σ w).1 = false) (i) : (σ (follow T u j i)).1 = true ∧ (σ (follow T w q i)).1 = false ∧ 2 * dseq n' (kappa A') i = n' := by
  have hn' := A'.hn
  have key : ∀ i, (σ (follow T u j i)).1 = true ∧ (σ (follow T w q i)).1 = false := by
    intro i
    induction i with
    | zero => exact ⟨h1, h2⟩
    | succ i ih =>
      have e := (theoremF_a_block5_step2 T hu hw h h' ih.1 ih.2).2.2.2
      refine ⟨?_, ?_⟩
      · rw [← ih.1]; by_contra hc; have := (theoremF_a_block5_step3 T hu h hc).2; omega
      · rw [← ih.2]; by_contra hc; have := (theoremF_a_block5_step3 T hw h' hc).2; omega
  exact ⟨(key i).1, (key i).2, (theoremF_a_block5_step2 T hu hw h h' (key i).1 (key i).2).2.2.2⟩

/-- **Theorem F(a), Block 5** on the way of the text -/
theorem theoremF_a_block5_route {u : J ≃ₜ J'} (hu : Derived T u) {j j'} (h : u (A.toSystem.v j) = A'.toSystem.v j') (i) :
    (σ (follow T u j (i + 1))).1 = (σ (follow T u j i)).1 := by
  have hn' := A'.hn
  by_cases hall : ∀ u w, Derived T u → Derived T w → (σ u).1 = (σ w).1
  · exact theoremF_a_block5_step1 T hall hu h i
  · obtain ⟨p, w, hp, hw, h1, h2⟩ : ∃ p w, Derived T p ∧ Derived T w ∧ (σ p).1 = true ∧ (σ w).1 = false := by
      push Not at hall
      obtain ⟨p, w, hp, hw, hne⟩ := hall
      cases a : (σ p).1 <;> cases b : (σ w).1 <;> rw [a, b] at hne
      · exact absurd rfl hne
      · exact ⟨w, p, hw, hp, b, a⟩
      · exact ⟨p, w, hp, hw, a, b⟩
      · exact absurd rfl hne
    obtain ⟨a, a', ha⟩ := derived_v T hp
    obtain ⟨b, b', hb⟩ := derived_v T hw
    by_contra hc
    have e := (theoremF_a_block5_step4 T hp hw ha hb h1 h2 i).2.2
    have := (theoremF_a_block5_step3 T hu h hc).2
    omega

/-- Theorem F(a), Block 6, step 1: `η = 1` at every step, so `n' = n`, `m' = m`, and `D = d_i` for all `i`. -/
theorem theoremF_a_block6_step1 {u : J ≃ₜ J'} (hu : Derived T u) {j j'} (h : u (A.toSystem.v j) = A'.toSystem.v j') (i) :
    (σ (follow T u j i)).1 = (σ u).1 ∧ n' = n ∧ m' = m ∧ rd n' (σ u).1 (dseq n' (kappa A') i) = dseq n (kappa A) i := by
  have hn := A.hn; have hm := A.hm; have hn' := A'.hn; have hm' := A'.hm
  have hs : ∀ i, (σ (follow T u j i)).1 = (σ u).1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [theoremF_a_block5_route T hu h, ih]
  obtain ⟨a1, a2⟩ := theoremF_a_block5_step0 T hu h i
  have m1 := rd_mem (A' := A') i (σ (follow T u j i)).1
  obtain ⟨x, y⟩ := (theoremF_a_block4_route A.hN A'.hN (by omega) (by omega) (by omega) (by omega) (dseq_mem A i).1 (dseq_mem A i).2 m1.1 m1.2 a1 a2).1 (by rw [theoremF_a_block5_route T hu h]; simp)
  have e := A.hN; have e' := A'.hN
  rw [hs] at y
  exact ⟨hs i, x, by omega, y⟩

/-- Theorem F(a), Block 6, step 2: `ε(u) = 1` says `d'_i = d_i` for all `i`, and `ε(u) = -1` says `d'_i = n - d_i` for all `i`. -/
theorem theoremF_a_block6_step2 {u : J ≃ₜ J'} (hu : Derived T u) : ((σ u).1 = true → ∀ i, dseq n' (kappa A') i = dseq n (kappa A) i) ∧
    ((σ u).1 = false → ∀ i, dseq n' (kappa A') i = n - dseq n (kappa A) i) := by
  obtain ⟨j, j', h⟩ := derived_v T hu
  constructor <;> intro hb i <;> obtain ⟨-, x, -, y⟩ := theoremF_a_block6_step1 T hu h i <;> rw [hb] at y <;> simp only [rd, if_true, if_false, Bool.false_eq_true] at y <;> omega

/-- **Theorem F(a), Block 6** on the way of the text -/
theorem theoremF_a_block6_route_equal (h : J ≃ₜ J') : (n' = n ∧ m' = m) ∧ (kappa A' = kappa A ∨ kappa A' = 1 - kappa A) := by
  have hu : Derived T (ch h 0) := ⟨h, 0, rfl⟩
  obtain ⟨j, j', hj⟩ := derived_v T hu
  obtain ⟨-, rfl, rfl, -⟩ := theoremF_a_block6_step1 T hu hj 0
  obtain ⟨a, b⟩ := theoremF_a_block6_step2 T hu
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  cases hb : (σ (ch h 0)).1
  · exact Or.inr ((theoremF_a_block2_route A A').2 (b hb))
  · exact Or.inl ((theoremF_a_block2_route A A').1 (a hb))

end tree

/-- **Theorem F(a), Block 6**, complete: `N` and `N'` are not assumed to be equal; the statement is that of `Blocks.theoremF_a_block6`. -/
theorem theoremF_a_block6_route {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
    [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] {N n m N' n' m' : ℕ} [NeZero N] [NeZero N'] (A : AngleData J N n m) (A' : AngleData J' N' n' m')
    (H : A.toSystem.Plane) (H' : A'.toSystem.Plane) (h : J ≃ₜ J') : (n' = n ∧ m' = m) ∧ (kappa A' = kappa A ∨ kappa A' = 1 - kappa A) := by
  obtain rfl := (lemma_6_5_b_route H H' h).1
  obtain ⟨σ, ch, T⟩ := route_tree H H'
  exact theoremF_a_block6_route_equal T h

/-- The statements proved on the way of the text are literally those of `Blocks.lean`. -/
example : @theoremF_a_block1_route = @Blocks.theoremF_a_block1 ∧ @theoremF_a_block2_route = @Blocks.theoremF_a_block2 ∧ @lemma_6_5_b_route = @Blocks.induced ∧ @theoremF_a_block6_route = @Blocks.theoremF_a_block6 := ⟨rfl, rfl, rfl, rfl⟩

/-- **The signs for `n ≠ m`** on the way of the text: `η = -1` would give `2n ≡ 0`, hence `n = m`, since `0 < 2n < 2N`. -/
theorem signs_agree_route {J : Type*} [TopologicalSpace J] {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {σ : (J ≃ₜ J) → Aut N} {ch : (J ≃ₜ J) → ZMod N → (J ≃ₜ J)}
    (T : Tree A.toSystem A.toSystem σ ch) (h : J ≃ₜ J) (l) :
    (((σ (ch h l)).1 ≠ (σ h).1) → ((2 * n : ℕ) : ZMod N) = 0) ∧ (((2 * n : ℕ) : ZMod N) = 0 → n = m) ∧ (n ≠ m → (σ (ch h l)).1 = (σ h).1) := by
  have hn := A.hn; have hm := A.hm; have hN := A.hN
  have h1 : (σ (ch h l)).1 ≠ (σ h).1 → ((2 * n : ℕ) : ZMod N) = 0 := fun hc => by
    have e := (theoremF_a_block3_route T h (l := l)).1
    rw [show ((σ h).1 == (σ (ch h l)).1) = false by simpa using fun e => hc e.symm] at e
    simp only [sg, if_false, Bool.false_eq_true] at e
    push_cast; linear_combination e
  have h2 : ((2 * n : ℕ) : ZMod N) = 0 → n = m := fun e => by
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 e
    have k1 : k < 2 := by by_contra hc; have := Nat.mul_le_mul_left N (not_lt.1 hc); omega
    have k0 : k ≠ 0 := by rintro rfl; omega
    obtain rfl : k = 1 := by omega
    omega
  exact ⟨h1, h2, fun hnm => by by_contra hc; exact hnm (h2 (h1 hc))⟩

/-- **The sign `-1` and `κ = 1/2`** on the way of the text: `d_i = n - d_i` for all `i`, then `κ = 1 - κ` by Theorem F(a), Block 2. -/
theorem kappa_half_route {J : Type*} [TopologicalSpace J] {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {σ : (J ≃ₜ J) → Aut N} {ch : (J ≃ₜ J) → ZMod N → (J ≃ₜ J)}
    (T : Tree A.toSystem A.toSystem σ ch) {u : J ≃ₜ J} (hu : Derived T u) (hs : (σ u).1 = false) :
    (∀ i, dseq n (kappa A) i = n - dseq n (kappa A) i) ∧ kappa A = 1 - kappa A ∧ kappa A = 1 / 2 := by
  have a := (theoremF_a_block6_step2 T hu).2 hs
  have b := (theoremF_a_block2_route A A).2 a
  exact ⟨a, b, by linarith⟩

/-- The example after (7.1): Julia sets with `κ = 1/2` and `κ = 1/4` are not homeomorphic. -/
theorem ex_not_homeo {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
    [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] {N n m N' n' m' : ℕ} [NeZero N] [NeZero N'] (A : AngleData J N n m) (A' : AngleData J' N' n' m')
    (H : A.toSystem.Plane) (H' : A'.toSystem.Plane) (h1 : kappa A = 1 / 2) (h2 : kappa A' = 1 / 4) : IsEmpty (J ≃ₜ J') := by
  refine ⟨fun h => ?_⟩
  have := (theoremF_a_block6_route A A' H H' h).2
  rw [h1, h2] at this; norm_num at this

end Gasket.BlocksReasons

