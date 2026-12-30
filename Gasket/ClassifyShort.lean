import Gasket.Classify

/-!
# A second proof of the classification, with the exponents

The proof by digits. It treats `n = m` and `n ≠ m` together, gives also `(n', m') = (n, m)` under hypothesis (G), and does not use `Track`.
-/

namespace Gasket

open GasketSystem Set Function

/-- `±1` -/
def sg (N : ℕ) (b : Bool) : ZMod N := if b then 1 else -1

theorem cor_eq {N : ℕ} (s : Aut N) (l : ZMod N) : cor s l = act s l + if s.1 then 0 else 1 := by
  rcases s with ⟨_ | _, r⟩ <;> simp [cor]

theorem act_add {N : ℕ} (s : Aut N) (l k : ZMod N) : act s (l + k) = act s l + sg N s.1 * k := by
  rcases s with ⟨_ | _, r⟩ <;> simp [act, sg] <;> ring

theorem cor_succ {N : ℕ} (s : Aut N) (l : ZMod N) : cor s (l + 1) = cor s l + sg N s.1 := by
  rw [cor_eq, cor_eq, act_add]; ring

/-- A bounded solution of `δ_{i+1} = n δ_i + δ_0` is `0`. -/
theorem rec_zero {n : ℕ} (hn : 2 ≤ n) {δ : ℕ → ℝ} (hb : ∀ i, |δ i| < 1) (h : ∀ i, δ (i + 1) = n * δ i + δ 0) : δ 0 = 0 := by
  have h1 : ∀ i, δ i = geo n (i + 1) * δ 0 := by
    intro i
    induction i with
    | zero => simp [geo]
    | succ i ih => rw [h, ih, Itin.geo_step]
  by_contra hne
  have hpos : 0 < |δ 0| := abs_pos.2 hne
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / |δ 0|)
  rw [div_lt_iff₀ hpos] at hi
  have h5 := hb i
  rw [h1, abs_mul, Nat.abs_cast] at h5
  have h6 : (i : ℝ) ≤ geo n (i + 1) := by exact_mod_cast (Nat.le_succ i).trans (le_geo (by omega) (i + 1))
  nlinarith

/-- The digits `d_i`, the fractional parts `f_i` and the integer parts `a j i` of the positions of `R^i(v_j)`. -/
structure Digits {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m) (s : ZMod N) (d : ℕ → ℤ) (f : ℕ → ℝ) (a : ZMod N → ℕ → ZMod N) : Prop where
  f_pos : ∀ i, 0 < f i
  f_lt : ∀ i, f i < 1
  kap : ∃ z : ℤ, (z : ZMod N) = s ∧ A.kap = f 0 + z
  d_nonneg : ∀ i, 0 ≤ d i
  d_le : ∀ i, d i ≤ n
  f_succ : ∀ i, f (i + 1) = n * f i + f 0 - d i
  a_zero : ∀ j, a j 0 = s + n * j
  a_succ : ∀ j i, a j (i + 1) = s + n * a j i + d i
  mem : ∀ j i, A.toSystem.R^[i] (A.toSystem.v j) ∈ range (A.toSystem.g (a j i))

theorem exists_digits {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m) : ∃ s d f a, Digits A s d f a := by
  obtain ⟨x, hx, h1⟩ := A.exists_itin
  choose k a1 a2 a3 using hx
  have e : geo n (0 + 1) = 1 := by simp [geo]
  have hstep := fun i => Itin.geo_step (n := n) i A.kap
  have b1 := a2 0; have b2 := a3 0
  rw [e, Nat.cast_one, one_mul] at b1 b2
  have hn : (0 : ℝ) < n := by have := A.hn; exact_mod_cast (by omega : 0 < n)
  have hd : ∀ i, 0 ≤ k (i + 1) - n * k i - k 0 ∧ k (i + 1) - n * k i - k 0 ≤ n := by
    intro i
    have c1 := a2 (i + 1); have c2 := a3 (i + 1)
    rw [hstep] at c1 c2
    have c3 := mul_lt_mul_of_pos_left (a2 i) hn
    have c4 := mul_lt_mul_of_pos_left (a3 i) hn
    have c5 : ((n * k i + k 0 : ℤ) : ℝ) < (k (i + 1) + 1 : ℤ) := by push_cast; linarith
    have c6 : ((k (i + 1) : ℤ) : ℝ) < (n * (k i + 1) + k 0 + 1 : ℤ) := by push_cast; linarith
    have c5' := Int.cast_lt.1 c5
    have c6' := Int.cast_lt.1 c6
    constructor <;> linarith
  refine ⟨k 0, fun i => k (i + 1) - n * k i - k 0, fun i => geo n (i + 1) * A.kap - k i, fun j i => x i + n ^ (i + 1) * j, ?_⟩
  refine ⟨fun i => by linarith [a2 i], fun i => by linarith [a3 i], ⟨k 0, rfl, by rw [e]; push_cast; ring⟩, fun i => (hd i).1, fun i => (hd i).2, ?_, ?_, ?_, h1⟩
  · intro i; (try dsimp only); rw [hstep, e]; push_cast; ring
  · intro j; (try dsimp only); rw [a1]; ring
  · intro j i; (try dsimp only); push_cast; rw [← a1, ← a1]; ring

theorem Digits.congr {J J' : Type*} {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n m} {s s' d d' f f' a a'}
    (D : Digits A s d f a) (D' : Digits A' s' d' f' a') (h : ∀ i, d' i = d i) : ∃ z : ℤ, A'.kap = A.kap + z := by
  have h1 := rec_zero A.hn (δ := fun i => f' i - f i)
    (fun i => by rw [abs_lt]; constructor <;> linarith [D.f_pos i, D.f_lt i, D'.f_pos i, D'.f_lt i])
    (fun i => by (try dsimp only); rw [D.f_succ, D'.f_succ, h]; ring)
  try dsimp only at h1
  obtain ⟨z, -, hz⟩ := D.kap; obtain ⟨z', -, hz'⟩ := D'.kap
  exact ⟨z' - z, by rw [hz, hz']; push_cast; linarith⟩

theorem Digits.congr_neg {J J' : Type*} {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n m} {s s' d d' f f' a a'}
    (D : Digits A s d f a) (D' : Digits A' s' d' f' a') (h : ∀ i, d' i = n - d i) : ∃ z : ℤ, A'.kap = -A.kap + z := by
  have h1 := rec_zero A.hn (δ := fun i => f' i + f i - 1)
    (fun i => by rw [abs_lt]; constructor <;> linarith [D.f_pos i, D.f_lt i, D'.f_pos i, D'.f_lt i])
    (fun i => by (try dsimp only); rw [D.f_succ, D'.f_succ, h]; push_cast; ring)
  try dsimp only at h1
  obtain ⟨z, -, hz⟩ := D.kap; obtain ⟨z', -, hz'⟩ := D'.kap
  exact ⟨z' + z + 1, by rw [hz, hz']; push_cast; linarith⟩

variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- The automorphisms `σ_h` and the restrictions `h_l = R' ∘ h ∘ g_l` of all homeomorphisms `h : J → J'` (Lemma 6.5), with the images of the critical values. -/
structure Tree {N n m n' m' : ℕ} (S : GasketSystem J N n m) (S' : GasketSystem J' N n' m') (σ : (J ≃ₜ J') → Aut N) (ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')) :
    Prop where
  im : ∀ (h : J ≃ₜ J') l, h '' range (S.g l) = range (S'.g (act (σ h) l))
  res : ∀ h l x, ch h l x = S'.R (h (S.g l x))
  v1 : ∀ h l, ch h l (S.v l) = S'.v (cor (σ h) l)
  v2 : ∀ h l, ch h l (S.v (l + 1)) = S'.v (cor (σ h) (l + 1))

theorem exists_tree {N n m n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) : ∃ σ ch, Tree S S' σ ch := by
  choose σ hσ using pieces_canonical H H'
  choose ch h1 h2 h3 using fun h => restrict_homeo H.hg H.hR H'.hg H'.hR h (hσ h)
  exact ⟨σ, ch, hσ, h1, h2, h3⟩

section tree
variable {N n m n' m' : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n' m'} {σ : (J ≃ₜ J') → Aut N} {ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')}
  (T : Tree A.toSystem A'.toSystem σ ch) {s s' d d' f f' a a'} (D : Digits A s d f a) (D' : Digits A' s' d' f' a')
include T

omit [CompactSpace J] [T2Space J] [PreconnectedSpace J] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] in
theorem Tree.piece (h : J ≃ₜ J') {y : J} {y' : J'} {p p'} (hy : y ∈ range (A.toSystem.g p)) (hy' : y' ∈ A'.toSystem.PC) (hp' : y' ∈ range (A'.toSystem.g p'))
    (e : h y = y') : p' = act (σ h) p := by
  have a1 : y' ∈ range (A'.toSystem.g (act (σ h) p)) := by rw [← T.im, ← e]; exact mem_image_of_mem _ hy
  exact mem_X_unique ((PC_mem_X hy').2 hp') ((PC_mem_X hy').2 a1)

include D D'
omit [CompactSpace J] [T2Space J] [PreconnectedSpace J] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- The index of `h(v_l)`, computed with `σ_h` and with `σ_{h_l}` -/
theorem Tree.p1 (q l) : s' + n' * cor (σ q) l = act (σ (ch q l)) (s + n * l) := by
  rw [← D.a_zero, ← D'.a_zero]; exact T.piece _ (D.mem l 0) ⟨0, _, rfl⟩ (D'.mem _ 0) (T.v1 q l)

/-- The index of `h(v_{l+1})`, computed in the same two ways -/
theorem Tree.p2 (q l) : s' + n' * cor (σ q) (l + 1) = act (σ (ch q l)) (s + n * (l + 1)) := by
  rw [← D.a_zero, ← D'.a_zero]; exact T.piece _ (D.mem (l + 1) 0) ⟨0, _, rfl⟩ (D'.mem _ 0) (T.v2 q l)

/-- The signs of `h_w` and `h_{wl}`: `ε_{wl} n ≡ ε_w n'` -/
theorem Tree.sgn (q l) : sg N (σ (ch q l)).1 * n = sg N (σ q).1 * n' := by
  have := T.p2 D D' q l
  rw [cor_succ, show s + n * (l + 1) = s + n * l + n by ring, act_add, ← T.p1 D D'] at this
  linear_combination -this

/-- **The digits along a word**: with `u_0 = w l`, `u_{i+1} = u_i a_i` and the signs `η_i` of `h_{u_i}`; here a homeomorphism `u i` stands for `h_{u_i}` (numbered from `0`). -/
theorem Tree.transfer_word (q l) : ∃ u : ℕ → (J ≃ₜ J'), u 0 = ch q l ∧ (∀ i, u (i + 1) = ch (u i) (a l i)) ∧
    (∀ i, u i (A.toSystem.R^[i] (A.toSystem.v l)) = A'.toSystem.R^[i] (A'.toSystem.v (cor (σ q) l))) ∧
    ∀ i, sg N (σ (u (i + 1))).1 * n = sg N (σ (u i)).1 * n' ∧ (d' i : ZMod N) = sg N (σ (u (i + 1))).1 * d i + if (σ (u i)).1 then 0 else (n' : ZMod N) := by
  let u : ℕ → (J ≃ₜ J') := fun i => Nat.rec (ch q l) (fun i p => ch p (a l i)) i
  have hu : ∀ i, u (i + 1) = ch (u i) (a l i) := fun i => rfl
  have orb : ∀ i, u i (A.toSystem.R^[i] (A.toSystem.v l)) = A'.toSystem.R^[i] (A'.toSystem.v (cor (σ q) l)) := by
    intro i
    induction i with
    | zero => exact T.v1 q l
    | succ i ih => rw [hu, T.res, iterate_succ_apply', g_R (D.mem l i), ih, iterate_succ_apply']
  have hp : ∀ i, a' (cor (σ q) l) i = act (σ (u i)) (a l i) := fun i => T.piece _ (D.mem l i) ⟨i, _, rfl⟩ (D'.mem _ i) (orb i)
  refine ⟨u, rfl, hu, orb, fun i => ⟨T.sgn D D' _ _, ?_⟩⟩
  have e1 := hp (i + 1)
  have e2 := T.p1 D D' (u i) (a l i)
  rw [D.a_succ, act_add, D'.a_succ, hu, ← e2, cor_eq (σ (u i)), ← hp i] at e1
  try dsimp only
  rw [hu]
  by_cases hb : (σ (u i)).1 = true <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at e1 ⊢ <;> linear_combination e1

/-- the same without the words -/
theorem Tree.transfer (q l) : ∃ e : ℕ → Bool, e 0 = (σ (ch q l)).1 ∧ (∀ i, ∃ q' l', e i = (σ (ch q' l')).1) ∧
    ∀ i, sg N (e (i + 1)) * n = sg N (e i) * n' ∧ (d' i : ZMod N) = sg N (e (i + 1)) * d i + if e i then 0 else (n' : ZMod N) := by
  obtain ⟨u, h0, hu, -, h⟩ := T.transfer_word D D' q l
  refine ⟨fun i => (σ (u i)).1, congrArg (fun p => (σ p).1) h0, fun i => ?_, h⟩
  cases i with
  | zero => exact ⟨q, l, congrArg (fun p => (σ p).1) h0⟩
  | succ i => exact ⟨_, _, congrArg (fun p => (σ p).1) (hu i)⟩

end tree

/-- **Transfer**: the signs `e_i` along the orbit of a critical value, for every non-empty word. -/
theorem transfer {N n m n' m' : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n' m'} (H : A.toSystem.Plane) (H' : A'.toSystem.Plane)
    {s s' d d' f f' a a'} (D : Digits A s d f a) (D' : Digits A' s' d' f' a') :
    ∃ (ε : (J ≃ₜ J') → Bool) (ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')), (∀ q l, sg N (ε (ch q l)) * n = sg N (ε q) * n') ∧
      ∀ q l, ∃ e : ℕ → Bool, e 0 = ε (ch q l) ∧ (∀ i, ∃ q' l', e i = ε (ch q' l')) ∧
        ∀ i, sg N (e (i + 1)) * n = sg N (e i) * n' ∧ (d' i : ZMod N) = sg N (e (i + 1)) * d i + if e i then 0 else (n' : ZMod N) := by
  obtain ⟨σ, ch, T⟩ := exists_tree H H'
  exact ⟨fun q => (σ q).1, ch, T.sgn D D', T.transfer D D'⟩

theorem int_eq {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) (h1 : a - b < N) (h2 : b - a < N) : a = b := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  have hN : (0 : ℤ) < N := by omega
  have g1 : (N : ℤ) * q < N * 1 := by linarith
  have g2 : (N : ℤ) * (-1) < N * q := by linarith
  have := lt_of_mul_lt_mul_left g1 hN.le
  have := lt_of_mul_lt_mul_left g2 hN.le
  have : q = 0 := by omega
  subst this; linarith

/-- **The rule for one digit**, for two maps with the same exponents: `d'_i = d_i` or `n - d_i`, and the sign can change only for `d_i ∈ {0, n}` -/
theorem digit_rule {J J' : Type*} {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n m} {s s' d d' f f' a a'}
    (D : Digits A s d f a) (D' : Digits A' s' d' f' a') {b b' : Bool} {i} (h1 : sg N b' * n = sg N b * n)
    (h2 : (d' i : ZMod N) = sg N b' * d i + (if b then 0 else (n : ZMod N))) :
    d' i = (if b then d i else n - d i) ∧ (b' ≠ b → n = m ∧ (d i = 0 ∨ d i = n)) := by
  have hn := A.hn; have hm := A.hm; have hN := A.hN
  have hNz : (N : ZMod N) = 0 := ZMod.natCast_self N
  have d1 := D.d_nonneg i; have d2 := D.d_le i; have d3 := D'.d_nonneg i; have d4 := D'.d_le i
  by_cases hb : b' = b
  · subst hb
    refine ⟨?_, fun h => absurd rfl h⟩
    cases b' <;> simp only [sg, if_true, if_false, Bool.false_eq_true] at h2 ⊢
    · exact int_eq (N := N) (by push_cast; rw [h2]; ring) (by omega) (by omega)
    · exact int_eq (N := N) (by rw [h2]; ring) (by omega) (by omega)
  · have h3 : ((2 * n : ℤ) : ZMod N) = 0 := by
      push_cast
      cases b <;> cases b' <;> simp only [sg, if_true, if_false, Bool.false_eq_true] at h1 hb
      · first | exact absurd rfl hb | exact (hb trivial).elim
      · linear_combination h1
      · linear_combination -h1
      · first | exact absurd rfl hb | exact (hb trivial).elim
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
    have hNn : N = 2 * n := by
      have q1 : 0 < q := by by_contra hc; have : q ≤ 0 := by omega
                            nlinarith
      have q2 : q < 2 := by by_contra hc; have : 2 ≤ q := by omega
                            nlinarith
      have : q = 1 := by omega
      subst this; omega
    have key : d i = 0 ∧ d' i = (if b then 0 else (n : ℤ)) ∨ d i = n ∧ d' i = (if b then (n : ℤ) else 0) := by
      cases b <;> cases b' <;> simp only [sg, if_true, if_false, Bool.false_eq_true] at h2 hb ⊢
      · first | exact absurd rfl hb | exact (hb trivial).elim
      · have h4 : ((n + d i - d' i : ℤ) : ZMod N) = 0 := by push_cast; rw [h2]; ring
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
        have q1 : 0 ≤ q := by by_contra hc; have : q ≤ -1 := by omega
                              nlinarith
        have q2 : q ≤ 1 := by by_contra hc; have : 2 ≤ q := by omega
                              nlinarith
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
      · have h4 : ((d i + d' i : ℤ) : ZMod N) = 0 := by push_cast; rw [h2]; ring
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
        have q1 : 0 ≤ q := by by_contra hc; have : q ≤ -1 := by omega
                              nlinarith
        have q2 : q ≤ 1 := by by_contra hc; have : 2 ≤ q := by omega
                              nlinarith
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
      · first | exact absurd rfl hb | exact (hb trivial).elim
    constructor
    · cases b <;> simp only [if_true, if_false, Bool.false_eq_true] at key ⊢ <;> omega
    · intro _; omega

/-- **The classification, second proof**: under (G), homeomorphic Julia sets have the same exponents, and `κ' = ±κ`. -/
theorem kappa_eq' {N n m n' m' : ℕ} [NeZero N] (A : AngleData J N n m) (A' : AngleData J' N n' m') (H : A.toSystem.Plane) (H' : A'.toSystem.Plane)
    (h : J ≃ₜ J') : (n = n' ∧ m = m') ∧ ((∃ z : ℤ, A'.kap = A.kap + z) ∨ ∃ z : ℤ, A'.kap = -A.kap + z) := by
  obtain ⟨s, d, f, a, D⟩ := exists_digits A
  obtain ⟨s', d', f', a', D'⟩ := exists_digits A'
  obtain ⟨ε, ch, hs, ht⟩ := transfer H H' D D'
  have hn := A.hn; have hm := A.hm; have hN := A.hN; have hn' := A'.hn; have hm' := A'.hm; have hN' := A'.hN
  have hNz : (N : ZMod N) = 0 := ZMod.natCast_self N
  have hexp : n = n' := by
    by_contra hne
    -- `n' = m`
    have hnm : n' = m := by
      have h1 := hs h 0
      cases hb : ε h <;> cases hb' : ε (ch h 0) <;> simp only [hb, hb', sg, if_true, if_false, Bool.false_eq_true] at h1
      · exact absurd (by exact_mod_cast int_eq (N := N) (a := n) (b := n') (by push_cast; linear_combination -h1) (by omega) (by omega)) hne
      · have := int_eq (N := N) (a := n') (b := N - n) (by push_cast; linear_combination h1 - hNz) (by omega) (by omega); omega
      · have := int_eq (N := N) (a := n') (b := N - n) (by push_cast; linear_combination -h1 - hNz) (by omega) (by omega); omega
      · exact absurd (by exact_mod_cast int_eq (N := N) (a := n) (b := n') (by push_cast; linear_combination h1) (by omega) (by omega)) hne
    have flip : ∀ {b b'}, sg N b' * n = sg N b * n' → b' = !b := by
      intro b b' h1
      cases b <;> cases b' <;> simp only [sg, if_true, if_false, Bool.false_eq_true] at h1 ⊢
      · exact absurd (by exact_mod_cast int_eq (N := N) (a := n) (b := n') (by push_cast; linear_combination -h1) (by omega) (by omega)) hne
      · rfl
      · rfl
      · exact absurd (by exact_mod_cast int_eq (N := N) (a := n) (b := n') (by push_cast; linear_combination h1) (by omega) (by omega)) hne
    have d1 := D.d_nonneg 0; have d2 := D.d_le 0; have d3 := D'.d_nonneg 0; have d4 := D'.d_le 0
    -- the two alternatives for the first digits
    have alt : ∀ q l, (ε (ch q l) = true → (d 0 = 0 ∧ d' 0 = 0) ∨ (d 0 = n ∧ d' 0 = m)) ∧
        (ε (ch q l) = false → (d 0 = 0 ∧ d' 0 = m) ∨ (d 0 = n ∧ d' 0 = 0)) := by
      intro q l
      obtain ⟨e, he0, -, he⟩ := ht q l
      obtain ⟨h1, h2⟩ := he 0
      rw [flip h1, he0] at h2
      constructor <;> intro hε <;> rw [hε] at h2 <;>
        simp only [sg, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true] at h2
      · -- `d'_0 ≡ -d_0`
        have h3 : ((d 0 + d' 0 : ℤ) : ZMod N) = 0 := by push_cast; rw [h2]; ring
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
        have q1 : 0 ≤ q := by by_contra hc; have : q ≤ -1 := by omega
                              nlinarith
        have q2 : q ≤ 1 := by by_contra hc; have : 2 ≤ q := by omega
                              nlinarith
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
      · -- `d'_0 ≡ m + d_0`
        have h3 : ((m + d 0 - d' 0 : ℤ) : ZMod N) = 0 := by push_cast; rw [h2, ← hnm]; ring
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
        have q1 : 0 ≤ q := by by_contra hc; have : q ≤ -1 := by omega
                              nlinarith
        have q2 : q ≤ 1 := by by_contra hc; have : 2 ≤ q := by omega
                              nlinarith
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
    have a1 := alt h 0
    have a2 := alt (ch h 0) 0
    have h3 := flip (hs (ch h 0) 0)
    cases hc : ε (ch h 0) <;> rw [hc] at h3
    · have := a1.2 hc; have := a2.1 h3; omega
    · have := a1.1 hc; have := a2.2 h3; omega
  subst hexp
  have hmm : m = m' := by omega
  subst hmm
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  have rule : ∀ {b b' : Bool} {i}, sg N b' * n = sg N b * n → (d' i : ZMod N) = sg N b' * d i + (if b then 0 else (n : ZMod N)) →
      d' i = (if b then d i else n - d i) ∧ (b' ≠ b → n = m ∧ (d i = 0 ∨ d i = n)) := digit_rule D D'
  by_cases hc : ∀ q l, ε (ch q l) = ε (ch h 0)
  · -- Case 1: all signs are equal
    obtain ⟨e, -, h1, h2⟩ := ht h 0
    have h3 : ∀ i, e i = ε (ch h 0) := fun i => by obtain ⟨q, l, h⟩ := h1 i; rw [h, hc]
    have h4 := fun i => (rule (h2 i).1 (h2 i).2).1
    simp only [h3] at h4
    cases hb : ε (ch h 0) <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at h4
    · exact Or.inr (D.congr_neg D' h4)
    · exact Or.inl (D.congr D' h4)
  · -- Case 2: both signs occur
    push Not at hc
    obtain ⟨q, l, hc⟩ := hc
    obtain ⟨q₁, l₁, q₂, l₂, c1, c2⟩ : ∃ q₁ l₁ q₂ l₂, ε (ch q₁ l₁) = true ∧ ε (ch q₂ l₂) = false := by
      cases h1 : ε (ch q l) <;> cases h2 : ε (ch h 0)
      · rw [h1, h2] at hc; exact absurd rfl hc
      · exact ⟨_, _, _, _, h2, h1⟩
      · exact ⟨_, _, _, _, h1, h2⟩
      · rw [h1, h2] at hc; exact absurd rfl hc
    obtain ⟨e, he0, -, he⟩ := ht q₁ l₁
    obtain ⟨e', he0', -, he'⟩ := ht q₂ l₂
    have key : ∀ i, e i = true ∧ e' i = false := by
      intro i
      induction i with
      | zero => exact ⟨he0.trans c1, he0'.trans c2⟩
      | succ i ih =>
        obtain ⟨r1, r2⟩ := rule (he i).1 (he i).2
        obtain ⟨r3, r4⟩ := rule (he' i).1 (he' i).2
        rw [ih.1] at r1 r2; rw [ih.2] at r3 r4
        simp only [if_true, if_false, Bool.false_eq_true] at r1 r3
        refine ⟨?_, ?_⟩
        · by_contra h5; have := r2 h5; omega
        · by_contra h5; have := r4 h5; omega
    exact Or.inl (D.congr D' fun i => by have := (rule (he i).1 (he i).2).1; rw [(key i).1] at this; simpa using this)

end Gasket
