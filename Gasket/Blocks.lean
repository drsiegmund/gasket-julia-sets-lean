import Gasket.ClassifyShort

/-!
# Theorem F(a) in blocks

The article proves Theorem F(a) in six blocks: `theoremF_a_block1` is Theorem F(a), Block 1, and so on. The formulas after Lemma 6.5, which the proof uses, are `index_diff` and
`exponent_congruence`. The objects are those of the text:
`kappa` (the number `κ ∈ [0,1)`), `ix` (the index of a point outside `Crit`), `OnArc A l f y` (`y` lies on the arc of `β` from `c_l` to `c_{l+1}`, at the
fraction `f`), `digit` (the digit of a point), `fseq`, `dseq` (the recursion for the digits). For a homeomorphism `h : J → J'` its sign is `(σ h).1`
(`true` is `+1`, and `sg N` turns it into `±1`), and `ch h l` is `h_l = R' ∘ h ∘ g_l`; by `tree_unique` both are determined by `h`.
The sequences are numbered from `0` here and from `1` in the text.
-/

namespace Gasket.Blocks

open GasketSystem Set Function Classical

/-! ### The objects of the text -/

section objects
variable {J : Type*} {N n m : ℕ}

/-- the index of `y ∈ J ∖ Crit`: the `l` with `y ∈ X_l` -/
noncomputable def ix (S : GasketSystem J N n m) (y : J) : ZMod N := if h : ∃ l, y ∈ S.X l then h.choose else 0

theorem ix_eq {S : GasketSystem J N n m} {y : J} {l} (h : y ∈ S.X l) : ix S y = l := by
  have h1 : ∃ l, y ∈ S.X l := ⟨l, h⟩
  rw [ix, dif_pos h1]; exact mem_X_unique h1.choose_spec h

theorem mem_ix {S : GasketSystem J N n m} {y : J} (h : y ∉ range S.c) : y ∈ S.X (ix S y) := by
  obtain ⟨l, hl⟩ := exists_X h
  rwa [ix_eq hl]

theorem not_crit {S : GasketSystem J N n m} {y : J} {l} (h : y ∈ S.X l) : y ∉ range S.c := by
  rintro ⟨a, rfl⟩
  by_cases hal : a = l
  · subst hal; exact h.2 (Or.inl rfl)
  · have h2 : S.c a ∈ range (S.g l) ∩ range (S.g a) := ⟨h.1, c_mem_right a⟩
    rw [S.inter l a (Ne.symm hal)] at h2
    exact h.2 h2.1

variable [NeZero N] (A : AngleData J N n m)

/-- the invariant `κ`, represented in `[0,1)` -/
noncomputable def kappa : ℝ := Int.fract A.kap

/-- `y` lies on the arc of `β` from `c_l` to `c_{l+1}`, at the fraction `f ∈ (0,1)` of the way, measured by the external angle -/
def OnArc (l : ZMod N) (f : ℝ) (y : J) : Prop := 0 < f ∧ f < 1 ∧ y = A.γ (A.θ₀ + ang N l + ((f / N : ℝ) : UnitAddCircle))

/-- the digit `⌊nf + κ⌋` of a point of `β` -/
noncomputable def digit (y : J) : ℤ := if h : ∃ f, ∃ l, OnArc A l f y then ⌊n * h.choose + kappa A⌋ else 0

/-- the fractions `f_i` of the text -/
noncomputable def fseq (n : ℕ) (κ : ℝ) : ℕ → ℝ
  | 0 => κ
  | i + 1 => n * fseq n κ i + κ - ⌊n * fseq n κ i + κ⌋

/-- the digits `d_i` of the text -/
noncomputable def dseq (n : ℕ) (κ : ℝ) (i : ℕ) : ℤ := ⌊n * fseq n κ i + κ⌋

/-- the point of `β` at the position `x = N(θ - θ₀)` -/
noncomputable def P (x : ℝ) : J := A.γ ((A.θ₀ + x / N : ℝ) : UnitAddCircle)

theorem c_eq (k : ℤ) : A.toSystem.c (k : ZMod N) = P A k := by
  change A.γ (A.θ₀ + ang N (k : ZMod N)) = _
  rw [ang_intCast, ← AddCircle.coe_add]; rfl

theorem P_crit {x : ℝ} : P A x ∈ range A.toSystem.c ↔ ∃ k : ℤ, x = k := by
  have hN := AngleData.N_pos (N := N)
  constructor
  · rintro ⟨j, hj⟩
    have e : j = ((j.val : ℤ) : ZMod N) := by simp
    rw [e, c_eq] at hj
    obtain ⟨z, hz⟩ := coe_eq_iff.1 (A.γ_inj hj)
    refine ⟨j.val - z * N, ?_⟩
    push_cast at hz ⊢; field_simp at hz; linarith
  · rintro ⟨k, rfl⟩; exact ⟨k, c_eq A k⟩

/-- in the coordinate `x` the map is `x ↦ nx + N(n-1)θ₀` -/
theorem R_P (x : ℝ) : A.toSystem.R (P A x) = P A (n * x + A.kap) := by
  have hN := AngleData.N_pos (N := N)
  change A.R (A.γ _) = A.γ _
  rw [A.R_γ, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 2; rw [AngleData.kap]; field_simp; ring

theorem onArc_P (k : ℤ) {f : ℝ} (h0 : 0 < f) (h1 : f < 1) : OnArc A (k : ZMod N) f (P A (k + f)) := by
  refine ⟨h0, h1, ?_⟩
  rw [ang_intCast, ← AddCircle.coe_add, ← AddCircle.coe_add, P]; congr 2; ring

theorem OnArc.eq_P {A : AngleData J N n m} {l f y} (h : OnArc A l f y) : y = P A (l.val + f) := by
  rw [h.2.2, ang, ← AddCircle.coe_add, ← AddCircle.coe_add, P]; congr 2; ring

/-- The points of the open arc are the points of `J_l ∩ β` outside `Crit`, and each has one fraction. -/
theorem OnArc.mem {A : AngleData J N n m} {l f y} (h : OnArc A l f y) : y ∈ A.toSystem.X l ∧ y ∈ A.toSystem.β := by
  have hN := AngleData.N_pos (N := N)
  have h1 : y ∈ range (A.g l) ∩ range A.γ := by
    rw [A.arc_β]; exact ⟨f / N, ⟨by have := h.1; positivity, by have := h.2.1; gcongr⟩, h.2.2.symm⟩
  have h2 : y ∉ range A.toSystem.c := by
    rw [h.eq_P, P_crit]; rintro ⟨k, hk⟩
    have a := h.1; have b := h.2.1
    have e : f = ((k - l.val : ℤ) : ℝ) := by push_cast; linarith
    rw [e] at a b
    have a' : (0 : ℤ) < k - l.val := by exact_mod_cast a
    have b' : k - l.val < (1 : ℤ) := by exact_mod_cast b
    omega
  refine ⟨⟨h1.1, ?_⟩, h1.2⟩
  rintro (e | e)
  · exact h2 ⟨l, e.symm⟩
  · exact h2 ⟨l + 1, (mem_singleton_iff.1 e).symm⟩

theorem exists_onArc {l} {y : J} (h1 : y ∈ range (A.toSystem.g l)) (h2 : y ∈ A.toSystem.β) (h3 : y ∉ range A.toSystem.c) : ∃ f, OnArc A l f y := by
  have hN := AngleData.N_pos (N := N)
  have h : y ∈ range (A.g l) ∩ range A.γ := ⟨h1, h2⟩
  rw [A.arc_β] at h
  obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := h
  have e : A.γ (A.θ₀ + ang N l + (s : UnitAddCircle)) = P A (l.val + N * s) := by
    rw [ang, ← AddCircle.coe_add, ← AddCircle.coe_add, P]; congr 2; field_simp; ring
  dsimp only at h3 ⊢
  rw [e, P_crit] at h3
  rw [le_div_iff₀ hN] at s1
  refine ⟨N * s, lt_of_le_of_ne (by positivity) fun h => h3 ⟨l.val, by rw [← h]; simp⟩, lt_of_le_of_ne (by linarith) fun h => h3 ⟨l.val + 1, by rw [h]; simp⟩, ?_⟩
  rw [mul_div_cancel_left₀ _ hN.ne']

theorem OnArc.ix {A : AngleData J N n m} {l f y} (h : OnArc A l f y) : ix A.toSystem y = l := ix_eq h.mem.1

theorem OnArc.unique {A : AngleData J N n m} {l l' f f' y} (h : OnArc A l f y) (h' : OnArc A l' f' y) : l = l' ∧ f = f' := by
  have hN := AngleData.N_pos (N := N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have e := h.ix.symm.trans h'.ix
  subst e
  refine ⟨rfl, ?_⟩
  have h1 := h.eq_P.symm.trans h'.eq_P
  obtain ⟨z, hz⟩ := coe_eq_iff.1 (A.γ_inj h1)
  have h2 : f - f' = N * z := by field_simp at hz; linarith
  have a := h.1; have b := h.2.1; have a' := h'.1; have b' := h'.2.1
  have c1 : (N : ℝ) * z < N * 1 := by linarith
  have c2 : (N : ℝ) * (-1) < N * z := by linarith
  have d1 : (z : ℝ) < 1 := lt_of_mul_lt_mul_left c1 hN.le
  have d2 : (-1 : ℝ) < z := lt_of_mul_lt_mul_left c2 hN.le
  have d1' : z < 1 := by exact_mod_cast d1
  have d2' : -1 < z := by exact_mod_cast d2
  have : z = 0 := by omega
  subst this; simp at h2; linarith

theorem digit_eq {l f} {y : J} (h : OnArc A l f y) : digit A y = ⌊n * f + kappa A⌋ := by
  have h1 : ∃ f, ∃ l, OnArc A l f y := ⟨f, l, h⟩
  rw [digit, dif_pos h1, (h1.choose_spec.choose_spec.unique h).2]

/-! ### Theorem F(a), Block 1 -/

theorem v_eq (l : ZMod N) : A.toSystem.v l = P A ((⌊A.kap⌋ + n * l.val : ℤ) + kappa A) := by
  have e : l = ((l.val : ℤ) : ZMod N) := by simp
  have h1 : A.toSystem.v l = A.toSystem.R (P A l.val) := by
    change A.toSystem.R (A.toSystem.c l) = _
    conv_lhs => rw [e, c_eq]
    simp
  rw [h1, R_P]; congr 1; have := Int.floor_add_fract A.kap; rw [kappa]; push_cast; linarith

theorem kappa_mem : 0 < kappa A ∧ kappa A < 1 := by
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_, Int.fract_lt_one _⟩
  refine v_orbit (S := A.toSystem) 0 0 ?_
  change A.toSystem.v 0 ∈ _
  rw [v_eq, P_crit]; exact ⟨_, by rw [← h, add_zero]⟩

theorem v_onArc (l : ZMod N) : OnArc A ((⌊A.kap⌋ : ZMod N) + n * l) (kappa A) (A.toSystem.v l) := by
  have := onArc_P A (⌊A.kap⌋ + n * l.val) (kappa_mem A).1 (kappa_mem A).2
  rw [← v_eq] at this
  simpa using this

/-- **Theorem F(a), Block 1** (The digit of a point). All critical values lie at the fraction `κ ∈ (0,1)` of their arcs, and `ix(v_{l+1}) - ix(v_l) = n` in `ℤ/N`. If `y` lies at the
fraction `f` of the arc from `c_l` to `c_{l+1}` and `R(y) ∉ Crit`, then `d = ⌊nf + κ⌋` lies in `{0,…,n}`, `ix(R(y)) - ix(v_l) = d`, and `R(y)` lies at the
fraction `nf + κ - d` of its arc. -/
theorem theoremF_a_block1 : (0 < kappa A ∧ kappa A < 1) ∧ (∀ j, OnArc A (ix A.toSystem (A.toSystem.v j)) (kappa A) (A.toSystem.v j)) ∧
    (∀ l, ix A.toSystem (A.toSystem.v (l + 1)) - ix A.toSystem (A.toSystem.v l) = n) ∧
    ∀ l f y, OnArc A l f y → A.toSystem.R y ∉ range A.toSystem.c → ∀ d : ℤ, d = ⌊n * f + kappa A⌋ →
      (0 ≤ d ∧ d ≤ n) ∧ ix A.toSystem (A.toSystem.R y) - ix A.toSystem (A.toSystem.v l) = d ∧
        OnArc A (ix A.toSystem (A.toSystem.R y)) (n * f + kappa A - d) (A.toSystem.R y) := by
  have hk := kappa_mem A
  refine ⟨hk, fun j => by rw [(v_onArc A j).ix]; exact v_onArc A j, fun l => by rw [(v_onArc A _).ix, (v_onArc A _).ix]; ring, ?_⟩
  rintro l f y h hR d rfl
  have hn : (0 : ℝ) < n := by have := A.hn; exact_mod_cast (by omega : 0 < n)
  have h0 := h.1; have h1 := h.2.1
  have e : A.toSystem.R y = P A ((⌊A.kap⌋ + n * l.val + ⌊n * f + kappa A⌋ : ℤ) + (n * f + kappa A - ⌊n * f + kappa A⌋)) := by
    rw [h.eq_P, R_P]; congr 1; have := Int.floor_add_fract A.kap; rw [kappa]; push_cast; linarith
  have hne : n * f + kappa A - ⌊n * f + kappa A⌋ ≠ 0 := fun h0 => hR (by rw [e, P_crit]; exact ⟨_, by rw [h0, add_zero]⟩)
  have h2 := onArc_P A (⌊A.kap⌋ + n * l.val + ⌊n * f + kappa A⌋) (f := n * f + kappa A - ⌊n * f + kappa A⌋)
    (lt_of_le_of_ne (by linarith [Int.floor_le (n * f + kappa A)]) hne.symm) (by linarith [Int.lt_floor_add_one (n * f + kappa A)])
  rw [← e] at h2
  refine ⟨⟨Int.floor_nonneg.2 (by have := mul_pos hn h0; linarith), ?_⟩, ?_, ?_⟩
  · have h3 : n * f + kappa A < (n + 1 : ℤ) := by have := mul_lt_mul_of_pos_left h1 hn; push_cast; linarith
    have := Int.floor_lt.2 h3; omega
  · rw [h2.ix, (v_onArc A l).ix]; push_cast; simp
  · rw [h2.ix]; exact h2

/-- **The digits.** The point `R^i(v_j)` lies at the fraction `f_i` of its arc and has the digit `d_i`, where `f_0 = κ`, `d_i = ⌊n f_i + κ⌋`,
`f_{i+1} = n f_i + κ - d_i`; these numbers do not depend on `j`. -/
theorem digits (j : ZMod N) (i : ℕ) :
    OnArc A (ix A.toSystem (A.toSystem.R^[i] (A.toSystem.v j))) (fseq n (kappa A) i) (A.toSystem.R^[i] (A.toSystem.v j)) ∧
      digit A (A.toSystem.R^[i] (A.toSystem.v j)) = dseq n (kappa A) i := by
  have key : ∀ i, OnArc A (ix A.toSystem (A.toSystem.R^[i] (A.toSystem.v j))) (fseq n (kappa A) i) (A.toSystem.R^[i] (A.toSystem.v j)) := by
    intro i
    induction i with
    | zero => exact (theoremF_a_block1 A).2.1 j
    | succ i ih =>
      have h := ((theoremF_a_block1 A).2.2.2 _ _ _ ih (by rw [← iterate_succ_apply' A.toSystem.R]; exact v_orbit j (i + 1)) _ rfl).2.2
      rwa [← iterate_succ_apply' A.toSystem.R] at h
  exact ⟨key i, digit_eq A (key i)⟩

theorem dseq_mem (i : ℕ) : 0 ≤ dseq n (kappa A) i ∧ dseq n (kappa A) i ≤ n :=
  ((theoremF_a_block1 A).2.2.2 _ _ _ (digits A 0 i).1 (by rw [← iterate_succ_apply' A.toSystem.R]; exact v_orbit 0 (i + 1)) _ rfl).1

theorem fseq_mem (i : ℕ) : 0 < fseq n (kappa A) i ∧ fseq n (kappa A) i < 1 := ⟨(digits A 0 i).1.1, (digits A 0 i).1.2.1⟩

/-- the orbits of critical values lie on `β` -/
theorem PC_β {y : J} (hy : y ∈ A.toSystem.PC) : y ∈ A.toSystem.β := by
  obtain ⟨k, j, rfl⟩ := hy; exact (digits A j k).1.mem.2

/-! ### Theorem F(a), Block 2 -/

/-- **Theorem F(a), Block 2** (The digits determine κ), for two maps with `n' = n`. -/
theorem theoremF_a_block2 {J' : Type*} {N' m' : ℕ} [NeZero N'] (A' : AngleData J' N' n m') :
    ((∀ i, dseq n (kappa A') i = dseq n (kappa A) i) → kappa A' = kappa A) ∧
    ((∀ i, dseq n (kappa A') i = n - dseq n (kappa A) i) → kappa A' = 1 - kappa A) := by
  have s : ∀ κ i, fseq n κ (i + 1) = n * fseq n κ i + κ - dseq n κ i := fun _ _ => rfl
  have z : ∀ κ, fseq n κ 0 = κ := fun _ => rfl
  have b := fseq_mem A; have b' := fseq_mem A'
  constructor <;> intro h
  · have h1 := rec_zero A.hn (δ := fun i => fseq n (kappa A') i - fseq n (kappa A) i)
      (fun i => by rw [abs_lt]; constructor <;> linarith [(b i).1, (b i).2, (b' i).1, (b' i).2])
      (fun i => by rw [s, s, h, z, z]; ring)
    rw [z, z] at h1; linarith
  · have h1 := rec_zero A.hn (δ := fun i => fseq n (kappa A') i + fseq n (kappa A) i - 1)
      (fun i => by rw [abs_lt]; constructor <;> linarith [(b i).1, (b i).2, (b' i).1, (b' i).2])
      (fun i => by rw [s, s, h, z, z]; push_cast; ring)
    rw [z, z] at h1; linarith

end objects

/-! ### The homeomorphisms `h_l` (Lemma 6.5(b)) -/

section induced
variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- **The homeomorphisms `h_l`** (Lemma 6.5(b) with the order of the two critical values), as one statement. The indices are written as integers `l`, because `N = N'` is part of the claim.
`J_l` is `range (S.g l)`, the sign is `b`, and `a = εl + r` is the index of the piece `h(J_l)`. -/
theorem induced {N n m N' n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N' n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') :
    N = N' ∧ h '' range S.c = range S'.c ∧ ∃ (b : Bool) (r : ZMod N'), ∀ l : ℤ, h '' range (S.g l) = range (S'.g (sg N' b * l + r)) ∧
      ∃ hl : J ≃ₜ J', (∀ x, hl x = S'.R (h (S.g l x))) ∧ (∀ y ∈ range (S.g l), hl (S.R y) = S'.R (h y)) ∧
        ∀ a, a = sg N' b * l + r →
          (b = true → hl (S.v l) = S'.v a ∧ hl (S.v (l + 1)) = S'.v (a + 1)) ∧
          (b = false → hl (S.v l) = S'.v (a + 1) ∧ hl (S.v (l + 1)) = S'.v a) := by
  obtain ⟨rfl, hC⟩ := crit_invariant H H' h
  obtain ⟨σ, hσ⟩ := pieces_canonical H H' h
  have ha : ∀ l : ZMod N, act σ l = sg N σ.1 * l + σ.2 := by intro l; rcases σ with ⟨_ | _, r⟩ <;> simp [act, sg]
  refine ⟨rfl, hC, σ.1, σ.2, fun l => ⟨by rw [hσ, ha], ?_⟩⟩
  obtain ⟨hl, h1, h2, h3⟩ := restrict_homeo H.hg H.hR H'.hg H'.hR h hσ l
  refine ⟨hl, h1, fun y hy => by rw [h1, g_R hy], ?_⟩
  rintro a rfl
  rw [cor_succ] at h3
  rw [cor_eq, ha] at h2 h3
  constructor <;> intro hb <;> rw [h2, h3] <;> simp [hb, sg]

end induced

theorem sg_inj {N : ℕ} (hN : 3 ≤ N) {b b' : Bool} (h : sg N b = sg N b') : b = b' := by
  cases b <;> cases b' <;> simp only [sg, if_true, if_false, Bool.false_eq_true] at h ⊢
  · have := int_eq (N := N) (a := 1) (b := -1) (by push_cast; exact h.symm) (by omega) (by omega); omega
  · have := int_eq (N := N) (a := 1) (b := -1) (by push_cast; exact h) (by omega) (by omega); omega

theorem piece_inj {J : Type*} {N n m : ℕ} {S : GasketSystem J N n m} {i j} (h : range (S.g i) = range (S.g j)) : i = j := by
  obtain ⟨x, hx⟩ := X_nonempty (S := S) i
  obtain ⟨k, hk⟩ := exists_X (not_crit hx)
  by_contra hne
  have : x ∈ range (S.g i) ∩ range (S.g j) := ⟨hx.1, h ▸ hx.1⟩
  exact not_crit hx (S.inter_crit hne this.1 this.2)

section tree
variable {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J']
variable {N n m n' m' : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n' m'} {σ : (J ≃ₜ J') → Aut N} {ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')}
  (T : Tree A.toSystem A'.toSystem σ ch)
include T

/-- The sign `ε(h)`, the number `r` and the maps `h_l` are determined by `h`: whatever `b`, `r` satisfy `h(J_l) = J'_{εl+r}` are the values of `σ h`, and a
map with `hl = R' ∘ h ∘ g_l` is `ch h l`. So `(σ h).1` and `ch h l` are the `ε(h)` and the `h_l` of the text. -/
theorem tree_unique (h : J ≃ₜ J') : (∀ (b : Bool) (r : ZMod N), (∀ l, h '' range (A.toSystem.g l) = range (A'.toSystem.g (sg N b * l + r))) → (b, r) = σ h) ∧
    ∀ (l) (hl : J ≃ₜ J'), (∀ x, hl x = A'.toSystem.R (h (A.toSystem.g l x))) → hl = ch h l := by
  have hN : 3 ≤ N := by have := A.hn; have := A.hm; have := A.hN; omega
  refine ⟨fun b r hb => ?_, fun l hl h1 => Homeomorph.ext fun x => by rw [h1, T.res]⟩
  have e : ∀ l, sg N b * l + r = act (σ h) l := fun l => piece_inj ((hb l).symm.trans (T.im h l))
  have e0 := e 0; have e1 := e 1
  rw [act_eq] at e0 e1
  have r0 : r = (σ h).2 := by simpa using e0
  refine Prod.ext (sg_inj hN ?_) r0
  rw [r0] at e1
  cases hs : (σ h).1 <;> simpa [sg, hs] using e1

/-! ### Differences of indices (after Lemma 6.5) -/

theorem not_crit_map (h : J ≃ₜ J') {y : J} (hy : y ∉ range A.toSystem.c) : h y ∉ range A'.toSystem.c := by
  rintro ⟨k, hk⟩
  have e : cor (σ h) (ainv (σ h) (k - if (σ h).1 then 0 else 1)) = k := by rw [cor_eq, act_ainv]; ring
  rw [← e, ← crit_image h (T.im h)] at hk
  exact hy ⟨_, h.injective hk⟩

theorem ix_map (h : J ≃ₜ J') {y : J} (hy : y ∉ range A.toSystem.c) : ix A'.toSystem (h y) = act (σ h) (ix A.toSystem y) := by
  have h1 : h y ∈ range (A'.toSystem.g (act (σ h) (ix A.toSystem y))) := by rw [← T.im]; exact mem_image_of_mem _ (mem_ix hy).1
  have h2 := not_crit_map T h hy
  refine ix_eq ⟨h1, ?_⟩
  rintro (e | e)
  · exact h2 ⟨_, e.symm⟩
  · exact h2 ⟨_, (mem_singleton_iff.1 e).symm⟩

/-- **Differences of indices**, for every homeomorphism and all points outside `Crit`. -/
theorem index_diff (h : J ≃ₜ J') {y z : J} (hy : y ∉ range A.toSystem.c) (hz : z ∉ range A.toSystem.c) :
    ix A'.toSystem (h y) - ix A'.toSystem (h z) = sg N (σ h).1 * (ix A.toSystem y - ix A.toSystem z) := by
  rw [ix_map T h hy, ix_map T h hz, show ix A.toSystem y = ix A.toSystem z + (ix A.toSystem y - ix A.toSystem z) by ring, act_add]; ring

/-! ### Theorem F(a), Block 3 -/

omit T [TopologicalSpace J] [TopologicalSpace J'] [NeZero N] in
/-- the sign `η = ε ε'` as an element of `ℤ/N` -/
theorem sg_mul (b b' : Bool) : sg N (b == b') = sg N b * sg N b' := by cases b <;> cases b' <;> simp [sg]

omit T [TopologicalSpace J] [TopologicalSpace J'] [NeZero N] in
theorem sg_sq (b : Bool) : sg N b * sg N b = 1 := by cases b <;> simp [sg]

end tree

/-- the number `D`: the digit `d'`, read from the left end (`ε = 1`) or from the right end of the arc (`ε = -1`) -/
def rd (n' : ℕ) (b : Bool) (d' : ℤ) : ℤ := if b then d' else n' - d'

section tree
variable {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J']
variable {N n m n' m' : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n' m'} {σ : (J ≃ₜ J') → Aut N} {ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')}
  (T : Tree A.toSystem A'.toSystem σ ch)
include T

/-- **The congruence for the exponents** (formula (6.3)): `n' ≡ η n` with `η = ε(h) ε(h_l)`, for every homeomorphism `h` and every `l`. -/
theorem exponent_congruence (h : J ≃ₜ J') (l : ZMod N) : (n' : ZMod N) = sg N ((σ h).1 == (σ (ch h l)).1) * n := by
  have hv : ∀ j, A.toSystem.v j ∉ range A.toSystem.c := fun j => v_orbit j 0
  have e := index_diff T (ch h l) (hv (l + 1)) (hv l)
  rw [T.v1, T.v2, cor_succ, (theoremF_a_block1 A).2.2.1] at e
  have e' := (theoremF_a_block1 A').2.2.1
  rw [sg_mul, mul_assoc, ← e]
  cases hb : (σ h).1 <;> simp only [sg, if_true, if_false, Bool.false_eq_true]
  · have := e' (cor (σ h) l + -1); rw [neg_add_cancel_right] at this; rw [← this]; ring
  · rw [e']; ring

/-- **Theorem F(a), Block 3** (The digits of y and h(y)), for one point: if `y ∈ J_l ∩ β` and `h(y) ∈ β'`, with `y, R(y) ∉ Crit`, have the digits `d`, `d'`, then `D ≡ η d`.
(In the text `y` and `h(y)` belong to orbits of critical values; such points satisfy the hypotheses, see `theoremF_a_block3`.) -/
theorem theoremF_a_block3_digits (h : J ≃ₜ J') {l : ZMod N} {y : J} (hl : y ∈ range (A.toSystem.g l)) (hβ : y ∈ A.toSystem.β) (hβ' : h y ∈ A'.toSystem.β)
    (hc : y ∉ range A.toSystem.c) (hR : A.toSystem.R y ∉ range A.toSystem.c) :
    (rd n' (σ h).1 (digit A' (h y)) : ZMod N) = sg N ((σ h).1 == (σ (ch h l)).1) * digit A y := by
  have hv : ∀ j, A.toSystem.v j ∉ range A.toSystem.c := fun j => v_orbit j 0
  obtain ⟨f, hf⟩ := exists_onArc A hl hβ hc
  have hl' : h y ∈ range (A'.toSystem.g (act (σ h) l)) := by rw [← T.im]; exact mem_image_of_mem _ hl
  obtain ⟨f', hf'⟩ := exists_onArc A' hl' hβ' (not_crit_map T h hc)
  have e0 : ch h l (A.toSystem.R y) = A'.toSystem.R (h y) := by rw [T.res, g_R hl]
  have hR' : A'.toSystem.R (h y) ∉ range A'.toSystem.c := by rw [← e0]; exact not_crit_map T _ hR
  have e := index_diff T (ch h l) hR (hv l)
  have d1 := ((theoremF_a_block1 A).2.2.2 _ _ _ hf hR _ (digit_eq A hf)).2.1
  have d2 := ((theoremF_a_block1 A').2.2.2 _ _ _ hf' hR' _ (digit_eq A' hf')).2.1
  rw [e0, T.v1, d1, cor_eq] at e
  rw [sg_mul, mul_assoc, ← e]
  have e' := (theoremF_a_block1 A').2.2.1 (act (σ h) l)
  cases hb : (σ h).1 <;> simp only [rd, sg, if_true, if_false, Bool.false_eq_true]
  · push_cast; rw [← d2, ← e']; ring
  · rw [← d2, add_zero]; ring

/-- **Theorem F(a), Block 3** (The digits of y and h(y)) as in the text: `y ∈ J_l ∩ β` and `y' = h(y)` belong to orbits of critical values. -/
theorem theoremF_a_block3 (h : J ≃ₜ J') {l : ZMod N} {y : J} (hl : y ∈ range (A.toSystem.g l)) (hy : y ∈ A.toSystem.PC) (hy' : h y ∈ A'.toSystem.PC) :
    (rd n' (σ h).1 (digit A' (h y)) : ZMod N) = sg N ((σ h).1 == (σ (ch h l)).1) * digit A y := by
  exact theoremF_a_block3_digits T h hl (PC_β A hy) (PC_β A' hy') (PC_orbit hy 0) (PC_orbit hy 1)

end tree

/-! ### Theorem F(a), Block 4 -/

/-- **Theorem F(a), Block 4** (Solving the congruences), no dynamics. -/
theorem theoremF_a_block4 {N n m n' m' : ℕ} (hN : N = n + m) (hN' : N = n' + m') (hn : 1 ≤ n) (hm : 1 ≤ m) (hn' : 1 ≤ n') (hm' : 1 ≤ m') {d D : ℤ}
    (h0 : 0 ≤ d) (h1 : d ≤ n) (h2 : 0 ≤ D) (h3 : D ≤ n') {η : Bool} (e1 : (n' : ZMod N) = sg N η * n) (e2 : (D : ZMod N) = sg N η * d) :
    (η = true → n' = n ∧ D = d) ∧ (η = false → n' = m ∧ (d = 0 ∧ D = 0 ∨ d = n ∧ D = n')) := by
  constructor <;> rintro rfl <;> simp only [sg, if_true, if_false, Bool.false_eq_true] at e1 e2
  · have a1 := int_eq (N := N) (a := n') (b := n) (by push_cast; rw [e1]; ring) (by omega) (by omega)
    have a2 := int_eq (N := N) (a := D) (b := d) (by rw [e2]; ring) (by omega) (by omega)
    exact ⟨by exact_mod_cast a1, a2⟩
  · have hz : (N : ZMod N) = 0 := ZMod.natCast_self N
    have a1 := int_eq (N := N) (a := n') (b := N - n) (by push_cast; rw [e1, hz]; ring) (by omega) (by omega)
    have a2 : ((d + D : ℤ) : ZMod N) = 0 := by push_cast; rw [e2]; ring
    have hm2 : n' = m := by omega
    refine ⟨hm2, ?_⟩
    by_cases hs : d + D < N
    · have := int_eq (N := N) (a := d + D) (b := 0) (by rw [a2]; simp) (by omega) (by omega)
      left; omega
    · right; omega

/-- **Theorem F(a), Block 4** (Solving the congruences), last sentence: for given `n`, `n'` (and `N`) the number `D` is determined by `d` alone, whatever the signs are. -/
theorem theoremF_a_block4_unique {N n m n' m' : ℕ} (hN : N = n + m) (hN' : N = n' + m') (hn : 1 ≤ n) (hm : 1 ≤ m) (hn' : 1 ≤ n') (hm' : 1 ≤ m') {d D₁ D₂ : ℤ}
    (h0 : 0 ≤ d) (h1 : d ≤ n) (a0 : 0 ≤ D₁) (a1 : D₁ ≤ n') (b0 : 0 ≤ D₂) (b1 : D₂ ≤ n') {η₁ η₂ : Bool}
    (e1 : (n' : ZMod N) = sg N η₁ * n) (e2 : (D₁ : ZMod N) = sg N η₁ * d) (f1 : (n' : ZMod N) = sg N η₂ * n) (f2 : (D₂ : ZMod N) = sg N η₂ * d) : D₁ = D₂ := by
  obtain ⟨p1, p2⟩ := theoremF_a_block4 hN hN' hn hm hn' hm' h0 h1 a0 a1 e1 e2
  obtain ⟨q1, q2⟩ := theoremF_a_block4 hN hN' hn hm hn' hm' h0 h1 b0 b1 f1 f2
  cases η₁ <;> cases η₂ <;> simp only [forall_true_left, reduceCtorEq, false_imp_iff] at p1 p2 q1 q2 <;> omega

/-! ### Following an orbit: Theorem F(a), Blocks 5 and 6 -/

section tree
variable {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J']
variable {N n m n' m' : ℕ} [NeZero N] {A : AngleData J N n m} {A' : AngleData J' N n' m'} {σ : (J ≃ₜ J') → Aut N} {ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')}
  (T : Tree A.toSystem A'.toSystem σ ch)

/-- `u` is derived: `u = h_l` for some homeomorphism `h` and some `l` -/
def Derived (_ : Tree A.toSystem A'.toSystem σ ch) (u : J ≃ₜ J') : Prop := ∃ h l, u = ch h l

/-- the sequence `u_0 = u`, `u_{i+1} = (u_i)_l` with `l = ix(R^i(v_j))` -/
noncomputable def follow (T : Tree A.toSystem A'.toSystem σ ch) (u : J ≃ₜ J') (j : ZMod N) : ℕ → (J ≃ₜ J')
  | 0 => u
  | i + 1 => ch (follow T u j i) (ix A.toSystem (A.toSystem.R^[i] (A.toSystem.v j)))

include T

/-- a derived homeomorphism maps some critical value to a critical value -/
theorem derived_v {u : J ≃ₜ J'} (hu : Derived T u) : ∃ j j', u (A.toSystem.v j) = A'.toSystem.v j' := by
  obtain ⟨h, l, rfl⟩ := hu; exact ⟨l, _, T.v1 h l⟩

/-- **Following an orbit**: all `u_i` are derived, and `u_i` maps `R^i(v_j)` to `R'^i(v'_{j'})`. -/
theorem follow_orbit {u : J ≃ₜ J'} (hu : Derived T u) {j j'} (h : u (A.toSystem.v j) = A'.toSystem.v j') (i) :
    Derived T (follow T u j i) ∧ follow T u j i (A.toSystem.R^[i] (A.toSystem.v j)) = A'.toSystem.R^[i] (A'.toSystem.v j') := by
  induction i with
  | zero => exact ⟨hu, h⟩
  | succ i ih =>
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    rw [follow, T.res, iterate_succ_apply', g_R (mem_ix (v_orbit j i)).1, ih.2, iterate_succ_apply']

/-- Theorem F(a), Blocks 3 and 4 along the orbit; `η = 1` means that the sign is kept. -/
theorem step {u : J ≃ₜ J'} (hu : Derived T u) {j j'} (h : u (A.toSystem.v j) = A'.toSystem.v j') (i) :
    ((σ (follow T u j (i + 1))).1 = (σ (follow T u j i)).1 → n' = n ∧ rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = dseq n (kappa A) i) ∧
    ((σ (follow T u j (i + 1))).1 ≠ (σ (follow T u j i)).1 → n' = m ∧
      (dseq n (kappa A) i = 0 ∧ rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = 0 ∨
        dseq n (kappa A) i = n ∧ rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i) = n')) := by
  have ho := (follow_orbit T hu h i).2
  have h5 := theoremF_a_block3 T (follow T u j i) (mem_ix (v_orbit (S := A.toSystem) j i)).1 ⟨i, j, rfl⟩ (by rw [ho]; exact ⟨i, j', rfl⟩)
  rw [ho, (digits A j i).2, (digits A' j' i).2] at h5
  have h5n := exponent_congruence T (follow T u j i) (ix A.toSystem (A.toSystem.R^[i] (A.toSystem.v j)))
  rw [show ch (follow T u j i) (ix A.toSystem (A.toSystem.R^[i] (A.toSystem.v j))) = follow T u j (i + 1) from rfl] at h5 h5n
  have hn := A.hn; have hm := A.hm; have hn' := A'.hn; have hm' := A'.hm
  have a := dseq_mem A i; have b := dseq_mem A' i
  have h6 := theoremF_a_block4 A.hN A'.hN (by omega) (by omega) (by omega) (by omega) a.1 a.2
    (D := rd n' (σ (follow T u j i)).1 (dseq n' (kappa A') i)) (by unfold rd; split <;> omega) (by unfold rd; split <;> omega) h5n h5
  exact ⟨fun h => h6.1 (by rw [h]; simp), fun h => h6.2 (by simpa using fun e => h e.symm)⟩

/-- **Theorem F(a), Block 5** (The sign is constant along an orbit), the middle of the proof: if two derived homeomorphisms have opposite signs, then every digit of the second map is `n'/2`. -/
theorem theoremF_a_block5_half {u w : J ≃ₜ J'} (hu : Derived T u) (hw : Derived T w) (h1 : (σ u).1 = true) (h2 : (σ w).1 = false) (i) : 2 * dseq n' (kappa A') i = n' := by
  obtain ⟨j, j', hj⟩ := derived_v T hu
  obtain ⟨q, q', hq⟩ := derived_v T hw
  have hn := A.hn; have hn' := A'.hn
  have key : ∀ i, (σ (follow T u j i)).1 = true ∧ (σ (follow T w q i)).1 = false → 2 * dseq n' (kappa A') i = n' ∧
      (σ (follow T u j (i + 1))).1 = true ∧ (σ (follow T w q (i + 1))).1 = false := by
    rintro i ⟨a1, a2⟩
    obtain ⟨x1, x2⟩ := step T hu hj i
    obtain ⟨y1, y2⟩ := step T hw hq i
    rw [a1] at x1 x2; rw [a2] at y1 y2
    simp only [rd, if_true, if_false, Bool.false_eq_true] at x1 x2 y1 y2
    cases b1 : (σ (follow T u j (i + 1))).1 <;> cases b2 : (σ (follow T w q (i + 1))).1 <;> rw [b1] at x1 x2 <;> rw [b2] at y1 y2
    · have u := x2 (by decide); have w := y1 rfl; exfalso; omega
    · have u := x2 (by decide); have w := y2 (by decide); exfalso; omega
    · have u := x1 rfl; have w := y1 rfl; exact ⟨by omega, rfl, rfl⟩
    · have u := x1 rfl; have w := y2 (by decide); exfalso; omega
  have all : ∀ i, (σ (follow T u j i)).1 = true ∧ (σ (follow T w q i)).1 = false := by
    intro i
    induction i with
    | zero => exact ⟨h1, h2⟩
    | succ i ih => exact (key i ih).2
  exact (key i (all i)).1

/-- **Theorem F(a), Block 5** (The sign is constant along an orbit): `ε(u_{i+1}) = ε(u_i)` for every derived homeomorphism `u`, every orbit followed, and every `i`. -/
theorem theoremF_a_block5 {u : J ≃ₜ J'} (hu : Derived T u) {j j'} (h : u (A.toSystem.v j) = A'.toSystem.v j') (i) :
    (σ (follow T u j (i + 1))).1 = (σ (follow T u j i)).1 := by
  have hn' := A'.hn
  by_contra hc
  have h1 := ((step T hu h i).2 hc).2
  have e := (follow_orbit T hu h i).1; have e' := (follow_orbit T hu h (i + 1)).1
  have h2 : 2 * dseq n' (kappa A') i = n' := by
    cases b : (σ (follow T u j i)).1 <;> cases b' : (σ (follow T u j (i + 1))).1 <;> rw [b, b'] at hc
    · exact absurd rfl hc
    · exact theoremF_a_block5_half T e' e b' b i
    · exact theoremF_a_block5_half T e e' b b' i
    · exact absurd rfl hc
  unfold rd at h1; split at h1 <;> omega

/-- **Theorem F(a), Block 6** (Equal exponents, and κ' = ±κ), the digits: a derived homeomorphism `u` gives `n' = n`, and `d'_i = d_i` for all `i` if `ε(u) = 1`, and `d'_i = n - d_i` for all `i` if `ε(u) = -1`. -/
theorem theoremF_a_block6_digits {u : J ≃ₜ J'} (hu : Derived T u) : n' = n ∧ ((σ u).1 = true → ∀ i, dseq n' (kappa A') i = dseq n (kappa A) i) ∧
    ((σ u).1 = false → ∀ i, dseq n' (kappa A') i = n - dseq n (kappa A) i) := by
  obtain ⟨j, j', h⟩ := derived_v T hu
  have hs : ∀ i, (σ (follow T u j i)).1 = (σ u).1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [theoremF_a_block5 T hu h, ih]
  have h1 := fun i => (step T hu h i).1 (theoremF_a_block5 T hu h i)
  refine ⟨(h1 0).1, fun hb i => ?_, fun hb i => ?_⟩ <;> have h2 := h1 i <;> rw [hs, hb] at h2 <;>
    simp only [rd, if_true, if_false, Bool.false_eq_true] at h2 <;> omega

end tree

/-- **The signs for `n ≠ m`** (used for Corollary 7.6): for `n ≠ m` all signs of a homeomorphism `J → J` agree. -/
theorem signs_agree {J : Type*} [TopologicalSpace J] {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {σ : (J ≃ₜ J) → Aut N} {ch : (J ≃ₜ J) → ZMod N → (J ≃ₜ J)}
    (T : Tree A.toSystem A.toSystem σ ch) (hnm : n ≠ m) (h : J ≃ₜ J) (l) : (σ (ch h l)).1 = (σ h).1 := by
  have hn := A.hn; have hm := A.hm; have hN := A.hN
  have h1 := exponent_congruence T h l
  have h6 := (theoremF_a_block4 hN hN (by omega) hm (by omega) hm (d := 0) (D := 0) le_rfl (by omega) le_rfl (by omega) h1 (by simp)).2
  by_contra hc
  exact hnm (h6 (by simpa using fun e => hc e.symm)).1

/-- **The sign `-1` and `κ = 1/2`** (used for Corollary 7.6): a derived homeomorphism `J → J` with the sign `-1` forces `κ = 1/2`. -/
theorem kappa_half_of_reflection {J : Type*} [TopologicalSpace J] {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {σ : (J ≃ₜ J) → Aut N} {ch : (J ≃ₜ J) → ZMod N → (J ≃ₜ J)}
    (T : Tree A.toSystem A.toSystem σ ch) {u : J ≃ₜ J} (hu : Derived T u) (hs : (σ u).1 = false) : kappa A = 1 / 2 := by
  have := (theoremF_a_block2 A A).2 ((theoremF_a_block6_digits T hu).2.2 hs); linarith

section final
variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- **Theorem F(a), Block 6** (Equal exponents, and κ' = ±κ). `N` and `N'` are not assumed to be equal. -/
theorem theoremF_a_block6 {N n m N' n' m' : ℕ} [NeZero N] [NeZero N'] (A : AngleData J N n m) (A' : AngleData J' N' n' m')
    (H : A.toSystem.Plane) (H' : A'.toSystem.Plane) (h : J ≃ₜ J') : (n' = n ∧ m' = m) ∧ (kappa A' = kappa A ∨ kappa A' = 1 - kappa A) := by
  obtain rfl := (induced H H' h).1
  obtain ⟨σ, ch, T⟩ := exists_tree H H'
  obtain ⟨rfl, h1, h2⟩ := theoremF_a_block6_digits T ⟨h, 0, rfl⟩
  have e := A.hN; have e' := A'.hN
  refine ⟨⟨rfl, by omega⟩, ?_⟩
  cases hb : (σ (ch h 0)).1
  · exact Or.inr ((theoremF_a_block2 A A').2 (h2 hb))
  · exact Or.inl ((theoremF_a_block2 A A').1 (h1 hb))

end final

end Gasket.Blocks

/-- **Theorem F(a)** for the angle data, from the blocks; the statement is that of `kappa_eq'`. -/
theorem Gasket.theoremF_a_blocks {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
    [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] {N n m n' m' : ℕ} [NeZero N] (A : AngleData J N n m) (A' : AngleData J' N n' m')
    (H : A.toSystem.Plane) (H' : A'.toSystem.Plane) (h : J ≃ₜ J') :
    (n = n' ∧ m = m') ∧ ((∃ z : ℤ, A'.kap = A.kap + z) ∨ ∃ z : ℤ, A'.kap = -A.kap + z) := by
  obtain ⟨⟨rfl, rfl⟩, h1⟩ := Blocks.theoremF_a_block6 A A' H H' h
  have a := Int.floor_add_fract A.kap; have a' := Int.floor_add_fract A'.kap
  refine ⟨⟨rfl, rfl⟩, h1.imp (fun e => ⟨⌊A'.kap⌋ - ⌊A.kap⌋, ?_⟩) fun e => ⟨⌊A'.kap⌋ + ⌊A.kap⌋ + 1, ?_⟩⟩ <;> unfold Blocks.kappa at e <;> push_cast <;> linarith

/-- `theoremF_a_blocks` has literally the statement of `kappa_eq'` (this only type-checks if the two statements agree). -/
example : @Gasket.theoremF_a_blocks = @Gasket.kappa_eq' := rfl

