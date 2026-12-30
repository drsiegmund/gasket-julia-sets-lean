import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Theorem A(a): the angle argument (Section 3 of the article)

`𝕋 = ℝ/ℤ` is `UnitAddCircle`; its norm is the circular distance `|·|_𝕋` of the article.
-/

namespace Gasket

open Complex

/-- The map `R(z) = z^n + lam / z^m` on `ℂ` (only used at points `z ≠ 0`). -/
noncomputable def R (lam : ℂ) (n m : ℕ) (z : ℂ) : ℂ := z ^ n + lam / z ^ m

/-- `ω = exp(2πi/N)`. -/
noncomputable def omega (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)

theorem omega_prim {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (omega N) N :=
  Complex.isPrimitiveRoot_exp N hN

/-- Two pairs `{a,b}`, `{a',b'}` of angles are *linked*: the four points are distinct and `a'`, `b'` lie in
different arcs of `𝕋 ∖ {a,b}`. Here `a = x`, `b = x+s`; the two arcs are `x+(0,s)` and `x+(s,1)`. -/
def Linked (a b a' b' : UnitAddCircle) : Prop :=
  ∃ x s u v : ℝ, 0 < u ∧ u < s ∧ s < v ∧ v < 1 ∧
    a = (x : UnitAddCircle) ∧ b = ((x + s : ℝ) : UnitAddCircle) ∧
    ((a' = ((x + u : ℝ) : UnitAddCircle) ∧ b' = ((x + v : ℝ) : UnitAddCircle)) ∨
     (a' = ((x + v : ℝ) : UnitAddCircle) ∧ b' = ((x + u : ℝ) : UnitAddCircle)))

/-- The conclusion of Lemma 3.2 ("rays do not cross"). -/
def Unlinked (γ : UnitAddCircle → ℂ) : Prop :=
  ∀ a b a' b', γ a = γ b → γ a' = γ b' → γ a ≠ γ a' → ¬ Linked a b a' b'

/-! ### Circular distance -/

theorem norm_coe_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖(s : UnitAddCircle)‖ = min s (1 - s) := by
  rw [UnitAddCircle.norm_eq]
  rcases lt_or_ge s (1 / 2) with h | h
  · have : round s = 0 := by
      rw [round_eq, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [this, min_eq_left (by linarith)]; simp [abs_of_nonneg h0]
  · have : round s = 1 := by
      rw [round_eq, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [this, min_eq_right (by linarith), Int.cast_one, abs_of_nonpos (by linarith)]; ring

theorem norm_coe_of_abs {y : ℝ} (h1 : |y| ≤ 1) :
    ‖(y : UnitAddCircle)‖ = min |y| (1 - |y|) := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at *; exact norm_coe_of_mem h h1
  · rw [abs_of_nonpos h] at *
    have := norm_coe_of_mem (s := -y) (by linarith) h1
    rwa [AddCircle.coe_neg, norm_neg] at this

theorem coe_int (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩

/-- Every angle has a real representative whose absolute value is its norm. -/
theorem exists_rep (t : UnitAddCircle) : ∃ x : ℝ, (x : UnitAddCircle) = t ∧ |x| = ‖t‖ := by
  induction t using QuotientAddGroup.induction_on with
  | H y =>
    refine ⟨y - round y, ?_, ?_⟩
    · rw [AddCircle.coe_sub, coe_int, sub_zero]
    · exact (UnitAddCircle.norm_eq (x := y)).symm

theorem norm_nsmul_eq {t : UnitAddCircle} {n : ℕ} (h : n * ‖t‖ ≤ 1) :
    ‖n • t‖ = min (n * ‖t‖) (1 - n * ‖t‖) := by
  obtain ⟨x, rfl, hx⟩ := exists_rep t
  have e : |(n : ℝ) * x| = n * ‖(x : UnitAddCircle)‖ := by
    rw [abs_mul, hx, Nat.abs_cast]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, norm_coe_of_abs (by rw [e]; exact h), e]

/-! ### Lemmas 3.1 and 3.3 -/

section
variable {N : ℕ} {u : ℂ} {γ : UnitAddCircle → ℂ}

theorem rot_iterate (hrot : ∀ θ, γ (θ + ((1 / N : ℝ) : UnitAddCircle)) = u * γ θ) (k : ℕ) (θ) :
    γ (θ + ((k / N : ℝ) : UnitAddCircle)) = u ^ k * γ θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : ((((k + 1 : ℕ) : ℝ) / N : ℝ) : UnitAddCircle)
        = ((k / N : ℝ) : UnitAddCircle) + ((1 / N : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add]; congr 1; push_cast; ring
    rw [this, ← add_assoc, hrot, ih, pow_succ]; ring

/-- **Lemma 3.1** (no rotational coincidences), for `0 < k < N`. The factor `u` is `ω` for `γ` and `ω⁻¹` for `δ`. -/
theorem no_rot (hu : IsPrimitiveRoot u N) (h0 : ∀ θ, γ θ ≠ 0)
    (hrot : ∀ θ, γ (θ + ((1 / N : ℝ) : UnitAddCircle)) = u * γ θ)
    {k : ℕ} (hk : 0 < k) (hkN : k < N) (θ) :
    γ (θ + ((k / N : ℝ) : UnitAddCircle)) ≠ γ θ := by
  rw [rot_iterate hrot]
  intro h
  have : u ^ k = 1 := mul_right_cancel₀ (h0 θ) (by rw [h, one_mul])
  exact hu.pow_ne_one_of_pos_of_lt hk.ne' hkN this

/-- **Lemma 3.3** (co-landing angles are close). -/
theorem coland_close (hN : 2 ≤ N) (hu : IsPrimitiveRoot u N) (h0 : ∀ θ, γ θ ≠ 0)
    (hrot : ∀ θ, γ (θ + ((1 / N : ℝ) : UnitAddCircle)) = u * γ θ)
    (hunl : Unlinked γ) {a b : UnitAddCircle} (hab : γ a = γ b) : ‖a - b‖ < 1 / N := by
  by_contra hcon
  push Not at hcon
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNi : (0 : ℝ) < 1 / N := by positivity
  induction a using QuotientAddGroup.induction_on with
  | H x =>
  induction b using QuotientAddGroup.induction_on with
  | H y =>
  change γ (x : UnitAddCircle) = γ (y : UnitAddCircle) at hab
  change 1 / (N : ℝ) ≤ ‖(x : UnitAddCircle) - (y : UnitAddCircle)‖ at hcon
  set s := Int.fract (y - x) with hs
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  have hy : (y : UnitAddCircle) = ((x + s : ℝ) : UnitAddCircle) := by
    have : y = x + s + (⌊y - x⌋ : ℤ) := by
      have := Int.fract_add_floor (y - x); rw [← hs] at this; linarith
    conv_lhs => rw [this]
    rw [AddCircle.coe_add _ (x + s), coe_int, add_zero]
  have hnorm : ‖(x : UnitAddCircle) - (y : UnitAddCircle)‖ = min s (1 - s) := by
    rw [hy, AddCircle.coe_add, sub_add_cancel_left, norm_neg, norm_coe_of_mem hs0 hs1.le]
  rw [hnorm, le_min_iff] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [hy] at hab
  -- `s ≠ 1/N` and `s ≠ 1 - 1/N` by Lemma 3.1
  have hs1' : 1 / (N : ℝ) ≠ s := by
    intro h
    apply no_rot hu h0 hrot (k := 1) one_pos (by omega) (x : UnitAddCircle)
    rw [Nat.cast_one, h, ← AddCircle.coe_add, ← hab]
  have hs2' : 1 - 1 / (N : ℝ) ≠ s := by
    intro h
    apply no_rot hu h0 hrot (k := N - 1) (by omega) (by omega) (x : UnitAddCircle)
    have e : ((N - 1 : ℕ) : ℝ) / N = s := by
      rw [← h, Nat.cast_sub (by omega), Nat.cast_one]; field_simp
    rw [e, ← AddCircle.coe_add, ← hab]
  have h1' : 1 / (N : ℝ) < s := lt_of_le_of_ne h1 hs1'
  have h2' : s < 1 - 1 / (N : ℝ) := lt_of_le_of_ne (by linarith) (Ne.symm hs2')
  -- the rotated pair is linked with the given one
  refine hunl (x : UnitAddCircle) ((x + s : ℝ) : UnitAddCircle)
    ((x + 1 / N : ℝ) : UnitAddCircle) ((x + (s + 1 / N) : ℝ) : UnitAddCircle) hab ?_ ?_ ?_
  · rw [← add_assoc, AddCircle.coe_add, hrot, AddCircle.coe_add _ (x + s), hrot, hab]
  · have := no_rot hu h0 hrot (k := 1) one_pos (by omega) (x : UnitAddCircle)
    rw [Nat.cast_one, ← AddCircle.coe_add] at this
    exact this.symm
  · exact ⟨x, s, 1 / N, s + 1 / N, hNi, h1', by linarith, by linarith, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

end

/-! ### Theorem A(a) -/

/-- The expansion argument for `γ`: needs only Lemma 3.3, the semiconjugacy and `n + 1 ≤ N` (the pole!). -/
theorem injective_of_close {n N : ℕ} (hn : 2 ≤ n) (hnN : n + 1 ≤ N) {γ : UnitAddCircle → ℂ}
    (hmul : ∀ a b, γ a = γ b → γ (n • a) = γ (n • b))
    (hclose : ∀ a b, γ a = γ b → ‖a - b‖ < 1 / N) : Function.Injective γ := by
  intro a b hab
  by_contra hne
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnN' : (n : ℝ) + 1 ≤ N := by exact_mod_cast hnN
  set d := ‖a - b‖ with hd
  have hdpos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have key : ∀ k : ℕ, γ (n ^ k • a) = γ (n ^ k • b) ∧ ‖n ^ k • (a - b)‖ = (n : ℝ) ^ k * d := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hab, by simp [hd]⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have c1 := hclose _ _ ih1
      rw [← nsmul_sub, ih2] at c1
      have g1 : γ (n ^ (k + 1) • a) = γ (n ^ (k + 1) • b) := by
        have := hmul _ _ ih1
        rwa [← mul_nsmul', ← mul_nsmul', ← pow_succ'] at this
      refine ⟨g1, ?_⟩
      have c2 := hclose _ _ g1
      have hlt : (n : ℝ) * ((n : ℝ) ^ k * d) < n / N := by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        calc _ < (n : ℝ) * (1 / N) := mul_lt_mul_of_pos_left c1 hn0
          _ = n / N := by ring
      have hle : (n : ℝ) / N ≤ 1 - 1 / N := by
        rw [div_le_iff₀ hNpos]; field_simp; linarith
      have hNi : (0 : ℝ) < 1 / N := by positivity
      have e : n ^ (k + 1) • (a - b) = n • (n ^ k • (a - b)) := by
        rw [← mul_nsmul', ← pow_succ']
      have hnorm := norm_nsmul_eq (t := n ^ k • (a - b)) (n := n) (by rw [ih2]; linarith)
      rw [← nsmul_sub, e, hnorm, ih2] at c2
      rw [e, hnorm, ih2]
      rcases min_lt_iff.mp c2 with h | h
      · rw [min_eq_left (by linarith)]; ring
      · exfalso; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / d) (by exact_mod_cast hn : (1 : ℝ) < n)
  have c := hclose _ _ (key k).1
  rw [← nsmul_sub, (key k).2] at c
  have : 1 < (n : ℝ) ^ k * d := by rwa [div_lt_iff₀ hdpos] at hk
  have hN1 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  linarith

/-- The argument for `δ`. -/
theorem injective_trap {m N : ℕ} (hm : 1 ≤ m) (hmN : m < N) {γ δ : UnitAddCircle → ℂ}
    (hγ : Function.Injective γ)
    (hmul : ∀ s t, δ s = δ t → γ (m • s) = γ (m • t))
    (hclose : ∀ s t, δ s = δ t → ‖s - t‖ < 1 / N) : Function.Injective δ := by
  intro s t hst
  by_contra hne
  have h0 : m • (s - t) = 0 := by rw [nsmul_sub, hγ (hmul _ _ hst), sub_self]
  have hc := hclose _ _ hst
  obtain ⟨x, hx, hxn⟩ := exists_rep (s - t)
  rw [← hx, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hne; rw [← sub_eq_zero, ← hx]; simp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hk
    rcases mul_eq_zero.mp hk.symm with h | h
    · linarith
    · exact hx0 h
  have h1 : (1 : ℝ) ≤ m * |x| := by
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rwa [hk, abs_mul, Nat.abs_cast] at this
  rw [← hxn] at hc
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmN' : (m : ℝ) < N := by exact_mod_cast hmN
  rw [lt_div_iff₀ hNpos] at hc
  nlinarith [abs_nonneg x]

/-- The data which the article takes from complex analysis (Lemmas 2.1, 2.4 and 3.2) before the angle argument starts:
continuous parametrisations `γ`, `δ` of `∂B`, `∂T` with the relations (2.3), (2.4), avoiding `0`, and
rays which do not cross. -/
structure RayData (lam : ℂ) (n m : ℕ) (γ δ : UnitAddCircle → ℂ) : Prop where
  cont_γ : Continuous γ
  cont_δ : Continuous δ
  ne_γ : ∀ θ, γ θ ≠ 0
  ne_δ : ∀ t, δ t ≠ 0
  R_γ : ∀ θ, R lam n m (γ θ) = γ (n • θ)
  R_δ : ∀ t, R lam n m (δ t) = γ (m • t)
  rot_γ : ∀ θ, γ (θ + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) * γ θ
  rot_δ : ∀ t, δ (t - ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) * δ t
  unl_γ : Unlinked γ
  unl_δ : Unlinked δ

/-- **Theorem A(a)**: `γ` and `δ` are injective, hence homeomorphisms onto their images `β` and `τ`. -/
theorem theoremA {lam : ℂ} {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {γ δ : UnitAddCircle → ℂ}
    (h : RayData lam n m γ δ) :
    Topology.IsClosedEmbedding γ ∧ Topology.IsClosedEmbedding δ := by
  have hω := omega_prim (N := n + m) (by omega)
  have cγ : ∀ a b, γ a = γ b → ‖a - b‖ < 1 / (n + m : ℕ) := fun a b hab =>
    coland_close (by omega) hω h.ne_γ h.rot_γ h.unl_γ hab
  have hω0 : omega (n + m) ≠ 0 := by unfold omega; exact exp_ne_zero _
  have rδ : ∀ t, δ (t + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = (omega (n + m))⁻¹ * δ t := by
    intro t
    have := h.rot_δ (t + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle))
    rw [add_sub_cancel_right] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
  have cδ : ∀ a b, δ a = δ b → ‖a - b‖ < 1 / (n + m : ℕ) := fun a b hab =>
    coland_close (by omega) hω.inv h.ne_δ rδ h.unl_δ hab
  have iγ : Function.Injective γ := injective_of_close hn (by omega)
    (fun a b hab => by rw [← h.R_γ, ← h.R_γ, hab]) cγ
  have iδ : Function.Injective δ := injective_trap hm (by omega) iγ
    (fun a b hab => by rw [← h.R_δ, ← h.R_δ, hab]) cδ
  exact ⟨h.cont_γ.isClosedEmbedding iγ, h.cont_δ.isClosedEmbedding iδ⟩

end Gasket
