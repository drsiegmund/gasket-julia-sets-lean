import Gasket.Basics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Section 8.3: the computations for Lemma 8.8 and Theorem 8.7
-/

namespace Gasket

open Complex

/-- `r_N`, formula (8.4) of the article. -/
noncomputable def rN (N : ℕ) (k : ℤ) : ℝ :=
  Real.sin (Real.pi / N) / (Real.sin (Real.pi / N) + Real.sin ((2 * k - 1) * Real.pi / N))

/-- the homothety with centre `ω^i` and ratio `r` -/
noncomputable def hom (N : ℕ) (r : ℝ) (i : ℤ) (z : ℂ) : ℂ := omega N ^ i + r * (z - omega N ^ i)

theorem omega_zpow (N : ℕ) (k : ℤ) : omega N ^ k = exp (2 * k * (Real.pi / N : ℝ) * I) := by
  rw [omega, ← exp_int_mul]; congr 1; push_cast; ring

/-- `f_0(ω^k) = f_1(ω^{1-k})`, by the choice of `r_N`. -/
theorem touching_point {N : ℕ} {k : ℤ}
    (h : Real.sin (Real.pi / N) + Real.sin ((2 * k - 1) * Real.pi / N) ≠ 0) :
    hom N (rN N k) 0 (omega N ^ k) = hom N (rN N k) 1 (omega N ^ (1 - k)) := by
  set a : ℝ := Real.pi / N with ha
  have e2 : (2 * k - 1) * Real.pi / N = (2 * k - 1) * a := by rw [ha]; ring
  have h' : (sin a + sin ((2 * k - 1) * a) : ℂ) ≠ 0 := by
    rw [e2] at h; exact_mod_cast h
  have hr : (rN N k : ℂ) = sin a / (sin a + sin ((2 * k - 1) * a)) := by
    rw [rN, e2, ← ha]; push_cast; rfl
  simp only [hom, omega_zpow, hr]
  rw [← ha]
  -- everything in terms of `ζ = exp(ia)` and `η = exp((2k-1)ia)`
  set ζ := exp (a * I) with hζ
  set η := exp ((2 * k - 1) * a * I) with hη
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  have hη0 : η ≠ 0 := exp_ne_zero _
  have e0 : exp (2 * ((0 : ℤ) : ℂ) * a * I) = 1 := by simp
  have e1 : exp (2 * ((1 : ℤ) : ℂ) * a * I) = ζ * ζ := by rw [hζ, ← exp_add]; congr 1; push_cast; ring
  have e3 : exp (2 * (k : ℂ) * a * I) = ζ * η := by rw [hζ, hη, ← exp_add]; congr 1; ring
  have e4 : exp (2 * ((1 - k : ℤ) : ℂ) * a * I) = ζ * η⁻¹ := by
    rw [hζ, hη, ← exp_neg, ← exp_add]; congr 1; push_cast; ring
  have s1 : sin a = (ζ⁻¹ - ζ) * I / 2 := by rw [Complex.sin, hζ, ← exp_neg]; congr 4; ring
  have s2 : sin ((2 * k - 1) * a) = (η⁻¹ - η) * I / 2 := by rw [Complex.sin, hη, ← exp_neg]; congr 4; ring
  rw [e0, e1, e3, e4]
  have key : (1 - ζ * ζ) * (sin a + sin ((2 * k - 1) * a))
      = sin a * (ζ * η⁻¹ - ζ * ζ - (ζ * η - 1)) := by
    rw [s1, s2]; field_simp; ring
  set r : ℂ := sin a / (sin a + sin ((2 * k - 1) * a)) with hrdef
  have hD : r * (sin a + sin ((2 * k - 1) * a)) = sin a := div_mul_cancel₀ _ h'
  have h3 : 1 - ζ * ζ = r * (ζ * η⁻¹ - ζ * ζ - (ζ * η - 1)) := by
    apply mul_right_cancel₀ h'
    rw [key]
    linear_combination -(ζ * η⁻¹ - ζ * ζ - (ζ * η - 1)) * hD
  linear_combination h3

/-- The denominator of `r_N` is positive for `N ≥ 3`, `k = ⌊N/4⌋ + 1`. -/
theorem denominator_pos {N : ℕ} (hN : 3 ≤ N) {k : ℤ} (hk : k = (N / 4 : ℕ) + 1) :
    0 < Real.sin (Real.pi / N) + Real.sin ((2 * k - 1) * Real.pi / N) := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have k1 : (1 : ℝ) ≤ 2 * k - 1 := by
    have : (1 : ℤ) ≤ 2 * k - 1 := by omega
    exact_mod_cast this
  have k2 : (2 * k - 1 : ℝ) < N := by
    have : (2 * k - 1 : ℤ) < N := by omega
    exact_mod_cast this
  apply add_pos
  · apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hN0]; nlinarith [Real.pi_pos]
  · apply Real.sin_pos_of_pos_of_lt_pi
    · apply div_pos (mul_pos (by linarith) Real.pi_pos) hN0
    · rw [div_lt_iff₀ hN0]; nlinarith [Real.pi_pos]

/-- For `N` not divisible by `4` and `k = ⌊N/4⌋ + 1` the height `sin((2l-1)π/N)` is maximal exactly for `l ≡ k`;
here `l` runs through the representatives with `|4l-2-N| ≤ 2N`. -/
theorem max_height {N : ℕ} (hN : 0 < N) (h4 : ¬ 4 ∣ N) {k l : ℤ} (hk : k = (N / 4 : ℕ) + 1) (hl : l ≠ k)
    (hl' : |4 * l - 2 - N| ≤ 2 * N) :
    Real.sin ((2 * l - 1) * Real.pi / N) < Real.sin ((2 * k - 1) * Real.pi / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∀ j : ℤ, Real.sin ((2 * j - 1) * Real.pi / N) = Real.cos (((|4 * j - 2 - N| : ℤ) : ℝ) * Real.pi / (2 * N)) := by
    intro j
    have : ((|4 * j - 2 - N| : ℤ) : ℝ) * Real.pi / (2 * N) = |(4 * j - 2 - N) * Real.pi / (2 * N)| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]; push_cast; rfl
    rw [this, Real.cos_abs, ← Real.cos_pi_div_two_sub, ← Real.cos_neg]
    congr 1; field_simp; ring
  have hlt : |4 * k - 2 - (N : ℤ)| < |4 * l - 2 - (N : ℤ)| := by
    have : (N : ℤ) = 4 * (N / 4 : ℕ) + (N % 4 : ℕ) := by exact_mod_cast (Nat.div_add_mod N 4).symm
    have h1 : N % 4 ≠ 0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
    have h2 : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [abs_lt, lt_abs]
    rcases lt_or_gt_of_ne hl with h | h
    · constructor
      · by_cases h : 4 * l - 2 - (N : ℤ) ≤ 0
        · rw [abs_of_nonpos h]; omega
        · omega
      · right; omega
    · constructor
      · rw [abs_of_nonneg (by omega)]; omega
      · left; omega
  rw [e, e]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · have : ((|4 * l - 2 - N| : ℤ) : ℝ) ≤ 2 * N := by exact_mod_cast hl'
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  · have : ((|4 * k - 2 - N| : ℤ) : ℝ) < ((|4 * l - 2 - N| : ℤ) : ℝ) := by exact_mod_cast hlt
    gcongr

/-- `q_i(x_i) = ω^{ni+k}` and `q_{i+1}(x_i) = ω^{ni+n-k}` agree if and only if `n ≡ 2k (mod N)`. -/
theorem pieces_fit {N : ℕ} (hN : N ≠ 0) (n k i : ℤ) :
    omega N ^ ((n - 1) * i) * omega N ^ (i + k) = omega N ^ ((n - 1) * (i + 1)) * omega N ^ (i + 1 - k)
      ↔ (N : ℤ) ∣ n - 2 * k := by
  have h0 : omega N ≠ 0 := exp_ne_zero _
  rw [← zpow_add₀ h0, ← zpow_add₀ h0, ← (omega_prim hN).zpow_eq_one_iff_dvd, eq_comm, ← div_eq_one_iff_eq (zpow_ne_zero _ h0),
    ← zpow_sub₀ h0]
  have : (n - 1) * (i + 1) + (i + 1 - k) - ((n - 1) * i + (i + k)) = n - 2 * k := by ring
  rw [this]

/-- The recoding `𝗎` of Lemma 8.10: `s_j ↦ s_j - (n-1)(s_0 + ... + s_{j-1})`. -/
def recode {N : ℕ} (n : ZMod N) (s : ℕ → ZMod N) (j : ℕ) : ZMod N := s j - (n - 1) * ∑ i ∈ Finset.range j, s i

/-- `i⟨l⟩ = (i, l, nl, n²l, …)` -/
def seq {N : ℕ} (n i l : ZMod N) : ℕ → ZMod N
  | 0 => i
  | j + 1 => n ^ j * l

theorem recode_seq {N : ℕ} (n i l : ZMod N) (j : ℕ) : recode n (seq n i l) (j + 1) = l - (n - 1) * i := by
  induction j with
  | zero => simp [recode, seq]
  | succ j ih =>
    simp only [recode] at ih ⊢
    rw [Finset.sum_range_succ]
    simp only [seq, pow_succ] at ih ⊢
    linear_combination ih

/-- `𝗎(i⟨l⟩) = i (i+a)^∞` and `𝗎((i+1)⟨l⟩) = (i+1)(i+1+a-n)^∞` for `l = ni+a`. -/
theorem recode_pairs {N : ℕ} (n i a : ZMod N) (j : ℕ) :
    recode n (seq n i (n * i + a)) 0 = i ∧ recode n (seq n (i + 1) (n * i + a)) 0 = i + 1 ∧
    recode n (seq n i (n * i + a)) (j + 1) = i + a ∧
    recode n (seq n (i + 1) (n * i + a)) (j + 1) = i + 1 + a - n := by
  refine ⟨by simp [recode, seq], by simp [recode, seq], ?_, ?_⟩ <;> rw [recode_seq] <;> ring

end Gasket
