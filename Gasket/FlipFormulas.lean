import Gasket.Basics
import Mathlib.Tactic.LinearCombination

/-!
# Example 6.6: the formulas over `ℂ`
-/

namespace Gasket

open Complex ComplexConjugate

/-- `R ∘ ι = -conj ∘ R` for `n = m` even, `λ = -ℓ`, `ι(z) = a / z̄` with `aⁿ = ℓ`. -/
theorem R_iota {n : ℕ} (hn : Even n) {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) :
    R (-(a ^ n : ℝ) : ℂ) n n (a / conj z) = -conj (R (-(a ^ n : ℝ) : ℂ) n n z) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hz' : conj z ≠ 0 := by simpa using hz
  unfold R
  simp only [map_add, map_div₀, map_neg, map_pow, conj_ofReal, div_pow, ofReal_pow]
  have h1 := pow_ne_zero n ha'
  have h2 := pow_ne_zero n hz'
  field_simp
  ring

/-- `ι` fixes the free critical points. -/
theorem iota_crit {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {c : ℂ}
    (hc : c ∈ Crit (-(a ^ n : ℝ) : ℂ) n n) : (a : ℂ) / conj c = c := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc' : c ^ (n + n) = n * (-(a ^ n : ℝ) : ℂ) / n := hc
  rw [mul_div_cancel_left₀ _ hn'] at hc'
  have h1 : (‖c‖ ^ 2) ^ n = a ^ n := by
    have := congrArg norm hc'
    rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    rw [← pow_mul, ← this]; congr 1; ring
  have h2 : ‖c‖ ^ 2 = a := (pow_left_inj₀ (by positivity) ha.le (by omega)).1 h1
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [norm_zero] at h2; norm_num at h2; exact ha.ne h2
  have hz' : conj c ≠ 0 := by simpa using hc0
  rw [div_eq_iff hz', Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]

/-- `z ↦ -z̄` fixes the free critical values. -/
theorem reflection_crit_value {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 < l) {c : ℂ}
    (hc : c ∈ Crit (-l : ℂ) n n) : -conj (R (-l : ℂ) n n c) = R (-l : ℂ) n n c := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlam : (-l : ℂ) ≠ 0 := by simpa using hl.ne'
  have hc0 := crit_ne_zero hlam hn hn hc
  rw [crit_value hn hn hc0 hc]
  have hsq : (c ^ n) ^ 2 = ((-l : ℝ) : ℂ) := by
    have hc' : c ^ (n + n) = n * (-l : ℂ) / n := hc
    rw [mul_div_cancel_left₀ _ hn'] at hc'
    rw [← pow_mul, mul_two, hc']; push_cast; ring
  -- a complex number with negative real square is purely imaginary
  have him : conj (c ^ n) = -(c ^ n) := by
    set w := c ^ n
    have h1 := congrArg Complex.im hsq
    have h2 := congrArg Complex.re hsq
    rw [pow_two, Complex.mul_im, Complex.ofReal_im] at h1
    rw [pow_two, Complex.mul_re, Complex.ofReal_re] at h2
    have : w.re = 0 := by
      by_contra h
      have : w.im = 0 := by
        have : w.re * w.im = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h
      rw [this] at h2; nlinarith [mul_self_nonneg w.re]
    apply Complex.ext <;> simp [this]
  rw [map_mul, him]
  simp

/-- For `n = m` neighbouring critical points have opposite critical values: `R(ωc) = -R(c)`. -/
theorem crit_value_neg {n : ℕ} (hn : 1 ≤ n) (lam c : ℂ) :
    R lam n n (omega (n + n) * c) = -R lam n n c := by
  have hN : n + n ≠ 0 := by omega
  rw [R_rot (omega_ne_zero _) (omega_pow_self hN)]
  have : omega (n + n) ^ n = -1 := by
    rw [omega, ← Complex.exp_nat_mul]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [show (n : ℂ) * (2 * Real.pi * I / (n + n : ℕ)) = Real.pi * I by push_cast; field_simp; ring]
    exact Complex.exp_pi_mul_I
  rw [this]; ring

end Gasket
