import Gasket.Basics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proposition 8.5: the real parameter `λ_*` and its closed forms
-/

namespace Gasket

open Real

/-- Equation (8.1) has exactly one positive solution, and it is greater than `1`. -/
theorem exists_unique_ystar {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ y : ℝ, (0 < y ∧ (m : ℝ) * y ^ (n + m) = (n + m) * y ^ m + n) ∧ 1 < y ∧
      ∀ z : ℝ, 0 < z → (m : ℝ) * z ^ (n + m) = (n + m) * z ^ m + n → z = y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- the equation in the form `y^m (m y^n - N) = n`
  have form : ∀ y : ℝ, (m : ℝ) * y ^ (n + m) = (n + m) * y ^ m + n ↔ y ^ m * (m * y ^ n - (n + m)) = n := by
    intro y; rw [pow_add]; constructor <;> intro h <;> linarith
  have big : ∀ y : ℝ, 0 < y → y ^ m * (m * y ^ n - (n + m)) = n → 0 < m * y ^ n - (n + m) ∧ 1 < y := by
    intro y hy h
    have h1 : 0 < m * y ^ n - (n + m) := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hy m).le hc
      linarith
    refine ⟨h1, ?_⟩
    by_contra hc
    push Not at hc
    have : y ^ n ≤ 1 := pow_le_one₀ hy.le hc
    nlinarith
  have ex : ∃ y ∈ Set.Icc (0 : ℝ) (n + (n + m)), y ^ m * (m * y ^ n - (n + m)) = n := by
    have hc : ContinuousOn (fun y : ℝ => y ^ m * (m * y ^ n - (n + m))) (Set.Icc 0 (n + (n + m))) := by
      apply Continuous.continuousOn; fun_prop
    have := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ n + (n + m)) hc
    apply this
    constructor
    · simp only [zero_pow (by omega : m ≠ 0), zero_mul]; linarith
    · have hY : (1 : ℝ) ≤ n + (n + m) := by linarith
      set Y : ℝ := n + (n + m) with hYd
      have a1 : (1 : ℝ) ≤ Y ^ m := one_le_pow₀ hY
      have a2 : Y ≤ Y ^ n := le_self_pow₀ hY (by omega)
      have a3 : (n : ℝ) ≤ m * Y ^ n - (n + m) := by nlinarith
      change (n : ℝ) ≤ Y ^ m * (m * Y ^ n - (n + m))
      nlinarith
  obtain ⟨y, ⟨hy0, _⟩, hy⟩ := ex
  have hypos : 0 < y := by
    rcases eq_or_lt_of_le hy0 with h | h
    · rw [← h, zero_pow (by omega : m ≠ 0), zero_mul] at hy; linarith
    · exact h
  have mono : ∀ a b : ℝ, 0 < a → a < b → a ^ m * (m * a ^ n - (n + m)) = n →
      b ^ m * (m * b ^ n - (n + m)) = n → False := by
    intro a b ha hab h1 h2
    have g1 := (big a ha h1).1
    have p1 : a ^ m < b ^ m := pow_lt_pow_left₀ hab ha.le (by omega)
    have p2 : a ^ n < b ^ n := pow_lt_pow_left₀ hab ha.le (by omega)
    have p3 : m * a ^ n - (n + m) < m * b ^ n - ((n : ℝ) + m) := by nlinarith
    have := mul_lt_mul'' p1 p3 (pow_pos ha m).le g1.le
    linarith
  refine ⟨y, ⟨hypos, (form y).2 hy⟩, (big y hypos hy).2, fun z hz h => ?_⟩
  rcases lt_trichotomy z y with h' | h' | h'
  · exact (mono z y hz h' ((form z).1 h) hy).elim
  · exact h'
  · exact (mono y z hypos h' hy ((form z).1 h)).elim

/-- The positive solution `y_*` of (8.1). -/
noncomputable def ystar (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : ℝ := (exists_unique_ystar hn hm).choose

/-- `λ_* = -(n/m) ((m/N) y_*)^(N/(n-1))`. -/
noncomputable def lamstar (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : ℝ :=
  -(n / m) * (m / (n + m) * ystar n m hn hm) ^ (((n : ℝ) + m) / (n - 1))

theorem ystar_spec {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < ystar n m hn hm ∧ (m : ℝ) * ystar n m hn hm ^ (n + m) = (n + m) * ystar n m hn hm ^ m + n :=
  (exists_unique_ystar hn hm).choose_spec.1

theorem ystar_unique {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {z : ℝ} (hz : 0 < z)
    (h : (m : ℝ) * z ^ (n + m) = (n + m) * z ^ m + n) : z = ystar n m hn hm :=
  (exists_unique_ystar hn hm).choose_spec.2.2 z hz h

/-- **The positive fixed point** (Lemma 8.4): `h(x) = x^n - ℓ/x^m` has exactly one fixed point `p₊` in `(0,∞)`; it satisfies `p₊ > 1`. -/
theorem exists_unique_fixed {n m : ℕ} (hn : 2 ≤ n) {l : ℝ} (hl : 0 < l) :
    ∃ p : ℝ, 1 < p ∧ p ^ n - l / p ^ m = p ∧ ∀ x : ℝ, 0 < x → x ^ n - l / x ^ m = x → x = p := by
  have form : ∀ x : ℝ, 0 < x → (x ^ n - l / x ^ m = x ↔ x ^ (m + 1) * (x ^ (n - 1) - 1) = l) := by
    intro x hx
    have hxm := (pow_pos hx m).ne'
    have e : x ^ n = x * x ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e, pow_succ]
    constructor
    · intro h; field_simp at h; linear_combination h
    · intro h; field_simp; linear_combination h
  have big : ∀ x : ℝ, 0 < x → x ^ (m + 1) * (x ^ (n - 1) - 1) = l → 1 < x := by
    intro x hx h
    by_contra hc
    push Not at hc
    have h1 : x ^ (n - 1) ≤ 1 := pow_le_one₀ hx.le hc
    have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hx (m + 1)).le (by linarith : x ^ (n - 1) - 1 ≤ 0)
    linarith
  have ex : ∃ x ∈ Set.Icc (1 : ℝ) (1 + l), x ^ (m + 1) * (x ^ (n - 1) - 1) = l := by
    have hc : ContinuousOn (fun x : ℝ => x ^ (m + 1) * (x ^ (n - 1) - 1)) (Set.Icc 1 (1 + l)) := by
      apply Continuous.continuousOn; fun_prop
    apply intermediate_value_Icc (by linarith) hc
    constructor
    · simp; exact hl.le
    · have h1 : (1 : ℝ) ≤ 1 + l := by linarith
      have a1 : 1 ≤ (1 + l) ^ (m + 1) := one_le_pow₀ h1
      have a2 : 1 + l ≤ (1 + l) ^ (n - 1) := le_self_pow₀ h1 (by omega)
      change l ≤ (1 + l) ^ (m + 1) * ((1 + l) ^ (n - 1) - 1)
      nlinarith
  have mono : ∀ a b : ℝ, 1 < a → a < b → a ^ (m + 1) * (a ^ (n - 1) - 1) < b ^ (m + 1) * (b ^ (n - 1) - 1) := by
    intro a b ha hab
    have ha0 : 0 < a := by linarith
    have p1 : a ^ (m + 1) < b ^ (m + 1) := pow_lt_pow_left₀ hab ha0.le (by omega)
    have p2 : a ^ (n - 1) < b ^ (n - 1) := pow_lt_pow_left₀ hab ha0.le (by omega)
    have p3 : 1 < a ^ (n - 1) := one_lt_pow₀ ha (by omega)
    exact mul_lt_mul'' p1 (by linarith) (pow_pos ha0 _).le (by linarith)
  obtain ⟨p, ⟨hp1, _⟩, hp⟩ := ex
  have hp0 : 0 < p := by linarith
  refine ⟨p, big p hp0 hp, (form p hp0).2 hp, fun x hx h => ?_⟩
  have hx' := (form x hx).1 h
  rcases lt_trichotomy x p with h' | h' | h'
  · have := mono x p (big x hx hx') h'; linarith
  · exact h'
  · have := mono p x (big p hp0 hp) h'; linarith

/-- The multiplier at `p₊` is greater than `n`; in particular `p₊` is repelling. -/
theorem multiplier_gt {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {l p : ℝ} (hl : 0 < l) (hp : 1 < p) :
    (n : ℝ) < n * p ^ (n - 1) + m * l / p ^ (m + 1) := by
  have h1 : 1 < p ^ (n - 1) := one_lt_pow₀ hp (by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := by linarith
  have : 0 < m * l / p ^ (m + 1) := by positivity
  nlinarith

/-- **The computation for Proposition 8.5, Block 2**: for `ℓ > 0` put `s = (mℓ/n)^{1/N}`, that is `s^N = mℓ/n`. The modulus `(N/m) sⁿ` of the
free critical values is a fixed point of `h` iff `-ℓ = λ_*`. -/
theorem fixed_iff_lamstar {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {l s : ℝ} (hs : 0 < s)
    (hsl : s ^ (n + m) = m * l / n) :
    ((((n : ℝ) + m) / m * s ^ n) ^ n - l / (((n : ℝ) + m) / m * s ^ n) ^ m = ((n : ℝ) + m) / m * s ^ n) ↔
      -l = lamstar n m (by omega) hm := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < n + m := by linarith
  set y : ℝ := (n + m) / m * s ^ (n - 1) with hy
  have hy0 : 0 < y := by positivity
  have hsn : s ^ n = s ^ (n - 1) * s := by rw [← pow_succ]; congr 1; omega
  have hx : ((n : ℝ) + m) / m * s ^ n = y * s := by rw [hy, hsn]; ring
  have hsy : s ^ (n - 1) = m / (n + m) * y := by rw [hy]; field_simp
  have hl : l = n / m * s ^ (n + m) := by rw [hsl]; field_simp
  have hsN : s ^ (n + m) = m / (n + m) * y * s ^ (m + 1) := by
    rw [← hsy, ← pow_add]; congr 1; omega
  clear_value y
  -- the fixed point equation is equation (8.1) for `y`
  have key : ((y * s) ^ n - l / (y * s) ^ m = y * s) ↔ (m : ℝ) * y ^ (n + m) = (n + m) * y ^ m + n := by
    have hsm := (pow_pos hs m).ne'
    have hym := (pow_pos hy0 m).ne'
    have e1 : (y * s) ^ n - l / (y * s) ^ m - y * s
        = (y * s) / ((n + m) * y ^ m) * (m * y ^ (n + m) - ((n + m) * y ^ m + n)) := by
      have a1 : (y * s) ^ n = y ^ n * (m / (n + m) * y * s) := by rw [mul_pow, hsn, hsy]
      have a2 : l / (y * s) ^ m = n / m * (m / (n + m) * y * s) / y ^ m := by
        rw [hl, hsN, mul_pow, pow_succ s m]; field_simp
      rw [a1, a2, pow_add]
      field_simp
      ring
    rw [← sub_eq_zero, e1, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]
  rw [hx, key]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsrpow : (s ^ (n - 1)) ^ (((n : ℝ) + m) / (n - 1)) = s ^ (n + m) := by
    rw [← Real.rpow_natCast s (n - 1), ← Real.rpow_mul hs.le, ← Real.rpow_natCast s (n + m)]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  constructor
  · intro h
    have := ystar_unique (by omega) hm hy0 h
    rw [lamstar, ← this, ← hsy, hsrpow, hl]; ring
  · intro h
    have hys := ystar_spec (n := n) (m := m) (by omega) hm
    set Y := ystar n m (by omega) hm with hYd
    rw [lamstar, ← hYd] at h
    have h1 : (s ^ (n - 1)) ^ (((n : ℝ) + m) / (n - 1)) = (m / (n + m) * Y) ^ (((n : ℝ) + m) / (n - 1)) := by
      rw [hsrpow]
      have : (n : ℝ) / m * s ^ (n + m) = n / m * (m / (n + m) * Y) ^ (((n : ℝ) + m) / (n - 1)) := by
        rw [← hl]; linarith
      exact mul_left_cancel₀ (by positivity) this
    have h2 : s ^ (n - 1) = m / (n + m) * Y := by
      have hY0 := hys.1
      exact (Real.rpow_left_inj (by positivity) (by positivity) (by positivity)).1 h1
    have : y = Y := by rw [hy, h2]; field_simp
    rw [this]; exact hys.2

/-- The critical values for real `λ = -ℓ` and even `n = 2q`: with `c = s e^{iπ(2k+1)/N}`, `R(c) = ω^{(2k+1)q} (N/m) sⁿ`. -/
theorem crit_value_real {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) {l s : ℝ} (hs : 0 < s)
    (hsl : s ^ (2 * q + m) = m * l / (2 * q : ℕ)) (k : ℕ) :
    let c : ℂ := s * Complex.exp (Real.pi * Complex.I * (2 * k + 1) / (2 * q + m : ℕ))
    c ∈ Crit (-l : ℂ) (2 * q) m ∧
      R (-l : ℂ) (2 * q) m c
        = omega (2 * q + m) ^ ((2 * k + 1) * q) * (((2 * q + m : ℕ) : ℝ) / m * s ^ (2 * q) : ℝ) := by
  intro c
  have hN : ((2 * q + m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * q + m ≠ 0)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hc0 : c ≠ 0 := mul_ne_zero hs' (Complex.exp_ne_zero _)
  have hc : c ∈ Crit (-l : ℂ) (2 * q) m := by
    change c ^ (2 * q + m) = m * (-l : ℂ) / (2 * q : ℕ)
    have e1 : (Complex.exp (Real.pi * Complex.I * (2 * k + 1) / (2 * q + m : ℕ))) ^ (2 * q + m) = -1 := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hN]
      have : (Real.pi : ℂ) * Complex.I * (2 * k + 1) = Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have e2 : (s : ℂ) ^ (2 * q + m) = m * l / (2 * q : ℕ) := by exact_mod_cast hsl
    rw [mul_pow, e1, e2]; ring
  refine ⟨hc, ?_⟩
  rw [crit_value (by omega) hm hc0 hc]
  have e : (Complex.exp (Real.pi * Complex.I * (2 * k + 1) / (2 * q + m : ℕ))) ^ (2 * q)
      = omega (2 * q + m) ^ ((2 * k + 1) * q) := by
    rw [omega, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, e]; push_cast; ring

/-- **Proposition 8.5, Block 2**: let `n = 2q` be even, `ℓ > 0` and let `p > 0` be the positive fixed point of `R_{-ℓ}`.
All free critical values have the form `ω^j p` if and only if `-ℓ = λ_*`. -/
theorem all_critical_values_iff {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) {l p : ℝ} (hl : 0 < l) (hp : 0 < p)
    (hfix : p ^ (2 * q) - l / p ^ m = p) :
    (∀ c ∈ Crit (-l : ℂ) (2 * q) m, ∃ j : ℕ, R (-l : ℂ) (2 * q) m c = omega (2 * q + m) ^ j * p) ↔
      -l = lamstar (2 * q) m (by omega) hm := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hNne : 2 * q + m ≠ 0 := by omega
  obtain ⟨s, hs, hsl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ (2 * q + m) = m * l / (2 * q : ℕ) := by
    refine ⟨(m * l / (2 * q : ℕ)) ^ ((2 * q + m : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
    exact Real.rpow_inv_natCast_pow (by positivity) hNne
  set x : ℝ := ((2 * q + m : ℕ) : ℝ) / m * s ^ (2 * q) with hx
  have hx0 : 0 < x := by positivity
  have hstep := fixed_iff_lamstar (n := 2 * q) (m := m) (by omega) hm hs hsl
  have hxe : (((2 * q : ℕ) : ℝ) + m) / m * s ^ (2 * q) = x := by rw [hx]; push_cast; ring
  rw [hxe] at hstep
  have huniq : x ^ (2 * q) - l / x ^ m = x ↔ x = p := by
    obtain ⟨p', _, _, h⟩ := exists_unique_fixed (n := 2 * q) (m := m) (by omega) hl
    constructor
    · intro h'; rw [h x hx0 h', h p hp hfix]
    · rintro h'; rw [h']; exact hfix
  rw [← hstep, huniq]
  have hωabs : ∀ j : ℕ, ‖omega (2 * q + m) ^ j‖ = 1 := fun j => by
    rw [norm_pow, (omega_prim hNne).norm'_eq_one hNne, one_pow]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := crit_value_real hq hm hs hsl 0
    obtain ⟨j, hj⟩ := h _ h1
    rw [h2] at hj
    have := congrArg norm hj
    rw [norm_mul, norm_mul, hωabs, hωabs, one_mul, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg hp.le] at this
    exact this
  · intro h c hc
    -- every critical point is `ω^i` times the first one
    obtain ⟨h1, h2⟩ := crit_value_real hq hm hs hsl 0
    set c₀ : ℂ := s * Complex.exp (Real.pi * Complex.I * (2 * (0 : ℕ) + 1) / (2 * q + m : ℕ)) with hc₀
    have hlam : (-l : ℂ) ≠ 0 := by simpa using hl.ne'
    have hc00 := crit_ne_zero hlam (by omega) hm h1
    have hu : (c / c₀) ^ (2 * q + m) = 1 := by
      have a1 : c ^ (2 * q + m) = _ := hc
      have a2 : c₀ ^ (2 * q + m) = _ := h1
      rw [div_pow, a1, ← a2, div_self (pow_ne_zero _ hc00)]
    have : NeZero (2 * q + m) := ⟨hNne⟩
    obtain ⟨i, _, hi⟩ := (omega_prim hNne).eq_pow_of_pow_eq_one hu
    have hci : c = omega (2 * q + m) ^ i * c₀ := by rw [hi, div_mul_cancel₀ _ hc00]
    refine ⟨i * (2 * q) + (2 * 0 + 1) * q, ?_⟩
    rw [hci, R_rot (pow_ne_zero _ (omega_ne_zero _))
      (by rw [← pow_mul, mul_comm i, pow_mul, omega_pow_self hNne, one_pow]), h2, ← hx, h, pow_add, ← pow_mul]
    ring

/-! ### Closed forms (Proposition 8.5, Block 6) -/

/-- For `n = 2m`: `y_*^m = 2` and `λ_* = -2 (2^{1/m}/3)^{3m/(2m-1)}`. -/
theorem lamstar_two_mul {m : ℕ} (hm : 1 ≤ m) :
    lamstar (2 * m) m (by omega) hm = -2 * ((2 : ℝ) ^ (1 / (m : ℝ)) / 3) ^ (3 * (m : ℝ) / (2 * m - 1)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : (2 : ℝ) ^ (1 / (m : ℝ)) = ystar (2 * m) m (by omega) hm := by
    apply ystar_unique (by omega) hm (by positivity)
    have h2 : ((2 : ℝ) ^ (1 / (m : ℝ))) ^ m = 2 := by
      rw [one_div]; exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
    have h3 : ((2 : ℝ) ^ (1 / (m : ℝ))) ^ (2 * m + m) = 8 := by
      rw [show 2 * m + m = m * 3 by ring, pow_mul, h2]; norm_num
    rw [h2, h3]; push_cast; ring
  rw [lamstar, ← hy]
  congr 1
  · push_cast; field_simp
  · congr 1
    · push_cast; field_simp; ring
    · push_cast; congr 1; ring

/-- For `n = m`: `y_*^n = 1 + √2` and `λ_* = -((1+√2)/2^n)^{2/(n-1)}`. -/
theorem lamstar_self {n : ℕ} (hn : 2 ≤ n) :
    lamstar n n (by omega) (by omega) = -((1 + √2) / 2 ^ n) ^ (2 / ((n : ℝ) - 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : (0 : ℝ) < 1 + √2 := by positivity
  have h2 : ((1 + √2) ^ ((n : ℝ)⁻¹)) ^ n = 1 + √2 := Real.rpow_inv_natCast_pow hpos.le (by omega)
  have hy : (1 + √2) ^ ((n : ℝ)⁻¹) = ystar n n (by omega) (by omega) := by
    apply ystar_unique (by omega) (by omega) (by positivity)
    rw [pow_add, h2]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (n : ℝ) * this
  have hyn : ystar n n (by omega) (by omega) ^ n = 1 + √2 := by rw [← hy, h2]
  have hy0 := (ystar_spec (n := n) (m := n) (by omega) (by omega)).1
  set Y := ystar n n (by omega) (by omega) with hY
  rw [lamstar, ← hY]
  have e1 : (n : ℝ) / (n + n) * Y = Y / 2 := by field_simp; ring
  have e2 : (1 + √2) / 2 ^ n = (Y / 2) ^ (n : ℝ) := by rw [Real.rpow_natCast, div_pow, hyn]
  rw [e1, e2, ← Real.rpow_mul (by positivity), div_self hn0.ne']
  have e3 : ((n : ℝ) + n) / (n - 1) = n * (2 / (n - 1)) := by ring
  rw [e3]; ring

/-- `λ_* = -16/27` for `(n,m) = (2,1)`. -/
theorem lamstar_2_1 : lamstar 2 1 (by norm_num) (by norm_num) = -16 / 27 := by
  have h := lamstar_two_mul (m := 1) (by norm_num)
  have h' : lamstar 2 1 (by norm_num) (by norm_num) = lamstar (2 * 1) 1 (by norm_num) (by norm_num) := rfl
  rw [h', h]
  have e : (3 * ((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) - 1)) = ((3 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_natCast]; norm_num

/-- `λ_* = -4/9` for `(n,m) = (4,2)`. -/
theorem lamstar_4_2 : lamstar 4 2 (by norm_num) (by norm_num) = -4 / 9 := by
  have h := lamstar_two_mul (m := 2) (by norm_num)
  have h' : lamstar 4 2 (by norm_num) (by norm_num) = lamstar (2 * 2) 2 (by norm_num) (by norm_num) := rfl
  rw [h', h]
  have e : (3 * ((2 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ) - 1)) = ((2 : ℕ) : ℝ) := by norm_num
  have e2 : (2 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = √2 := by rw [Real.sqrt_eq_rpow]; norm_num
  rw [e, Real.rpow_natCast, e2, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `λ_* = -(3+2√2)/16` for `n = m = 2`. -/
theorem lamstar_2_2 : lamstar 2 2 (by norm_num) (by norm_num) = -(3 + 2 * √2) / 16 := by
  have h := lamstar_self (n := 2) (by norm_num)
  have e : (2 / (((2 : ℕ) : ℝ) - 1)) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h, e, Real.rpow_natCast]
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-1 / 16 : ℝ) * this

end Gasket
