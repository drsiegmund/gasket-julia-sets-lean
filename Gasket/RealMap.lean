import Gasket.RealAngles

/-!
# Proposition 8.5(a), complete, and the last sentence of Proposition 8.12
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open OnePoint hiding some

variable {lam : ℂ} {n q m : ℕ}

/-- **Proposition 8.5(a)**: let `n = 2q`, `N = n + m`, `λ = λ_*`. Then `R` is an MS map, `R` has exactly one positive fixed point `p`, `p > 1`, and the normalised Böttcher coordinate `Φ` (`HolCoord`) satisfies
`γ(j/N) = ω^j p`; the critical angles are `(2j+1)/(2N)`, with `γ((2j+1)/(2N)) = |mλ/n|^{1/N} e^{iπ(2j+1)/N}`; the critical value of this point is `ω^{nj+n/2} p`; and `κ = 1/2`. -/
theorem prop_8_5_a (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    let lam : ℂ := lamstar (2 * q) m (by omega) hm
    IsMS lam (2 * q) m ∧ IsKappa lam (2 * q) m ((1 / 2 : ℝ) : UnitAddCircle) ∧
    ∃ (Φ : ℂ → Sph) (p : ℝ), HolCoord lam (2 * q) m Φ ∧ 1 < p ∧ R lam (2 * q) m p = p ∧ (∀ x : ℝ, 0 < x → R lam (2 * q) m x = x → x = p) ∧
      (∀ j : ℕ, gam Φ ((j / (2 * q + m : ℕ) : ℝ) : UnitAddCircle) = omega (2 * q + m) ^ j * p) ∧
      (∀ z, z ∈ Crit lam (2 * q) m ↔ ∃ j : ℕ, z = gam Φ (((2 * j + 1) / (2 * (2 * q + m : ℕ)) : ℝ) : UnitAddCircle)) ∧
      (∀ j : ℕ, gam Φ (((2 * j + 1) / (2 * (2 * q + m : ℕ)) : ℝ) : UnitAddCircle) =
        ((‖(m : ℂ) * lam / (2 * q : ℕ)‖ ^ (1 / ((2 * q + m : ℕ) : ℝ)) : ℝ) : ℂ) * exp (I * Real.pi * (2 * j + 1) / (2 * q + m : ℕ))) ∧
      ∀ j : ℕ, R lam (2 * q) m (gam Φ (((2 * j + 1) / (2 * (2 * q + m : ℕ)) : ℝ) : UnitAddCircle)) = omega (2 * q + m) ^ (2 * q * j + q) * p := by
  intro lam
  have hn : 2 ≤ 2 * q := by omega
  have hneg := lamstar_neg hn hm
  have hN : 2 * q + m ≠ 0 := by omega
  have : NeZero (2 * q + m) := ⟨hN⟩
  have hNr : (0 : ℝ) < (2 * q + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlam : lam ≠ 0 := by simp only [lam]; exact_mod_cast hneg.ne
  obtain ⟨Φ, p, E, hp, hRp, hγ0, hc, hsym⟩ := real_angles hB hS hM hNI hq hm
  have D := E.toDiscCoord
  set N : ℕ := 2 * q + m with hNdef
  have hp0 : 0 < p := by linarith
  have hω : omega N = exp (I * Real.pi / N) ^ 2 := by rw [omega, ← exp_nat_mul]; congr 1; push_cast; ring
  -- the points `γ(θ + j/N)`
  have hrot : ∀ (j : ℕ) θ, gam Φ (θ + ((j / N : ℝ) : UnitAddCircle)) = omega N ^ j * gam Φ θ := rot_iterate (D.rot_gam hlam hn hm)
  have hγj : ∀ j : ℕ, gam Φ ((j / N : ℝ) : UnitAddCircle) = omega N ^ j * p := fun j => by have := hrot j 0; rwa [zero_add, hγ0] at this
  set c := gam Φ ((1 / (2 * N) : ℝ) : UnitAddCircle) with hcdef
  have hcj : ∀ j : ℕ, gam Φ (((2 * j + 1) / (2 * N) : ℝ) : UnitAddCircle) = omega N ^ j * c := fun j => by
    rw [hcdef, ← hrot, ← AddCircle.coe_add]; congr 2; field_simp; ring
  have hcp : c ^ N = m * lam / (2 * q : ℕ) := hc
  have hc0 : c ≠ 0 := crit_ne_zero hlam (by omega) hm hc
  -- the argument of `c`
  have h1 : omega N * conj c = c := by
    rw [← hsym, ← pow_one (omega N), ← hrot 1, ← AddCircle.coe_neg, ← AddCircle.coe_add, hcdef]; congr 2; push_cast; field_simp; norm_num
  have him : 0 < c.im := by
    have hc1 : Continuous fun x : ℝ => (gam Φ (x : UnitAddCircle)).im :=
      continuous_im.comp ((D.gam_cont hlam hn hm).comp continuous_quotient_mk')
    have hne : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), (gam Φ (x : UnitAddCircle)).im ≠ 0 := by
      intro x hx h0
      have h2 := D.gam_inj hlam hn hm hS ((hsym x).trans (conj_eq_iff_im.2 h0))
      rw [← AddCircle.coe_neg, coe_eq_iff] at h2
      obtain ⟨z, hz⟩ := h2
      have h3 : (z : ℝ) < 0 := by linarith [hx.1]
      have h4 : (-1 : ℝ) < z := by linarith [hx.2]
      have h3' : z < 0 := by exact_mod_cast h3
      have h4' : -1 < z := by exact_mod_cast h4
      omega
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
    have a1 : (1 / N : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by positivity, by rw [one_div_lt_one_div hNr (by norm_num)]; linarith⟩
    have a2 : (1 / (2 * N) : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by positivity, by rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith⟩
    have h5 : 0 < (gam Φ ((1 / N : ℝ) : UnitAddCircle)).im := by
      have := hγj 1
      rw [Nat.cast_one, pow_one] at this
      rw [this, im_mul_ofReal, omega, show (2 * Real.pi * I / N : ℂ) = ((2 * Real.pi / N : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im]
      refine mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) hp0
      rw [div_lt_iff₀ hNr]; nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hN3 Real.pi_pos.le]
    by_contra h6
    have h7 : (0 : ℝ) ∈ (fun x : ℝ => (gam Φ (x : UnitAddCircle)).im) '' Ioo (0 : ℝ) (1 / 2) :=
      (isPreconnected_Ioo.image _ hc1.continuousOn).ordConnected.out ⟨_, a2, rfl⟩ ⟨_, a1, rfl⟩ ⟨not_lt.1 h6, h5.le⟩
    obtain ⟨x, hx, hx0⟩ := h7
    exact hne x hx hx0
  set e := exp (I * Real.pi / N) with he
  have he0 : e ≠ 0 := exp_ne_zero _
  have hee : e = exp (((Real.pi / N : ℝ) : ℂ) * I) := by rw [he]; congr 1; push_cast; ring
  have heim : 0 < e.im := by
    rw [hee, exp_ofReal_mul_I_im]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hNr]; nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 3 ≤ N) : (3 : ℝ) ≤ N) Real.pi_pos.le]
  have h2 : c = (‖c‖ : ℂ) * e := by
    have h3 : c * c = ((‖c‖ : ℂ) * e) * ((‖c‖ : ℂ) * e) := by
      have h4 : c * conj c = (‖c‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
      calc c * c = (omega N * conj c) * c := by rw [h1]
        _ = omega N * (c * conj c) := by ring
        _ = _ := by rw [h4, hω]; ring
    rcases mul_self_eq_mul_self_iff.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, neg_im, im_ofReal_mul] at him
      have := mul_nonneg (norm_nonneg c) heim.le
      linarith
  have hnorm : ‖c‖ = ‖(m : ℂ) * lam / (2 * q : ℕ)‖ ^ (1 / (N : ℝ)) := by
    rw [← hcp, norm_pow, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hN]
  have hMS : IsMS lam (2 * q) m := isMS_lamstar hn (even_two_mul q) hm
  refine ⟨hMS, ⟨Φ, _, D, hc, ?_⟩, Φ, p, E, hp, hRp, ?_, hγj, fun z => ?_, fun j => ?_, fun j => ?_⟩
  · rw [← AddCircle.coe_nsmul, coe_eq_iff]
    refine ⟨-((q : ℤ) - 1), ?_⟩
    rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    change (1 / 2 : ℝ) = (N : ℝ) * _ * (1 / (2 * (N : ℝ))) + _
    push_cast; field_simp; ring
  · intro x hx hRx
    obtain ⟨p', -, -, h4⟩ := exists_unique_fixed (n := 2 * q) (m := m) hn (l := -lamstar (2 * q) m (by omega) hm) (by linarith)
    have hreal : ∀ y : ℝ, R lam (2 * q) m y = y → y ^ (2 * q) - -lamstar (2 * q) m (by omega) hm / y ^ m = y := by
      intro y hy
      have : lam = -((-lamstar (2 * q) m (by omega) hm : ℝ) : ℂ) := by simp only [lam]; push_cast; ring
      rw [this, R_real] at hy
      exact_mod_cast hy
    rw [h4 x hx (hreal x hRx), h4 p hp0 (hreal p hRp)]
  · constructor
    · intro hz
      obtain ⟨j, hj⟩ := (D.crit_iff hlam hn hm hc z).1 hz
      refine ⟨j.val, ?_⟩
      rw [hj, hcj, D.gam_add_ang hlam hn hm]
    · rintro ⟨j, rfl⟩
      change _ ^ N = _
      rw [hcj, mul_pow, ← pow_mul, mul_comm j, pow_mul, omega_pow_self hN, one_pow, one_mul]; exact hcp
  · rw [hcj, h2, hnorm, hω, ← pow_mul, mul_left_comm, he, ← exp_nat_mul, ← exp_add]
    congr 2; push_cast; ring
  · rw [D.R_gam hlam hn hm, ← hγj]
    congr 1
    rw [← AddCircle.coe_nsmul]; congr 1
    rw [nsmul_eq_mul]; push_cast; field_simp

/-- **Proposition 8.12, the condition on the critical values**: they have the form `ω^l γ(0)` exactly if `nθ₀ = a/N` with an integer `a`; then `0 < a < n` by `prop_8_12`. -/
theorem values_iff {lam : ℂ} {n m : ℕ} [NeZero (n + m)] (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) {θ₀ : ℝ}
    (h0 : 0 < θ₀) (hc : gam Φ θ₀ ∈ Crit lam n m) :
    (∀ c ∈ Crit lam n m, ∃ l : ℕ, R lam n m c = omega (n + m) ^ l * gam Φ 0) ↔ ∃ a : ℕ, (n : ℝ) * θ₀ = a / (n + m : ℕ) := by
  have hN : n + m ≠ 0 := by omega
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hrot : ∀ (j : ℕ) θ, gam Φ (θ + ((j / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) ^ j * gam Φ θ := rot_iterate (D.rot_gam hlam hn hm)
  constructor
  · intro h
    obtain ⟨l, hl⟩ := h _ hc
    rw [D.R_gam hlam hn hm, ← hrot, zero_add] at hl
    have h1 := D.gam_inj hlam hn hm hS hl
    rw [← AddCircle.coe_nsmul, coe_eq_iff] at h1
    obtain ⟨z, hz⟩ := h1
    rw [nsmul_eq_mul] at hz
    have hpos : 0 < (n : ℝ) * θ₀ := mul_pos (by exact_mod_cast (by omega : 0 < n)) h0
    have h2 : 0 < (l : ℤ) + z * (n + m : ℕ) := by
      have : (0 : ℝ) < l + z * (n + m : ℕ) := by rw [hz] at hpos; have := mul_pos hpos hNr; field_simp at this; linarith
      exact_mod_cast this
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h2.le
    refine ⟨a, ?_⟩
    have ha' : (l : ℝ) + z * (n + m : ℕ) = a := by exact_mod_cast ha
    rw [hz, ← ha']; field_simp
  · rintro ⟨a, ha⟩ c hc'
    obtain ⟨j, rfl⟩ := (D.crit_iff hlam hn hm hc c).1 hc'
    refine ⟨a + n * j.val, ?_⟩
    rw [D.gam_add_ang hlam hn hm, ← hrot, ← hrot, D.R_gam hlam hn hm]
    congr 1
    rw [zero_add, ← AddCircle.coe_add, ← AddCircle.coe_nsmul]; congr 1
    rw [nsmul_eq_mul, mul_add, ha]; push_cast; ring

/-- **Proposition 8.12** as in the article: let `R` be an MS map all of whose free critical values have the form `ω^l γ(0)`. Then there are a critical angle `θ₀ ∈ (0, 1/N)` and an
integer `0 < a < n` with `nθ₀ = a/N`, and `J(R)` is homeomorphic to every `(m, n-a, a)`-gasket. -/
theorem prop_8_12_values [NeZero (n + m)] (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) (hv : ∀ c ∈ Crit lam n m, ∃ l : ℕ, R lam n m c = omega (n + m) ^ l * gam Φ 0) :
    ∃ (θ₀ : ℝ) (a : ℕ), θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ)) ∧ gam Φ θ₀ ∈ Crit lam n m ∧ (n : ℝ) * θ₀ = a / (n + m : ℕ) ∧ 0 < a ∧ a < n ∧
      ∀ (F : Type) [MetricSpace F] [CompactSpace F] (ψ : ZMod (n + m) → F → F) (y : ZMod (n + m) → F),
        IsNGasket ((n : ZMod (n + m)) - (a : ZMod (n + m))) (a : ZMod (n + m)) ψ y → Nonempty (Julia lam n m ≃ₜ F) := by
  obtain ⟨θ₀, h0, hc⟩ := exists_angle hlam hn hm h.crit D.toDiscCoord
  obtain ⟨a, ha⟩ := (values_iff hS hlam hn hm D.toDiscCoord h0.1 hc).1 hv
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : (a : ℝ) = n * θ₀ * (n + m : ℕ) := by rw [ha]; field_simp
  have h2 : θ₀ * (n + m : ℕ) < 1 := by have := h0.2; rwa [lt_div_iff₀ hNr] at this
  have a1 : (0 : ℝ) < a := by rw [e]; exact mul_pos (mul_pos hn0 h0.1) hNr
  have a2 : (a : ℝ) < n := by rw [e, mul_assoc]; nlinarith
  exact ⟨θ₀, a, h0, hc, ha, by exact_mod_cast a1, by exact_mod_cast a2, fun F _ _ ψ y hF => (prop_8_12 hS hM hNI hlam hn hm h D.toDiscCoord h0 hc ha hF).2⟩

/-- **Proposition 8.12, last sentence**: for even `n = 2q` the Julia set of the real MS map is homeomorphic to the `(m, n/2, n/2)`-gasket. -/
theorem prop_8_12_real [NeZero (2 * q + m)] (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hq : 1 ≤ q) (hm : 1 ≤ m)
    {F : Type*} [MetricSpace F] [CompactSpace F] {ψ : ZMod (2 * q + m) → F → F} {y : ZMod (2 * q + m) → F}
    (hF : IsNGasket (q : ZMod (2 * q + m)) (q : ZMod (2 * q + m)) ψ y) : Nonempty (Julia (lamstar (2 * q) m (by omega) hm : ℂ) (2 * q) m ≃ₜ F) := by
  have hn : 2 ≤ 2 * q := by omega
  have hNr : (0 : ℝ) < (2 * q + m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * q + m)
  have hlam : (lamstar (2 * q) m (by omega) hm : ℂ) ≠ 0 := by exact_mod_cast (lamstar_neg hn hm).ne
  obtain ⟨Φ, p, ⟨D, -, -⟩, -, -, -, hc, -⟩ := real_angles hB hS hM hNI hq hm
  refine (prop_8_12 hS hM hNI hlam hn hm (isMS_lamstar hn (even_two_mul q) hm) D
    (θ₀ := 1 / (2 * (2 * q + m : ℕ))) ⟨by positivity, by rw [one_div_lt_one_div (by positivity) hNr]; linarith⟩ hc (a := q) (by push_cast; field_simp) (ψ := ψ) (y := y) ?_).2
  have e : ((2 * q : ℕ) : ZMod (2 * q + m)) - (q : ZMod (2 * q + m)) = q := by push_cast; ring
  rw [e]; exact hF

end Gasket
