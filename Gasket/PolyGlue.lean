import Gasket.PolyCoding

set_option linter.unusedSectionVars false

/-!
# Lemma 8.8(c): which addresses belong to the same point of the polygasket
-/

namespace Gasket

open Function Set Topology Filter ComplexConjugate

variable {N : ℕ} [NeZero N]

theorem ht_polar (z : ℂ) : ht N z = ‖z‖ * Real.sin (z.arg - Real.pi / N) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [ht, mul_left_comm, ← Complex.exp_add, Complex.im_ofReal_mul]
  have : -((Real.pi / N : ℝ) : ℂ) * Complex.I + z.arg * Complex.I = ((z.arg - Real.pi / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

/-- the sector `W_0` as the intersection of two half-planes -/
theorem wedge (hN : 3 ≤ N) {z : ℂ} (hz : z ≠ 0) (h1 : ht N z ≤ 0) (h2 : ht N (conj z) ≤ 0) : |z.arg| ≤ Real.pi / N := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < Real.pi / N := div_pos Real.pi_pos (by linarith)
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e2 : ht N (conj z) = ‖z‖ * Real.sin (-z.arg - Real.pi / N) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [ht, map_mul, Complex.conj_ofReal, mul_left_comm, ← Complex.exp_conj, ← Complex.exp_add, Complex.im_ofReal_mul]
    have : -((Real.pi / N : ℝ) : ℂ) * Complex.I + conj (z.arg * Complex.I) = ((-z.arg - Real.pi / N : ℝ) : ℂ) * Complex.I := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
  rw [ht_polar] at h1
  rw [e2] at h2
  have b1 := Complex.arg_le_pi z
  have b2 := Complex.neg_pi_lt_arg z
  rw [abs_le]
  constructor
  · by_contra h
    exact absurd h2 (not_le.2 (mul_pos hz' (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))))
  · by_contra h
    exact absurd h1 (not_le.2 (mul_pos hz' (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))))

section
variable (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N)
include hN h4

theorem two_k_ne : (kN N : ZMod N) ≠ -(kN N : ZMod N) := by
  intro h
  have h1 : ((kN N + kN N : ℤ) : ZMod N) = 0 := by push_cast; nth_rewrite 2 [h]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 := Int.le_of_dvd (by rw [kN]; omega) h1
  rw [kN] at h2 h1
  by_cases h5 : N = 4
  · exact h4 ⟨1, by omega⟩
  · have : N = 3 ∨ 5 ≤ N := by omega
    rcases this with rfl | h6
    · norm_num at h1
    · omega

theorem ht_nonpos {s : ℕ → ZMod N} (h : s 0 = 0) : ht N (pgt (rP N) s) ≤ 0 := by
  rw [pt_scons (r0 hN) (r1 hN), h, ht_f0 hN]
  have := mul_nonneg (r0 hN) (sub_nonneg.2 (ht_pt_le hN h4 (sh s))); linarith

theorem ht_zero {s : ℕ → ZMod N} (h : s 0 = 0) (h1 : ht N (pgt (rP N) s) = 0) : sh s = fun _ => (kN N : ZMod N) := by
  rw [pt_scons (r0 hN) (r1 hN), h, ht_f0 hN, neg_eq_zero] at h1
  have := (mul_eq_zero.1 h1).resolve_left (rN_facts hN).1.ne'
  exact ht_pt_eq hN h4 (by linarith)

/-- `0` does not lie in the piece `Y_0` -/
theorem pt_ne_zero {s : ℕ → ZMod N} (h : s 0 = 0) : pgt (rP N) s ≠ 0 := by
  intro h1
  have h0 : ht N 0 = 0 := by rw [ht, mul_zero, Complex.zero_im]
  have h2 := ht_zero hN h4 h (by rw [h1, h0])
  have h3 := ht_zero hN h4 (s := fun k => -s k) (by simp only [h, neg_zero]) (by rw [pt_neg, h1, map_zero, h0])
  have h5 := congrFun h2 0
  have h6 := congrFun h3 0
  simp only [sh] at h5 h6
  exact two_k_ne hN h4 (by rw [h5] at h6; exact h6.symm)

/-- **Pieces which are not neighbours are disjoint**: a point in `Y_0 ∩ Y_j` with `j ≠ 0` lies in a neighbouring piece. -/
theorem neighbours {s t : ℕ → ZMod N} (h : pgt (rP N) s = pgt (rP N) t) (hs : s 0 = 0) (ht0 : t 0 ≠ 0) : t 0 = 1 ∨ t 0 = -1 := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have key : ∀ s : ℕ → ZMod N, s 0 = 0 → |(pgt (rP N) s).arg| ≤ Real.pi / N := fun s hs =>
    wedge hN (pt_ne_zero hN h4 hs) (ht_nonpos hN h4 hs) (by rw [← pt_neg]; exact ht_nonpos hN h4 (by simp only [hs, neg_zero]))
  have h1 := key s hs
  have h2 := key (fun k => t k + -(t 0)) (by simp)
  rw [pt_shift, ← h] at h2
  set z := pgt (rP N) s with hz
  have hz0 : z ≠ 0 := pt_ne_zero hN h4 hs
  set w := vx (-(t 0)) * z with hw
  have hzw : z = vx (t 0) * w := by rw [hw, ← mul_assoc, mul_comm (vx (t 0)), vx_neg_mul, one_mul]
  have hnorm : ‖w‖ = ‖z‖ := by rw [hw, norm_mul, norm_vx, one_mul]
  set v : ℤ := ((t 0).val : ℤ) with hv
  have hvt : (v : ZMod N) = t 0 := by rw [hv, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h3 : Complex.exp (z.arg * Complex.I) = Complex.exp (((2 * v * (Real.pi / N) + w.arg : ℝ) : ℂ) * Complex.I) := by
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hz0).ne'
    apply mul_left_cancel₀ hn
    rw [Complex.norm_mul_exp_arg_mul_I]
    have : ((2 * v * (Real.pi / N) + w.arg : ℝ) : ℂ) * Complex.I = 2 * v * (Real.pi / N : ℝ) * Complex.I + w.arg * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, ← vx_int, hvt, mul_left_comm, ← hnorm, Complex.norm_mul_exp_arg_mul_I]; exact hzw
  rw [Complex.exp_eq_exp_iff_exists_int] at h3
  obtain ⟨p, hp⟩ := h3
  have h5 : z.arg = 2 * v * (Real.pi / N) + w.arg + p * (2 * Real.pi) := by
    have : (z.arg : ℂ) * Complex.I = ((2 * v * (Real.pi / N) + w.arg + p * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hp]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero this
  have ha : 0 < Real.pi / N := div_pos Real.pi_pos (by linarith)
  have h6 : (2 * (v + p * N) : ℝ) * (Real.pi / N) = z.arg - w.arg := by rw [h5]; field_simp; ring
  rw [abs_le] at h1 h2
  have h7 : ((v + p * N : ℤ) : ℝ) ≤ 1 := by push_cast; nlinarith
  have h8 : (-1 : ℝ) ≤ ((v + p * N : ℤ) : ℝ) := by push_cast; nlinarith
  have h7' : v + p * N ≤ 1 := by exact_mod_cast h7
  have h8' : -1 ≤ v + p * N := by exact_mod_cast h8
  have h9 : ((v + p * N : ℤ) : ZMod N) = t 0 := by push_cast; rw [hvt]; simp
  have : v + p * N = -1 ∨ v + p * N = 0 ∨ v + p * N = 1 := by omega
  rcases this with e | e | e
  · right; rw [← h9, e]; simp
  · exact absurd (by rw [← h9, e]; simp) ht0
  · left; rw [← h9, e]; simp

/-- the reflection `z ↦ ω z̄` on addresses -/
theorem pt_refl (s : ℕ → ZMod N) : pgt (rP N) (fun k => -s k + 1) = vx (1 : ZMod N) * conj (pgt (rP N) s) := by
  rw [pt_shift 1 (fun k => -s k), pt_neg]

/-- the common point of `Y_0` and `Y_1` -/
theorem glue01 {s t : ℕ → ZMod N} (hs : s 0 = 0) (ht1 : t 0 = 1) :
    pgt (rP N) s = pgt (rP N) t ↔ sh s = (fun _ => (kN N : ZMod N)) ∧ sh t = fun _ => 1 - (kN N : ZMod N) := by
  have ht' : (fun k => -t k + 1) 0 = 0 := by simp [ht1]
  constructor
  · intro h
    have h1 := ht_nonpos hN h4 hs
    have h2 := ht_nonpos hN h4 (s := fun k => -t k + 1) ht'
    rw [pt_refl hN h4, ht_refl, ← h] at h2
    have h3 : ht N (pgt (rP N) s) = 0 := by linarith
    refine ⟨ht_zero hN h4 hs h3, ?_⟩
    have h5 := ht_zero hN h4 (s := fun k => -t k + 1) ht' (by rw [pt_refl hN h4, ht_refl, ← h, h3, neg_zero])
    funext k
    have : -t (k + 1) + 1 = (kN N : ZMod N) := congrFun h5 k
    change t (k + 1) = _
    rw [← this]; ring
  · rintro ⟨h1, h2⟩
    have e : (fun k => -t k + 1) = s := by
      funext k
      cases k with
      | zero => rw [hs]; exact ht'
      | succ k =>
        have a := congrFun h1 k; have b := congrFun h2 k
        simp only [sh] at a b
        rw [a, b]; ring
    have h3 : ht N (pgt (rP N) s) = 0 := by
      rw [pt_scons (r0 hN) (r1 hN), hs, h1, pt_const (r0 hN) (r1 hN), ht_f0 hN, ht_vx_k, sub_self, mul_zero, neg_zero]
    -- a point of height `0` is fixed by the reflection
    have h5 : vx (1 : ZMod N) * conj (pgt (rP N) t) = pgt (rP N) s := by rw [← pt_refl hN h4, e]
    have h6 : pgt (rP N) t = vx (1 : ZMod N) * conj (pgt (rP N) s) := by
      rw [← h5, map_mul, Complex.conj_conj, ← mul_assoc, conj_vx, mul_comm (vx (1 : ZMod N)), vx_neg_mul, one_mul]
    rw [h6]
    set a : ℂ := ((Real.pi / N : ℝ) : ℂ) with ha
    set u := Complex.exp (-a * Complex.I) with hu
    have h7 : conj (u * pgt (rP N) s) = u * pgt (rP N) s := Complex.conj_eq_iff_im.2 h3
    have h8 : conj u * conj u = vx (1 : ZMod N) := by
      have := vx_int (N := N) 1
      rw [Int.cast_one] at this
      rw [this, hu, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp only [map_mul, map_neg, Complex.conj_I, ha, Complex.conj_ofReal]; push_cast; ring
    have h9 : conj u * u = 1 := by
      rw [hu, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1; simp only [map_mul, map_neg, Complex.conj_I, ha, Complex.conj_ofReal]; ring
    rw [map_mul] at h7
    calc pgt (rP N) s = conj u * (u * pgt (rP N) s) := by rw [← mul_assoc, h9, one_mul]
      _ = conj u * (conj u * conj (pgt (rP N) s)) := by rw [h7]
      _ = _ := by rw [← mul_assoc, h8]

/-- the points of the polygasket -/
abbrev Poly (N : ℕ) [NeZero N] : Type := range (pgt (rP N) : (ℕ → ZMod N) → ℂ)

/-- **The maps `f_i`**: the polygasket is the `(N-2k, k, k)`-gasket. -/
theorem poly_glued : Glued (tailA (kN N : ZMod N)) (tailB (kN N : ZMod N)) (rangeFactorization (pgt (rP N) : (ℕ → ZMod N) → ℂ)) where
  surj := rangeFactorization_surjective
  cont := (pt_continuous (r0 hN) (r1 hN)).subtype_mk _
  step := fun s t h => by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change pgt _ s = pgt _ t ↔ pgt _ (sh s) = pgt _ (sh t)
    rw [pt_scons (r0 hN) (r1 hN) s, pt_scons (r0 hN) (r1 hN) t, h]
    have hr : (rP N : ℂ) ≠ 0 := by exact_mod_cast (rN_facts hN).1.ne'
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rw [fN, fN] at e
    exact sub_left_injective (mul_left_cancel₀ hr (add_left_cancel e))
  glue := fun s t hst => by
    rw [Subtype.ext_iff]
    change pgt _ s = pgt _ t ↔ _
    have key : ∀ s t : ℕ → ZMod N, t 0 = s 0 + 1 → (pgt (rP N) s = pgt (rP N) t ↔ sh s = tailA (kN N : ZMod N) (s 0) ∧ sh t = tailB (kN N : ZMod N) (s 0)) := by
      intro s t h1
      have h2 := glue01 hN h4 (s := fun k => s k + -(s 0)) (t := fun k => t k + -(s 0)) (by simp) (by simp only [h1]; ring)
      rw [pt_shift, pt_shift, mul_right_inj' (vx_ne_zero _)] at h2
      rw [h2]
      constructor
      · rintro ⟨a, b⟩
        constructor
        · funext k; have := congrFun a k; simp only [sh, tailA] at this ⊢; rw [← this]; ring
        · funext k; have := congrFun b k; simp only [sh, tailB] at this ⊢; rw [add_sub_assoc, ← this]; ring
      · rintro ⟨a, b⟩
        constructor
        · funext k; have := congrFun a k; simp only [sh, tailA] at this ⊢; rw [this]; ring
        · funext k; have := congrFun b k; simp only [sh, tailB] at this ⊢; rw [this]; ring
    constructor
    · intro h
      have h2 := neighbours hN h4 (s := fun k => s k + -(s 0)) (t := fun k => t k + -(s 0)) (by rw [pt_shift, pt_shift, h]) (by simp)
        (by intro e; exact hst (by have := eq_neg_of_add_eq_zero_left e; simpa using this.symm))
      rcases h2 with h2 | h2
      · have h3 : t 0 = s 0 + 1 := by rw [← h2]; ring
        obtain ⟨a, b⟩ := (key s t h3).1 h
        exact ⟨s 0, Or.inl ⟨rfl, a, h3, b⟩⟩
      · have h3 : s 0 = t 0 + 1 := by
          have : t 0 = -1 + s 0 := by rw [← h2]; ring
          rw [this]; ring
        obtain ⟨a, b⟩ := (key t s h3).1 h.symm
        exact ⟨t 0, Or.inr ⟨rfl, a, h3, b⟩⟩
    · rintro ⟨j, ⟨rfl, a, h3, b⟩ | ⟨rfl, a, h3, b⟩⟩
      · exact (key s t h3).2 ⟨a, b⟩
      · exact ((key t s h3).2 ⟨a, b⟩).symm

end

end Gasket
