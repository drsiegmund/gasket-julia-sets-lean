import Gasket.Glue
import Gasket.Polygasket
import Mathlib.Analysis.Normed.Group.FunctionSeries

set_option linter.unusedSectionVars false

/-!
# Lemma 8.8 and Theorem 8.7: the polygasket and its addresses

`pgt r s = (1-r) ∑ r^k ω^{s_k}` is the point of the polygasket with the address `s` with respect to the homotheties `f_i`.
-/

namespace Gasket

open Function Set Topology Filter ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- the vertex `ω^l` for `l ∈ ℤ/N` -/
noncomputable def vx (l : ZMod N) : ℂ := omega N ^ l.val

theorem vx_eq_omega (l : ℤ) : vx (l : ZMod N) = omega N ^ l := by
  have h : (((l : ZMod N).val : ℤ) : ZMod N) = (l : ZMod N) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  rw [vx, ← zpow_natCast, eq_comm, ← div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne_zero N)), ← zpow_sub₀ (omega_ne_zero N)]
  exact ((omega_prim (NeZero.ne N)).zpow_eq_one_iff_dvd _).2 h

theorem vx_int (l : ℤ) : vx (l : ZMod N) = Complex.exp (2 * l * (Real.pi / N : ℝ) * Complex.I) := by rw [vx_eq_omega, omega_zpow]

theorem exists_int (l : ZMod N) : ∃ i : ℤ, (i : ZMod N) = l := ⟨l.val, by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

theorem vx_add (i j : ZMod N) : vx (i + j) = vx i * vx j := by
  obtain ⟨i, rfl⟩ := exists_int i
  obtain ⟨j, rfl⟩ := exists_int j
  rw [← Int.cast_add, vx_eq_omega, vx_eq_omega, vx_eq_omega, zpow_add₀ (omega_ne_zero N)]
theorem vx_zero : vx (0 : ZMod N) = 1 := by rw [vx, ZMod.val_zero, pow_zero]
theorem vx_injective : Injective (vx : ZMod N → ℂ) := fun i j h =>
  ZMod.val_injective N ((omega_prim (NeZero.ne N)).pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)
theorem norm_vx (l : ZMod N) : ‖vx l‖ = 1 := by rw [vx, norm_pow, (omega_prim (NeZero.ne N)).norm'_eq_one (NeZero.ne N), one_pow]
theorem vx_ne_zero (l : ZMod N) : vx l ≠ 0 := pow_ne_zero _ (omega_ne_zero N)
theorem vx_neg_mul (l : ZMod N) : vx (-l) * vx l = 1 := by rw [← vx_add, neg_add_cancel, vx_zero]
theorem conj_vx (l : ZMod N) : conj (vx l) = vx (-l) := by
  apply mul_right_cancel₀ (vx_ne_zero l)
  rw [vx_neg_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_vx]; simp

/-- the homothety `f_i` -/
noncomputable def fN (r : ℝ) (i : ZMod N) (z : ℂ) : ℂ := vx i + r * (z - vx i)

theorem hom_eq (r : ℝ) (i : ℤ) (z : ℂ) : hom N r i z = fN r (i : ZMod N) z := by rw [hom, fN, vx_eq_omega]

/-- the point with the address `s` -/
noncomputable def pgt (r : ℝ) (s : ℕ → ZMod N) : ℂ := (1 - r) * ∑' k, (r : ℂ) ^ k * vx (s k)

section Basic
variable {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
include h0 h1

theorem pt_norm_term (s : ℕ → ZMod N) (k : ℕ) : ‖(r : ℂ) ^ k * vx (s k)‖ = r ^ k := by
  rw [norm_mul, norm_vx, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]

theorem pt_summable (s : ℕ → ZMod N) : Summable fun k => (r : ℂ) ^ k * vx (s k) :=
  Summable.of_norm (by simp_rw [pt_norm_term h0 h1 s]; exact summable_geometric_of_lt_one h0 h1)

theorem geo_sum : (1 - r : ℂ) * ∑' k : ℕ, (r : ℂ) ^ k = 1 := by
  have h : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg h0]
  rw [tsum_geometric_of_norm_lt_one h, mul_inv_cancel₀]
  intro h2; have : (r : ℂ) = 1 := by linear_combination -h2
  rw [this, norm_one] at h; exact lt_irrefl _ h

theorem pt_scons (s : ℕ → ZMod N) : pgt r s = fN r (s 0) (pgt r (sh s)) := by
  have h2 : ∀ k, (r : ℂ) ^ (k + 1) * vx (s (k + 1)) = r * ((r : ℂ) ^ k * vx (sh s k)) := fun k => by rw [sh]; ring
  rw [pgt, (pt_summable h0 h1 s).tsum_eq_zero_add, fN, pgt]
  simp_rw [h2]
  rw [tsum_mul_left]; ring

theorem pt_const (l : ZMod N) : pgt r (fun _ => l) = vx l := by
  rw [pgt, tsum_mul_right, ← mul_assoc, geo_sum h0 h1, one_mul]

omit h0 h1 in
theorem pt_shift (c : ZMod N) (s : ℕ → ZMod N) : pgt r (fun k => s k + c) = vx c * pgt r s := by
  simp only [pgt, vx_add]
  simp_rw [← mul_assoc]
  rw [tsum_mul_right]; ring

omit h0 h1 in
theorem pt_neg (s : ℕ → ZMod N) : pgt r (fun k => -s k) = conj (pgt r s) := by
  simp only [pgt, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_tsum, map_pow, conj_vx]

theorem pt_continuous [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)] : Continuous (pgt r : (ℕ → ZMod N) → ℂ) := by
  refine continuous_const.mul (continuous_tsum (u := fun k => r ^ k) (fun k => ?_) (summable_geometric_of_lt_one h0 h1) fun k s => ?_)
  · exact continuous_const.mul ((continuous_of_discreteTopology (f := (vx : ZMod N → ℂ))).comp (continuous_apply k))
  · exact (pt_norm_term h0 h1 s k).le

theorem norm_pt_le (s : ℕ → ZMod N) : ‖pgt r s‖ ≤ 1 := by
  rw [pgt, norm_mul]
  have h2 : ‖(1 - r : ℂ)‖ = 1 - r := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h3 : ‖∑' k, (r : ℂ) ^ k * vx (s k)‖ ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one h0 h1]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr (pt_norm_term h0 h1 s)))
    simp_rw [pt_norm_term h0 h1 s]; exact summable_geometric_of_lt_one h0 h1
  rw [h2]
  calc _ ≤ (1 - r) * (1 - r)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ (by linarith)

/-- a compact set which is the union of its images under the `f_i` consists of the points `pgt r s`: **uniqueness of the attractor** -/
theorem attractor_unique {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (h : K = ⋃ i : ZMod N, fN r i '' K) : K = range (pgt r : (ℕ → ZMod N) → ℂ) := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := by obtain ⟨x, hx⟩ := hne; exact (norm_nonneg _).trans (hC x hx)
  have hmem : ∀ i, ∀ z ∈ K, fN r i z ∈ K := fun i z hz => by rw [h]; exact mem_iUnion.2 ⟨i, z, hz, rfl⟩
  have hsub : ∀ (i : ZMod N) (z w : ℂ), fN r i z - fN r i w = r * (z - w) := fun i z w => by simp only [fN]; ring
  -- approximation by `f_{s_0} ⋯ f_{s_{k-1}}`
  have key : ∀ k : ℕ, ∀ s : ℕ → ZMod N, ∃ F : ℂ → ℂ, (∀ z ∈ K, F z ∈ K) ∧ ∀ z ∈ K, ‖F z - pgt r s‖ ≤ r ^ k * (C + 1) := by
    intro k
    induction k with
    | zero => exact fun s => ⟨id, fun z hz => hz, fun z hz => by
        rw [pow_zero, one_mul]; exact (norm_sub_le _ _).trans (add_le_add (hC z hz) (norm_pt_le h0 h1 s))⟩
    | succ k ih =>
      intro s
      obtain ⟨F, h2, h3⟩ := ih (sh s)
      refine ⟨fun z => fN r (s 0) (F z), fun z hz => hmem _ _ (h2 z hz), fun z hz => ?_⟩
      rw [pt_scons h0 h1, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (h3 z hz) h0
  have hlim : Tendsto (fun k : ℕ => r ^ k * (C + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (C + 1); rwa [zero_mul] at this
  apply Subset.antisymm
  · intro x hx
    have h2 : ∀ x : K, ∃ i : ZMod N, ∃ y : K, fN r i y = x := fun ⟨x, hx⟩ => by
      rw [h] at hx; obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 hx; exact ⟨i, ⟨y, hy⟩, e⟩
    choose f g hfg using h2
    have h3 : ∀ k : ℕ, ∀ x : K, ‖(x : ℂ) - pgt r (fun i => f (g^[i] x))‖ ≤ r ^ k * (C + 1) := by
      intro k
      induction k with
      | zero => intro x; rw [pow_zero, one_mul]; exact (norm_sub_le _ _).trans (add_le_add (hC x x.2) (norm_pt_le h0 h1 _))
      | succ k ih =>
        intro x
        have e : pgt r (fun i => f (g^[i] x)) = fN r (f x) (pgt r (fun i => f (g^[i] (g x)))) := pt_scons h0 h1 _
        rw [e]
        conv_lhs => rw [← hfg x]
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih _) h0
    refine ⟨_, (sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hlim fun k => h3 k ⟨x, hx⟩))).symm⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨z, hz⟩ := hne
    choose F hF1 hF2 using fun k => key k s
    refine hK.isClosed.mem_of_tendsto (f := fun k => F k z) (b := atTop) ?_ (Eventually.of_forall fun k => hF1 k z hz)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => hF2 k z hz) hlim

/-- **existence of the attractor** -/
theorem attractor_exists : IsCompact (range (pgt r : (ℕ → ZMod N) → ℂ)) ∧ (range (pgt r : (ℕ → ZMod N) → ℂ)).Nonempty ∧
    range (pgt r : (ℕ → ZMod N) → ℂ) = ⋃ i : ZMod N, fN r i '' range (pgt r : (ℕ → ZMod N) → ℂ) := by
  let : TopologicalSpace (ZMod N) := ⊥
  have : DiscreteTopology (ZMod N) := ⟨rfl⟩
  have : CompactSpace (ℕ → ZMod N) := Pi.compactSpace
  refine ⟨isCompact_range (pt_continuous h0 h1), range_nonempty _, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, rfl⟩; exact mem_iUnion.2 ⟨s 0, _, ⟨sh s, rfl⟩, (pt_scons h0 h1 s).symm⟩
  · intro x hx
    obtain ⟨i, _, ⟨s, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    exact ⟨scons i s, pt_scons h0 h1 _⟩

end Basic

/-! ### Heights -/

/-- `H(z) = Im(e^{-iπ/N} z)` -/
noncomputable def ht (N : ℕ) (z : ℂ) : ℝ := (Complex.exp (-(Real.pi / N : ℝ) * Complex.I) * z).im

omit [NeZero N] in
theorem ht_add (z w : ℂ) : ht N (z + w) = ht N z + ht N w := by rw [ht, mul_add, Complex.add_im]; rfl
omit [NeZero N] in
theorem ht_smul (a : ℝ) (z : ℂ) : ht N (a * z) = a * ht N z := by rw [ht, mul_left_comm, Complex.im_ofReal_mul]; rfl
omit [NeZero N] in
theorem ht_sub (z w : ℂ) : ht N (z - w) = ht N z - ht N w := by rw [ht, mul_sub, Complex.sub_im]; rfl
omit [NeZero N] in
theorem abs_ht_le (z : ℂ) : |ht N z| ≤ ‖z‖ := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
omit [NeZero N] in
theorem ht_continuous : Continuous (ht N) := Complex.continuous_im.comp (continuous_const.mul continuous_id)

theorem ht_vx (l : ℤ) : ht N (vx (l : ZMod N)) = Real.sin ((2 * l - 1) * Real.pi / N) := by
  rw [ht, vx_int, ← Complex.exp_add]
  have : -((Real.pi / N : ℝ) : ℂ) * Complex.I + 2 * l * (Real.pi / N : ℝ) * Complex.I = (((2 * l - 1) * Real.pi / N : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

theorem ht_one : ht N 1 = - Real.sin (Real.pi / N) := by
  have := ht_vx (N := N) 0
  rw [Int.cast_zero, vx_zero] at this
  rw [this, ← Real.sin_neg]; congr 1; push_cast; ring

/-- the reflection `z ↦ ω z̄` changes the sign of the height -/
theorem ht_refl (z : ℂ) : ht N (vx (1 : ZMod N) * conj z) = - ht N z := by
  have h1 : (vx (1 : ZMod N) : ℂ) = Complex.exp (2 * (Real.pi / N : ℝ) * Complex.I) := by
    have := vx_int (N := N) 1; rw [Int.cast_one] at this; rw [this]; congr 1; push_cast; ring
  have h2 : Complex.exp (-((Real.pi / N : ℝ) : ℂ) * Complex.I) * (vx (1 : ZMod N) * conj z) = conj (Complex.exp (-((Real.pi / N : ℝ) : ℂ) * Complex.I) * z) := by
    rw [h1, map_mul, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
    congr 2; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [ht, h2, Complex.conj_im]; rfl

/-- the index `k = ⌊N/4⌋ + 1` -/
def kN (N : ℕ) : ℤ := (N / 4 : ℕ) + 1

/-- the maximal height of a vertex -/
noncomputable def hmax (N : ℕ) : ℝ := Real.sin ((2 * kN N - 1) * Real.pi / N)

theorem ht_vx_k : ht N (vx (kN N : ZMod N)) = hmax N := ht_vx _

theorem ht_vx_lt (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) {l : ZMod N} (hl : l ≠ (kN N : ZMod N)) : ht N (vx l) < hmax N := by
  obtain ⟨i, hi, hi'⟩ : ∃ i : ℤ, (i : ZMod N) = l ∧ |4 * i - 2 - N| ≤ 2 * N := by
    have h1 := ZMod.val_lt l
    by_cases h2 : 4 * (l.val : ℤ) - 2 - N ≤ 2 * N
    · exact ⟨l.val, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], abs_le.2 ⟨by omega, h2⟩⟩
    · exact ⟨l.val - N, by push_cast; simp, abs_le.2 ⟨by omega, by omega⟩⟩
  rw [← hi, ht_vx]
  exact max_height (by omega) h4 rfl (by rintro rfl; exact hl hi.symm) hi'

/-- the defect of the height of a vertex is comparable to the distance from the highest vertex -/
theorem exists_eps (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) : ∃ ε > (0 : ℝ), ∀ l : ZMod N, ε * ‖vx l - vx (kN N : ZMod N)‖ ≤ hmax N - ht N (vx l) := by
  classical
  let g : ZMod N → ℝ := fun l => if l = (kN N : ZMod N) then 1 else hmax N - ht N (vx l)
  have hg : ∀ l, 0 < g l := fun l => by
    by_cases h : l = (kN N : ZMod N)
    · simp only [g, if_pos h]; exact one_pos
    · simp only [g, if_neg h]; exact sub_pos.2 (ht_vx_lt hN h4 h)
  obtain ⟨l₀, h₀⟩ := Finite.exists_min g
  refine ⟨g l₀ / 2, half_pos (hg l₀), fun l => ?_⟩
  by_cases h : l = (kN N : ZMod N)
  · rw [h, sub_self, norm_zero, mul_zero, ht_vx_k, sub_self]
  · have h1 := h₀ l
    simp only [g, if_neg h] at h1
    have h2 : ‖vx l - vx (kN N : ZMod N)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_vx, norm_vx]; norm_num)
    have h3 := hg l₀
    calc _ ≤ g l₀ / 2 * 2 := by gcongr
      _ = g l₀ := by ring
      _ ≤ _ := h1

theorem rN_facts (hN : 3 ≤ N) : 0 < rN N (kN N) ∧ rN N (kN N) < 1 ∧ rN N (kN N) * (hmax N + Real.sin (Real.pi / N)) = Real.sin (Real.pi / N) := by
  have h1 := denominator_pos hN (k := kN N) rfl
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 0 < Real.sin (Real.pi / N) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have h3 : 0 < hmax N := by
    have k1 : (1 : ℝ) ≤ 2 * kN N - 1 := by
      have : (1 : ℤ) ≤ 2 * kN N - 1 := by rw [kN]; omega
      exact_mod_cast this
    have k2 : (2 * kN N - 1 : ℝ) < N := by
      have : (2 * kN N - 1 : ℤ) < N := by rw [kN]; omega
      exact_mod_cast this
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos (by linarith) Real.pi_pos) (by linarith)
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  refine ⟨div_pos h2 h1, (div_lt_one h1).2 (lt_add_of_pos_right _ h3), ?_⟩
  rw [rN, add_comm (hmax N)]; exact div_mul_cancel₀ _ h1.ne'

/-- the ratio of the polygasket -/
noncomputable def rP (N : ℕ) : ℝ := rN N (kN N)

/-- `H(f_0(z)) = -r (M - H(z))` -/
theorem ht_f0 (hN : 3 ≤ N) (z : ℂ) : ht N (fN (rP N) (0 : ZMod N) z) = -(rP N * (hmax N - ht N z)) := by
  have h := (rN_facts hN).2.2
  rw [fN, vx_zero, ht_add, ht_smul, ht_sub, ht_one, rP]
  linear_combination h

section Heights
variable (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N)
include hN

theorem r0 : 0 ≤ rP N := (rN_facts hN).1.le
theorem r1 : rP N < 1 := (rN_facts hN).2.1

/-- the defect of the height of a point of the polygasket -/
theorem defect_hasSum (s : ℕ → ZMod N) :
    HasSum (fun k => rP N ^ k * (hmax N - ht N (vx (s k)))) ((1 - rP N)⁻¹ * (hmax N - ht N (pgt (rP N) s))) := by
  have h0 := r0 hN; have h1 := r1 hN
  have h2 := (hasSum_geometric_of_lt_one h0 h1).mul_right (hmax N)
  have h3 : HasSum (fun k => rP N ^ k * ht N (vx (s k))) (ht N (∑' k, (rP N : ℂ) ^ k * vx (s k))) := by
    have h5 := ((pt_summable h0 h1 s).hasSum.mul_left (Complex.exp (-(Real.pi / N : ℝ) * Complex.I)))
    have h6 := Complex.hasSum_im h5
    have e : (fun k => rP N ^ k * ht N (vx (s k))) = fun k => ht N ((rP N : ℂ) ^ k * vx (s k)) := by
      funext k; rw [← ht_smul]; push_cast; rfl
    rw [e]; exact h6
  have h4 : ht N (pgt (rP N) s) = (1 - rP N) * ht N (∑' k, (rP N : ℂ) ^ k * vx (s k)) := by
    rw [pgt, ← ht_smul]; push_cast; rfl
  have h5 := h2.sub h3
  have e1 : (fun k => rP N ^ k * hmax N - rP N ^ k * ht N (vx (s k))) = fun k => rP N ^ k * (hmax N - ht N (vx (s k))) := by
    funext k; ring
  have e2 : (1 - rP N)⁻¹ * hmax N - ht N (∑' k, (rP N : ℂ) ^ k * vx (s k)) = (1 - rP N)⁻¹ * (hmax N - ht N (pgt (rP N) s)) := by
    have : (1 - rP N) ≠ 0 := by linarith
    rw [h4]; field_simp
  rw [e1, e2] at h5; exact h5

include h4

theorem defect_nonneg (l : ZMod N) : 0 ≤ hmax N - ht N (vx l) := by
  by_cases h : l = (kN N : ZMod N)
  · rw [h, ht_vx_k, sub_self]
  · exact (sub_pos.2 (ht_vx_lt hN h4 h)).le

theorem ht_pt_le (s : ℕ → ZMod N) : ht N (pgt (rP N) s) ≤ hmax N := by
  have h1 := r1 hN
  have h2 := (defect_hasSum hN s).nonneg fun k => mul_nonneg (pow_nonneg (r0 hN) k) (defect_nonneg hN h4 (s k))
  have h3 : 0 < (1 - rP N)⁻¹ := inv_pos.2 (by linarith)
  linarith [(mul_nonneg_iff_of_pos_left h3).1 h2]

/-- only the vertex `ω^k` has maximal height, and it has only one address -/
theorem ht_pt_eq {s : ℕ → ZMod N} (h : ht N (pgt (rP N) s) = hmax N) : s = fun _ => (kN N : ZMod N) := by
  have h2 := defect_hasSum hN s
  rw [h, sub_self, mul_zero, hasSum_zero_iff_of_nonneg fun k => mul_nonneg (pow_nonneg (r0 hN) k) (defect_nonneg hN h4 (s k))] at h2
  funext k
  by_contra h3
  have h5 := congrFun h2 k
  exact (mul_pos (pow_pos (rN_facts hN).1 k) (sub_pos.2 (ht_vx_lt hN h4 h3))).ne' h5

/-- the quantitative version -/
theorem exists_eps_pt : ∃ ε > (0 : ℝ), ∀ s : ℕ → ZMod N, ε * ‖pgt (rP N) s - vx (kN N : ZMod N)‖ ≤ hmax N - ht N (pgt (rP N) s) := by
  have h0 := r0 hN; have h1 := r1 hN
  obtain ⟨ε, hε, h⟩ := exists_eps hN h4
  refine ⟨ε, hε, fun s => ?_⟩
  have h2 := defect_hasSum hN s
  have h3 : pgt (rP N) s - vx (kN N : ZMod N) = (1 - rP N : ℝ) * ∑' k, (rP N : ℂ) ^ k * (vx (s k) - vx (kN N : ZMod N)) := by
    have e := geo_sum h0 h1
    have e2 : Summable fun k : ℕ => (rP N : ℂ) ^ k * vx (kN N : ZMod N) := pt_summable h0 h1 fun _ => _
    simp_rw [mul_sub]
    rw [(pt_summable h0 h1 s).tsum_sub e2, tsum_mul_right, pgt]
    push_cast; linear_combination (vx (kN N : ZMod N)) * e
  have hterm : ∀ k, ε * ‖(rP N : ℂ) ^ k * (vx (s k) - vx (kN N : ZMod N))‖ ≤ rP N ^ k * (hmax N - ht N (vx (s k))) := fun k => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _) (pow_nonneg h0 k)
  have hs : Summable fun k => ‖(rP N : ℂ) ^ k * (vx (s k) - vx (kN N : ZMod N))‖ :=
    (summable_mul_left_iff hε.ne').1 (Summable.of_nonneg_of_le (fun k => mul_nonneg hε.le (norm_nonneg _)) hterm h2.summable)
  have h5 : ε * ‖∑' k, (rP N : ℂ) ^ k * (vx (s k) - vx (kN N : ZMod N))‖ ≤ (1 - rP N)⁻¹ * (hmax N - ht N (pgt (rP N) s)) := by
    rw [← h2.tsum_eq]
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) hε.le).trans ?_
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm (hs.mul_left ε) h2.summable
  have h6 : 0 < 1 - rP N := by linarith
  rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg h6.le]
  calc _ = (1 - rP N) * (ε * ‖∑' k, (rP N : ℂ) ^ k * (vx (s k) - vx (kN N : ZMod N))‖) := by ring
    _ ≤ (1 - rP N) * ((1 - rP N)⁻¹ * (hmax N - ht N (pgt (rP N) s))) := by gcongr
    _ = _ := by field_simp

end Heights

end Gasket
