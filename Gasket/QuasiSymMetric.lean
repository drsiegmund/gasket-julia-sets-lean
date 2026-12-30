import Gasket.SelfSimilar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# A criterion for quasisymmetric maps onto self-similar sets

A homeomorphism `φ` onto a self-similar set `Y` which conjugates `f` to the inverse `q` of the similarities is quasisymmetric if the points of the source have scales `r x k`
with the properties proved in `Gasket/Scales.lean`.
-/

namespace Gasket

open Function Set Filter Topology Metric
open scoped NNReal

/-- `K (t^α + t^β)` is a homeomorphism of the half line -/
theorem exists_eta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {K : ℝ} (hK : 0 < K) : ∃ η : ℝ≥0 ≃ₜ ℝ≥0, ∀ t : ℝ≥0, (η t : ℝ) = K * ((t : ℝ) ^ α + (t : ℝ) ^ β) := by
  let K' : ℝ≥0 := ⟨K, hK.le⟩
  have hK' : 0 < K' := hK
  let g : ℝ≥0 → ℝ≥0 := fun t => K' * (t ^ α + t ^ β)
  have hg : StrictMono g := fun s t h => by
    have h1 := NNReal.rpow_lt_rpow h hα
    have h2 := NNReal.rpow_lt_rpow h hβ
    exact mul_lt_mul_of_pos_left (add_lt_add h1 h2) hK'
  have hc : Continuous g := by
    have h1 : Continuous fun t : ℝ≥0 => t ^ α := NNReal.continuous_rpow_const hα.le
    have h2 : Continuous fun t : ℝ≥0 => t ^ β := NNReal.continuous_rpow_const hβ.le
    exact continuous_const.mul (h1.add h2)
  have hs : Surjective g := fun y => by
    refine mem_range_of_exists_le_of_exists_ge hc ⟨0, by simp [g, NNReal.zero_rpow hα.ne', NNReal.zero_rpow hβ.ne']⟩ ⟨(y / K') ^ α⁻¹, ?_⟩
    calc y = K' * ((y / K') ^ α⁻¹) ^ α := by rw [NNReal.rpow_inv_rpow hα.ne', mul_div_cancel₀ _ hK'.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le) zero_le
  exact ⟨(hg.orderIsoOfSurjective g hs).toHomeomorph, fun t => rfl⟩

/-- the powers which occur in the estimates -/
theorem pow_bounds {ρ l : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hl : 0 < l) (hl1 : l < 1) (m : ℕ) :
    ∃ α β K : ℝ, 0 < α ∧ 0 < β ∧ 0 < K ∧ ∀ s : ℝ, 0 < s → (∃ j : ℕ, s < l ^ j ∧ ρ ^ j ≤ K * (s ^ α + s ^ β)) ∨ ∃ i : ℕ, s < 2 ^ i ∧ (ρ ^ (m * i))⁻¹ ≤ K * (s ^ α + s ^ β) := by
  have hlogρ := Real.log_neg hρ hρ1
  have hlogl := Real.log_neg hl hl1
  have hlog2 := Real.log_pos (one_lt_two)
  set α := Real.log ρ / Real.log l with hα
  set β := 1 + m * (-Real.log ρ) / Real.log 2 with hβ
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlogρ hlogl
  have hβ0 : 0 < β := by have : 0 ≤ m * (-Real.log ρ) / Real.log 2 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hlog2.le
                         linarith
  have hlα : ∀ j : ℕ, (l ^ j) ^ α = ρ ^ j := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, mul_comm, Real.rpow_mul hl.le, Real.rpow_natCast]
    congr 1
    rw [Real.rpow_def_of_pos hl, hα, mul_div_cancel₀ _ hlogl.ne, Real.exp_log hρ]
  have h2β : ∀ i : ℕ, (ρ ^ (m * i))⁻¹ ≤ ((2 : ℝ) ^ i) ^ β := fun i => by
    have h1 : (2 : ℝ) ^ β = 2 * (ρ ^ m)⁻¹ := by
      rw [hβ, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hlog2.ne', mul_neg, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [← Real.rpow_natCast 2 i, ← Real.rpow_mul zero_le_two, mul_comm (i : ℝ) β, Real.rpow_mul zero_le_two, Real.rpow_natCast, h1, mul_pow, inv_pow, ← pow_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  refine ⟨α, β, ρ⁻¹ + 2 ^ β, hα0, hβ0, by positivity, fun s hs => ?_⟩
  have hsα : 0 < s ^ α := by positivity
  have hsβ : 0 < s ^ β := by positivity
  have h2β0 : (0 : ℝ) < 2 ^ β := by positivity
  rcases lt_or_ge s 1 with h | h
  · left
    obtain ⟨j, h1, h2⟩ := exists_nat_pow_near_of_lt_one (x := s) (y := l) hs h.le hl hl1
    rcases h2.lt_or_eq with h2 | h2
    · refine ⟨j, h2, ?_⟩
      have h3 : ρ ^ (j + 1) ≤ s ^ α := by rw [← hlα]; exact Real.rpow_le_rpow (by positivity) h1.le hα0.le
      calc ρ ^ j = ρ⁻¹ * ρ ^ (j + 1) := by rw [pow_succ']; field_simp
        _ ≤ ρ⁻¹ * s ^ α := by gcongr
        _ ≤ (ρ⁻¹ + 2 ^ β) * (s ^ α + s ^ β) := by gcongr <;> linarith
    · -- `s` is a power
      cases j with
      | zero => rw [pow_zero] at h2; exact absurd h2 h.ne
      | succ j =>
        refine ⟨j, by rw [h2]; exact pow_lt_pow_right_of_lt_one₀ hl hl1 (Nat.lt_succ_self j), ?_⟩
        have h3 : ρ ^ (j + 1) = s ^ α := by rw [h2, hlα]
        calc ρ ^ j = ρ⁻¹ * ρ ^ (j + 1) := by rw [pow_succ']; field_simp
          _ ≤ ρ⁻¹ * s ^ α := by rw [h3]
          _ ≤ (ρ⁻¹ + 2 ^ β) * (s ^ α + s ^ β) := by gcongr <;> linarith
  · right
    obtain ⟨i, h1, h2⟩ := exists_nat_pow_near h one_lt_two
    refine ⟨i + 1, h2, (h2β _).trans ?_⟩
    calc ((2 : ℝ) ^ (i + 1)) ^ β = 2 ^ β * (2 ^ i) ^ β := by rw [pow_succ', Real.mul_rpow zero_le_two (by positivity)]
      _ ≤ 2 ^ β * s ^ β := by gcongr
      _ ≤ (ρ⁻¹ + 2 ^ β) * (s ^ α + s ^ β) := by
        have : 0 < ρ⁻¹ := by positivity
        gcongr <;> linarith

/-- **The criterion** -/
theorem quasisym_of_scales {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [Finite ι] {q : Y → Y} {C : ι → Set Y} {ρ : ℝ} {P : Set Y}
    (H : Cells q C ρ P) {L : ℝ} (hL : 0 < L) (hturn : ∀ y y' : Y, ∃ S, IsPreconnected S ∧ y ∈ S ∧ y' ∈ S ∧ ∀ s ∈ S, ∀ s' ∈ S, dist s s' ≤ L * dist y y')
    {f : X → X} (φ : X ≃ₜ Y) (hφ : ∀ x, φ (f x) = q (φ x))
    (hscale : ∀ ε' > 0, ∃ r : X → ℕ → ℝ, (∀ x k, 0 < r x k) ∧
      (∃ C > 0, ∃ ε₁ > 0, ∀ k, ∀ S : Set X, IsPreconnected S → ∀ x ∈ S, (∀ y ∈ S, dist (f^[k] y) (f^[k] x) < ε₁) → ∀ b ∈ S, dist x b ≤ C * r x k) ∧
      (∃ c > 0, ∀ k, ∀ x a : X, dist x a < c * r x k → ∃ S : Set X, IsPreconnected S ∧ x ∈ S ∧ a ∈ S ∧ ∀ y ∈ S, ∀ y' ∈ S, dist (f^[k] y) (f^[k] y') < 2 * ε') ∧
      (∃ l > 0, ∀ x k, l * r x k ≤ r x (k + 1)) ∧ (∃ m, ∀ x k, 2 * r x (k + m) ≤ r x k) ∧ ∃ r₀ > 0, ∀ x, r₀ ≤ r x 0) :
    ∃ η : ℝ≥0 ≃ₜ ℝ≥0, ∀ (t : ℝ≥0) (a b x : X), dist x a ≤ t * dist x b → dist (φ x) (φ a) ≤ η t * dist (φ x) (φ b) := by
  have hφk : ∀ k x, φ (f^[k] x) = q^[k] (φ x) := fun k x => by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, iterate_succ_apply, ih, hφ]
  have hρ := H.ρ0
  have hρ1 := H.ρ1
  obtain ⟨δc, hδc, hcon⟩ := H.contract
  obtain ⟨δe, hδe, hexp⟩ := H.expand
  set δ := δc / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨ε', hε', hu1⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous φ.continuous) δ hδ0
  obtain ⟨r, hr, ⟨C₀, hC₀, ε₁, hε₁, h1⟩, ⟨c, hc, h2⟩, ⟨l, hl, h3⟩, ⟨m, h4⟩, r₀, hr₀, h5⟩ := hscale (ε' / 2) (by positivity)
  rw [mul_div_cancel₀ _ (two_ne_zero)] at h2
  obtain ⟨ε₂', hε₂', hu2⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous φ.symm.continuous) ε₁ hε₁
  set ε₂ := min (δe / 2) (ε₂' / 3) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have hε₂e : ε₂ < δe := (min_le_left _ _).trans_lt (by linarith)
  have hε₂2 : 2 * ε₂ < ε₂' := by linarith [min_le_right (δe / 2) (ε₂' / 3)]
  -- diameters
  obtain ⟨DX, hDX0, hDX⟩ : ∃ DX > 0, ∀ x x' : X, dist x x' ≤ DX := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 (isCompact_univ (X := X)).isBounded
    exact ⟨max D 1, by positivity, fun x x' => (hD (mem_univ x) (mem_univ x')).trans (le_max_left _ _)⟩
  obtain ⟨DY, hDY0, hDY⟩ : ∃ DY > 0, ∀ x x' : Y, dist x x' ≤ DY := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 (isCompact_univ (X := Y)).isBounded
    exact ⟨max D 1, by positivity, fun x x' => (hD (mem_univ x) (mem_univ x')).trans (le_max_left _ _)⟩
  set C₁ := C₀ + DX / r₀ with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  -- the level of the pair `x`, `b`
  have hlev : ∀ x b : X, x ≠ b → ∃ k : ℕ, ε₂ * ρ ^ (k + 1) ≤ L * dist (φ x) (φ b) ∧ dist x b ≤ C₁ * r x k := by
    intro x b hxb
    have hd : 0 < dist (φ x) (φ b) := dist_pos.2 fun h => hxb (φ.injective h)
    rcases lt_or_ge ε₂ (L * dist (φ x) (φ b)) with h | h
    · refine ⟨0, ?_, ?_⟩
      · exact (mul_le_of_le_one_right hε₂0.le (pow_le_one₀ hρ.le hρ1.le)).trans h.le
      · have h6 := h5 x
        have h7 : DX ≤ DX / r₀ * r x 0 := by
          calc DX = DX / r₀ * r₀ := by field_simp
            _ ≤ _ := by gcongr
        refine (hDX x b).trans (h7.trans ?_)
        have := hr x 0
        gcongr; rw [hC₁]; linarith
    · obtain ⟨k, h6, h7⟩ := exists_nat_pow_near_of_lt_one (x := L * dist (φ x) (φ b) / ε₂) (y := ρ) (by positivity) ((div_le_one hε₂0).2 h) hρ hρ1
      refine ⟨k, by rw [lt_div_iff₀ hε₂0] at h6; linarith, ?_⟩
      rw [div_le_iff₀ hε₂0] at h7
      obtain ⟨S, hS, hxS, hbS, hSd⟩ := hturn (φ x) (φ b)
      have h8 := hexp ε₂ hε₂e hε₂0.le k S hS fun s hs s' hs' => (hSd s hs s' hs').trans (by linarith)
      have h9 := h1 k (φ.symm '' S) (hS.image _ φ.symm.continuous.continuousOn) x ⟨φ x, hxS, φ.symm_apply_apply x⟩ (by
        rintro _ ⟨s, hs, rfl⟩
        have h10 := hu2 (a := φ (f^[k] (φ.symm s))) (b := φ (f^[k] x)) (by
          rw [hφk, hφk, φ.apply_symm_apply]; exact (h8 s hs _ hxS).trans_lt hε₂2)
        rwa [φ.symm_apply_apply, φ.symm_apply_apply] at h10) b ⟨φ b, hbS, φ.symm_apply_apply b⟩
      refine h9.trans ?_
      have := hr x k
      gcongr; rw [hC₁]; have : 0 < DX / r₀ := by positivity
      linarith
  -- points near `x` at a level
  have hnear : ∀ (k : ℕ) (x a : X), dist x a < c * r x k → dist (φ x) (φ a) ≤ 2 * δ * ρ ^ k := by
    intro k x a h
    obtain ⟨S, hS, hxS, haS, h6⟩ := h2 k x a h
    refine hcon δ (by linarith) hδ0.le k (φ '' S) (hS.image _ φ.continuous.continuousOn) ?_ _ (mem_image_of_mem _ hxS) _ (mem_image_of_mem _ haS)
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rw [← hφk, ← hφk]
    exact (hu1 (h6 y hy y' hy')).le
  have hrl : ∀ x k j, l ^ j * r x k ≤ r x (k + j) := by
    intro x k j
    induction j with
    | zero => simp
    | succ j ih =>
      calc l ^ (j + 1) * r x k = l * (l ^ j * r x k) := by ring
        _ ≤ l * r x (k + j) := by gcongr
        _ ≤ _ := h3 x (k + j)
  have hr2 : ∀ x k i, 2 ^ i * r x (k + m * i) ≤ r x k := by
    intro x k i
    induction i with
    | zero => simp
    | succ i ih =>
      calc 2 ^ (i + 1) * r x (k + m * (i + 1)) = 2 ^ i * (2 * r x (k + m * i + m)) := by rw [show k + m * (i + 1) = k + m * i + m by ring]; ring
        _ ≤ 2 ^ i * r x (k + m * i) := by gcongr; exact h4 _ _
        _ ≤ _ := ih
  -- the exponents
  have hl1 : min l (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨α, β, K, hα, hβ, hK, hKb⟩ := pow_bounds hρ hρ1 (lt_min hl one_half_pos) hl1 m
  set M := (2 * δ + DY) * L / (ε₂ * ρ) with hM
  have hM0 : 0 < M := by positivity
  set a₀ := C₁ / c with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  obtain ⟨η, hη⟩ := exists_eta hα hβ (K := M * K * (a₀ ^ α + a₀ ^ β)) (by positivity)
  refine ⟨η, fun t a b x hab => ?_⟩
  by_cases hxb : x = b
  · subst hxb
    rw [dist_self, mul_zero] at hab
    rw [dist_le_zero.1 hab, dist_self, mul_zero]
  by_cases ht : t = 0
  · rw [ht, NNReal.coe_zero, zero_mul] at hab
    rw [dist_le_zero.1 hab, dist_self]; positivity
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  obtain ⟨k, hk1, hk2⟩ := hlev x b hxb
  set d := dist (φ x) (φ b) with hd
  have hdnn : 0 ≤ d := dist_nonneg
  have hMd : (2 * δ + DY) * ρ ^ k ≤ M * d := by
    rw [hM, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (2 * δ + DY) * ρ ^ k * (ε₂ * ρ) = (2 * δ + DY) * (ε₂ * ρ ^ (k + 1)) := by ring
      _ ≤ (2 * δ + DY) * (L * d) := by gcongr
      _ = _ := by ring
  have hrk := hr x k
  have hs : 0 < t * a₀ := by positivity
  have hfinal : ∀ B : ℝ, B ≤ K * ((t * a₀) ^ α + (t * a₀) ^ β) → M * d * B ≤ η t * d := by
    intro B hB
    rw [hη]
    have h6 : (t * a₀) ^ α + (t * a₀) ^ β ≤ (a₀ ^ α + a₀ ^ β) * ((t : ℝ) ^ α + (t : ℝ) ^ β) := by
      rw [Real.mul_rpow ht0.le ha₀0.le, Real.mul_rpow ht0.le ha₀0.le]
      have e1 : 0 < (t : ℝ) ^ α := by positivity
      have e2 : 0 < (t : ℝ) ^ β := by positivity
      have e3 : 0 < a₀ ^ α := by positivity
      have e4 : 0 < a₀ ^ β := by positivity
      nlinarith [mul_pos e1 e4, mul_pos e2 e3]
    calc M * d * B ≤ M * d * (K * ((a₀ ^ α + a₀ ^ β) * ((t : ℝ) ^ α + (t : ℝ) ^ β))) := by gcongr; exact hB.trans (by gcongr)
      _ = _ := by ring
  have hxa : dist x a ≤ c * (t * a₀) * r x k := by
    refine hab.trans ((mul_le_mul_of_nonneg_left hk2 ht0.le).trans (le_of_eq ?_))
    rw [ha₀]; field_simp
  rcases hKb _ hs with ⟨j, h6, h7⟩ | ⟨i, h6, h7⟩
  · refine le_trans ?_ (hfinal _ h7)
    have h8 : dist x a < c * r x (k + j) := by
      refine hxa.trans_lt ?_
      rw [mul_assoc]
      refine mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (hrl x k j)) hc
      refine mul_lt_mul_of_pos_right (h6.trans_le ?_) hrk
      exact pow_le_pow_left₀ (by positivity) (min_le_left _ _) j
    calc dist (φ x) (φ a) ≤ 2 * δ * ρ ^ (k + j) := hnear _ _ _ h8
      _ ≤ (2 * δ + DY) * ρ ^ (k + j) := by gcongr; linarith
      _ = (2 * δ + DY) * ρ ^ k * ρ ^ j := by rw [pow_add]; ring
      _ ≤ _ := by gcongr
  · refine le_trans ?_ (hfinal _ h7)
    have h9 : (2 * δ + DY) * ρ ^ k * (ρ ^ (m * i))⁻¹ ≤ M * d * (ρ ^ (m * i))⁻¹ := by gcongr
    refine le_trans ?_ h9
    rcases le_or_gt (m * i) k with h | h
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h
      have h8 : dist x a < c * r x k' := by
        refine hxa.trans_lt ?_
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (mul_lt_mul_of_pos_right h6 hrk) (hr2 x k' i)) hc
      calc dist (φ x) (φ a) ≤ 2 * δ * ρ ^ k' := hnear _ _ _ h8
        _ ≤ (2 * δ + DY) * ρ ^ k' := by gcongr; linarith
        _ = _ := by rw [pow_add]; field_simp
    · have h10 : ρ ^ (m * i) ≤ ρ ^ k := pow_le_pow_of_le_one hρ.le hρ1.le h.le
      calc dist (φ x) (φ a) ≤ DY := hDY _ _
        _ ≤ 2 * δ + DY := by linarith
        _ ≤ (2 * δ + DY) * (ρ ^ k * (ρ ^ (m * i))⁻¹) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact h10
        _ = _ := by ring

end Gasket
