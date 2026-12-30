import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4: counting corners (Lemma 4.1 and Lemma 4.3)
-/

namespace Gasket



/-- An open interval of length `p/N` whose left endpoint is not in `θ₀ + ℤ/N` contains exactly `p` points of
`θ₀ + ℤ/N`. -/
theorem count_interval {N p : ℕ} (hN : 0 < N) (x θ₀ : ℝ) (hx : ∀ k : ℤ, x ≠ θ₀ + k / N) :
    {k : ℤ | x < θ₀ + k / N ∧ θ₀ + (k : ℝ) / N < x + p / N}.ncard = p := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set y := N * (x - θ₀) with hy
  have hy' : ∀ k : ℤ, (k : ℝ) ≠ y := by
    intro k hk; apply hx k; rw [hk, hy]; field_simp; ring
  have : {k : ℤ | x < θ₀ + k / N ∧ θ₀ + (k : ℝ) / N < x + p / N} = Finset.Ioc ⌊y⌋ (⌊y⌋ + p) := by
    ext k
    have e1 : x < θ₀ + k / N ↔ y < k := by
      rw [hy, ← sub_lt_iff_lt_add', lt_div_iff₀ hNr, mul_comm]
    have e2 : θ₀ + (k : ℝ) / N < x + p / N ↔ (k : ℝ) - p < y := by
      rw [hy, ← sub_pos, ← sub_pos (b := (k : ℝ) - p)]
      have : x + p / N - (θ₀ + k / N) = (N * (x - θ₀) - (k - p)) / N := by field_simp; ring
      rw [this, div_pos_iff_of_pos_right hNr]
    simp only [Set.mem_ofPred_eq, Finset.coe_Ioc, Set.mem_Ioc, e1, e2, Int.floor_lt]
    refine and_congr_right fun _ => ?_
    rw [← sub_le_iff_le_add, Int.le_floor]; push_cast
    refine ⟨le_of_lt, fun h => lt_of_le_of_ne h ?_⟩
    intro h'; exact hy' (k - p) (by push_cast; exact h')
  rw [this, Set.ncard_coe_finset, Int.card_Ioc]; simp

/-- The arithmetic in the proof of Proposition 4.2. -/
theorem sector_arith {n m p q : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : p * n + q * m = n + m) : p = 1 ∧ q = 1 := by
  constructor <;> nlinarith [Nat.mul_le_mul_right n hp, Nat.mul_le_mul_right m hq]

end Gasket
