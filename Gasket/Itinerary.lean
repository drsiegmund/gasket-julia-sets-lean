import Gasket.SplitWord

/-!
# Lemma 7.1(d): the address of `γ(θ)` is the itinerary of `θ` under multiplication by `n`
-/

namespace Gasket

open Function Set GasketSystem

/-- the `k`-th letter of an address: `R^k(x) ∈ J_{s_k}` -/
theorem GasketSystem.addr_letter {J : Type*} {N n m : ℕ} {S : GasketSystem J N n m} (k : ℕ) {s : ℕ → ZMod N} {x : J}
    (h : S.IsAddr s x) : S.R^[k] x ∈ range (S.g (s k)) := by
  induction k generalizing s x with
  | zero => exact (isAddr_iff.1 h).1
  | succ k ih => rw [iterate_succ_apply]; exact ih (isAddr_iff.1 h).2

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

/-- **Lemma 7.1(d)**: if the orbit of `γ(θ)` avoids `Crit` and `s` is the address of `γ(θ)`, then `n^k θ` lies in the open
interval `(θ_{s_k}, θ_{s_k} + 1/N)` modulo `1`, for every `k`. -/
theorem itinerary {θ : ℝ} {s : ℕ → ZMod N} (hs : A.toSystem.IsAddr s (A.γ (θ : UnitAddCircle)))
    (hc : ∀ k, A.R^[k] (A.γ (θ : UnitAddCircle)) ∉ range A.c) (k : ℕ) :
    ∃ z : ℤ, (n : ℝ) ^ k * θ - z ∈ Ioo (A.th (s k)) (A.th (s k) + 1 / N) := by
  have h1 : A.R^[k] (A.γ (θ : UnitAddCircle)) ∈ range (A.g (s k)) := addr_letter (S := A.toSystem) k hs
  have hck := hc k
  rw [A.R_iter_γ] at h1 hck
  obtain ⟨r, hr, z, hz⟩ := A.of_mem_piece h1
  have hNp := N_pos (N := N)
  -- the end points are critical points
  have h0 : A.γ ((A.th (s k) : ℝ) : UnitAddCircle) = A.c (s k) := by rw [A.th_coe]; rfl
  have h2 : A.γ ((A.th (s k) + 1 / N : ℝ) : UnitAddCircle) = A.c (s k + 1) := by
    have e : ang N 1 = ((1 / N : ℝ) : UnitAddCircle) := by
      have := ang_intCast N 1
      rw [Int.cast_one, Int.cast_one] at this; exact this
    change _ = A.γ (A.θ₀ + ang N (s k + 1))
    rw [AddCircle.coe_add, A.th_coe, ang_add, e, add_assoc]
  refine ⟨z, ?_, ?_⟩
  · have : r ≠ 0 := by
      rintro rfl
      exact hck ⟨s k, by rw [← h0, A.γ_eq_iff]; exact ⟨-z, by rw [hz]; push_cast; ring⟩⟩
    have := lt_of_le_of_ne hr.1 this.symm
    linarith
  · have : r ≠ 1 / N := by
      rintro rfl
      exact hck ⟨s k + 1, by rw [← h2, A.γ_eq_iff]; exact ⟨-z, by rw [hz]; push_cast; ring⟩⟩
    have := lt_of_le_of_ne hr.2 this
    linarith

end AngleData

end Gasket
