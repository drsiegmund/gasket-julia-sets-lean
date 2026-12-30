import Gasket.SplitWord

/-!
# A path between neighbouring critical points which avoids `Crit` stays in the piece between them
-/

namespace Gasket

open Function Set GasketSystem

/-- A path in `J` from `c_j` to `c_{j+1}` (or back) which meets no critical point in between lies in the piece `J_j`. -/
theorem piece_of_path {J : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] {N n m : ℕ} {S : GasketSystem J N n m}
    (hg : ∀ j, Continuous (S.g j)) {f : ℝ → J} {r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (Icc 0 r))
    (hcr : ∀ s ∈ Ioo 0 r, f s ∉ range S.c) {j : ZMod N}
    (h : (f 0 = S.c j ∧ f r = S.c (j + 1)) ∨ (f 0 = S.c (j + 1) ∧ f r = S.c j)) : ∀ s ∈ Icc 0 r, f s ∈ range (S.g j) := by
  have hmid : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := exists_X (hcr _ hmid)
  have h1 : f '' Ioo 0 r ⊆ S.X i := by
    refine subset_X_of hg (isPreconnected_Ioo.image f (hf.mono Ioo_subset_Icc_self)) ?_ ⟨_, hmid, rfl⟩ hi
    rintro _ ⟨s, hs, rfl⟩; exact hcr s hs
  have hcl : IsClosed (range (S.g i)) := (isCompact_range (hg i)).isClosed
  have h2 : ∀ s ∈ Icc 0 r, f s ∈ range (S.g i) := by
    have h3 : IsClosed (Icc 0 r ∩ f ⁻¹' range (S.g i)) := hf.preimage_isClosed_of_isClosed isClosed_Icc hcl
    have h4 : closure (Ioo 0 r) ⊆ Icc 0 r ∩ f ⁻¹' range (S.g i) :=
      closure_minimal (fun s hs => ⟨Ioo_subset_Icc_self hs, (h1 ⟨s, hs, rfl⟩).1⟩) h3
    rw [closure_Ioo hr.ne] at h4
    exact fun s hs => (h4 hs).2
  have h0 := h2 0 (left_mem_Icc.2 hr.le)
  have hr' := h2 r (right_mem_Icc.2 hr.le)
  have hj : S.c j ∈ range (S.g i) ∧ S.c (j + 1) ∈ range (S.g i) := by
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a ▸ h0, b ▸ hr'⟩
    · exact ⟨b ▸ hr', a ▸ h0⟩
  have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
  by_cases hij : i = j
  · subst hij; exact h2
  exfalso
  have hne : S.c j ≠ S.c (j + 1) := fun e => by have := S.c_inj e; simp at this
  rcases common_point hij hj.1 (c_mem_right j) with ⟨e1, -⟩ | ⟨e1, e2⟩
  · rcases common_point hij hj.2 (c_mem_left j) with ⟨-, e3⟩ | ⟨e3, -⟩
    · exact hne e3.symm
    · rw [e3, add_assoc] at e1
      exact S.two_ne (by simpa using e1)
  · rw [e1] at e2; exact hne e2

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

theorem ang_one : ang N 1 = ((1 / N : ℝ) : UnitAddCircle) := by
  have := ang_intCast N 1
  rw [Int.cast_one, Int.cast_one] at this; exact this

theorem γ_start (j : ZMod N) : A.γ (A.θ₀ + ang N j + ((0 : ℝ) : UnitAddCircle)) = A.c j := by simp [c]
theorem γ_end (j : ZMod N) : A.γ (A.θ₀ + ang N j + ((1 / N : ℝ) : UnitAddCircle)) = A.c (j + 1) := by
  rw [c, ang_add, ang_one, add_assoc]
theorem δ_start (j : ZMod N) : A.δ (A.t₀ - ang N j - ((0 : ℝ) : UnitAddCircle)) = A.c j := by
  rw [c, A.corner]; simp
theorem δ_end (j : ZMod N) : A.δ (A.t₀ - ang N j - ((1 / N : ℝ) : UnitAddCircle)) = A.c (j + 1) := by
  rw [c, A.corner, ang_add, ang_one, sub_sub]

/-- the edges `e_i` are infinite sets -/
theorem edge_infinite (i : ZMod N) : {y | A.g i y ∈ range A.δ}.Infinite := by
  have hNp := N_pos (N := N)
  have hm : (0 : ℝ) < m := by exact_mod_cast A.hm
  have hmN : (m : ℝ) < N := by
    have := A.hN; have := A.hn; exact_mod_cast (by omega : m < N)
  refine infinite_of_injOn_mapsTo (s := Icc (0 : ℝ) (1 / N))
    (f := fun s => A.γ ((n * A.th i - m * s : ℝ) : UnitAddCircle)) ?_
    (fun s hs => (A.g_mem_τ_iff i _).2 ⟨s, hs, rfl⟩) (Icc_infinite (by positivity))
  intro s hs s' hs' h
  obtain ⟨z, hz⟩ := A.γ_eq_iff.1 h
  have e : (m : ℝ) * (s' - s) = z := by linarith
  have b1 : (m : ℝ) * (1 / N) < 1 := by rw [mul_one_div, div_lt_one hNp]; exact hmN
  have h1 : (z : ℝ) < 1 := by rw [← e]; nlinarith [hs.1, hs'.2]
  have h2 : (-1 : ℝ) < z := by rw [← e]; nlinarith [hs.2, hs'.1]
  have h1' : z < 1 := by exact_mod_cast h1
  have h2' : -1 < z := by exact_mod_cast h2
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero] at e
  have := (mul_eq_zero.1 e).resolve_left hm.ne'
  linarith

end AngleData

end Gasket
