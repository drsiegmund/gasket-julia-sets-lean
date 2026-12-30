import Gasket.TheoremDb

/-!
# Corollary 7.7, the exponents

`n` is the largest number of points of `β ∖ Crit` any two of which form a cut pair of `J`. So `n` is determined by the
topological space `J` together with the subsets `β` and `Crit`.
-/

namespace Gasket

open Function Set

/-- `P` is a subset of `β ∖ C` any two points of which form a cut pair. -/
def CutClique {J : Type*} [TopologicalSpace J] (β C P : Set J) : Prop :=
  P ⊆ β ∧ (∀ x ∈ P, x ∉ C) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → CutPair x y

namespace GasketSystem

variable {J : Type*} [TopologicalSpace J] {N n m : ℕ} {S : GasketSystem J N n m}

omit [TopologicalSpace J] in
/-- `B` has at most `n` contacts with a component of depth at least one. -/
theorem β_contacts (w : List (ZMod N)) (l : ZMod N) :
    (S.β ∩ S.bd (some (w ++ [l]))) ⊆ S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ} := by
  intro x hx
  have h1 : x ∈ S.K (w ++ [l]) := S.contacts_corners (E := none) (by simp [dep]) hx
  refine ⟨h1, fun h2 => ?_⟩
  have h3 : S.R^[w.length] x ∈ range S.c := by
    rw [← S.contact]; exact ⟨S.R_iter_β hx.1 _, h2⟩
  have := S.level_unique h3 (S.mem_K_iff.1 h1).2
  simp at this

theorem clique_le (H : S.Plane) {P : Set J} (hP : CutClique S.β (range S.c) P) : P.ncard ≤ n := by
  obtain ⟨hβ, hC, hcut⟩ := hP
  have hn := S.hn
  by_cases h2 : P.ncard ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_ncard_iff_nontrivial_and_finite.1 (not_le.1 h2)).1
  -- a second component `E` with `x` on its boundary
  have key : ∀ y ∈ P, x ≠ y → ∃ E : Comp N, E ≠ none ∧ x ∈ S.bd E ∧ y ∈ S.bd E := by
    intro y hy hxy
    obtain ⟨E, E', hne, h1, h2, h3, h4⟩ := (H.cut x y hxy).1 (hcut x hx y hy hxy)
    by_cases hE : E = none
    · exact ⟨E', fun h => hne (hE.trans h.symm), h3, h4⟩
    · exact ⟨E, hE, h1, h2⟩
  obtain ⟨E, hE, hxE, -⟩ := key y hy hxy
  have hsub : P ⊆ S.β ∩ S.bd E := by
    intro z hz
    refine ⟨hβ hz, ?_⟩
    by_cases hxz : x = z
    · exact hxz ▸ hxE
    obtain ⟨E', hE', h1, h2⟩ := key z hz hxz
    by_cases hEE : E' = E
    · exact hEE ▸ h2
    · exact (S.no_three (E₁ := none) hE.symm hE'.symm (Ne.symm hEE) (hβ hx) hxE h1).elim
  cases E with
  | none => exact absurd rfl hE
  | some w =>
    rcases List.eq_nil_or_concat w with rfl | ⟨u, l, rfl⟩
    · exfalso
      apply hC x hx
      have h1 := hsub hx
      rw [← S.contact]; refine ⟨h1.1, ?_⟩
      obtain ⟨z, hz, h⟩ := h1.2
      exact h ▸ hz
    · rw [List.concat_eq_append] at hsub
      have h3 := (S.theoremB_c u l).1
      exact h3 ▸ ncard_le_ncard (hsub.trans (β_contacts u l)) ((S.K_finite _).subset sdiff_subset)

theorem clique_exists (H : S.Plane) : ∃ P, CutClique S.β (range S.c) P ∧ P.ncard = n := by
  have := S.neZero
  refine ⟨S.K [0] \ {x | S.R^[([] : List (ZMod N)).length] x ∈ S.τ}, ?_, (S.theoremB_c [] 0).1⟩
  have hβ : S.K [0] \ {x | S.R^[([] : List (ZMod N)).length] x ∈ S.τ} ⊆ S.β := by
    intro x hx
    rcases (S.theoremB_c [] 0).2.2 hx with h | ⟨i, hi, -⟩
    · exact h
    · simp at hi
  refine ⟨hβ, fun x hx hc => ?_, fun x hx y hy hxy => ?_⟩
  · have := S.level_unique (i := 0) hc (S.mem_K_iff.1 hx.1).2
    simp at this
  · exact (H.cut x y hxy).2 ⟨none, some [0], by simp, hβ hx, hβ hy, (S.mem_K_iff.1 hx.1).1, (S.mem_K_iff.1 hy.1).1⟩

/-- A homeomorphism which maps `β` onto `β'` and `Crit` onto `Crit'` preserves the exponents. -/
theorem exponents_eq {J' : Type*} [TopologicalSpace J'] {N' n' m' : ℕ} {S' : GasketSystem J' N' n' m'} (H : S.Plane)
    (H' : S'.Plane) (h : J ≃ₜ J') (hβ : h '' S.β = S'.β) (hC : h '' range S.c = range S'.c) : n = n' ∧ m = m' := by
  have hN : N = N' := by
    rw [← S.ncard_crit, ← S'.ncard_crit, ← hC, ncard_image_of_injective _ h.injective]
  have h1 : n ≤ n' := by
    obtain ⟨P, ⟨p1, p2, p3⟩, hP⟩ := clique_exists H
    rw [← hP, ← ncard_image_of_injective P h.injective]
    refine clique_le H' ⟨hβ ▸ image_mono p1, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ hc
      rw [← hC, h.injective.mem_set_image] at hc; exact p2 x hx hc
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact (p3 x hx y hy fun e => hxy (e ▸ rfl)).map h
  have h2 : n' ≤ n := by
    obtain ⟨P, ⟨p1, p2, p3⟩, hP⟩ := clique_exists H'
    rw [← hP, ← ncard_image_of_injective P h.symm.injective]
    have e1 : ∀ z, h.symm z ∈ S.β ↔ z ∈ S'.β := fun z => by
      rw [← hβ, ← h.injective.mem_set_image, h.apply_symm_apply]
    have e2 : ∀ z, h.symm z ∈ range S.c ↔ z ∈ range S'.c := fun z => by
      rw [← hC, ← h.injective.mem_set_image, h.apply_symm_apply]
    refine clique_le H ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact (e1 x).2 (p1 hx)
    · rintro _ ⟨x, hx, rfl⟩ hc; exact p2 x hx ((e2 x).1 hc)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact (p3 x hx y hy fun e => hxy (e ▸ rfl)).map h.symm
  have := S.hN; have := S'.hN
  omega

end GasketSystem

end Gasket
