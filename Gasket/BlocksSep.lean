import Gasket.Separation

/-!
# Lemma 6.1 in six blocks

`K` is compact, the components of its complement are Jordan domains, `P ⊆ K` is finite, and no point of `P` lies on the boundary of three components (`SepData`).
`K \ P` is the disjoint union of non-empty relatively open sets, the *colours* (`Colouring`; the colour `i` is `(K \ P) ∩ O i`).
`occ P O F i`: the colour `i` occurs on `∂F`. `colAt P O A x`: the colours which accumulate at `x` along `A`.
`lemma_6_1_block1` to `lemma_6_1_block6` are the statements of the blocks.
-/

namespace Gasket.BlocksSep

open Gasket Function Set Topology Complex
open OnePoint hiding some

variable {ι : Type*} {K P : Set Sph} {O : ι → Set Sph}

/-- the colour `i` occurs on the boundary of `F` -/
def occ (P : Set Sph) (O : ι → Set Sph) (F : Set Sph) (i : ι) : Prop := ∃ y ∈ frontier F, y ∈ O i ∧ y ∉ P

/-- **Lemma 6.1, Block 1** (A criterion for a single class): let the colours be split into two classes `I`, `Iᶜ`, let `Δ` be open and `W ⊆ Δ \ P` open and connected. Suppose that every component which
meets `W` has boundary points off `P` in `Δ`, and only of one class there. Then the points of `K \ P` in `Δ ∩ closure W` belong to one class. -/
theorem lemma_6_1_block1 (S : SepData K P) (C : Colouring K P O) (I : Set ι) {Δ W : Set Sph} (hΔ : IsOpen Δ) (oW : IsOpen W) (cW : IsPreconnected W) (hW : W ⊆ Δ \ P)
    (h1 : ∀ F ∈ Comps K, (F ∩ W).Nonempty → (∃ y ∈ frontier F, y ∈ Δ ∧ y ∉ P) ∧
      ∀ y ∈ frontier F, ∀ z ∈ frontier F, y ∈ Δ → z ∈ Δ → y ∉ P → z ∉ P → ∀ i j, y ∈ O i → z ∈ O j → (i ∈ I ↔ j ∈ I)) :
    ∀ y ∈ closure W, ∀ z ∈ closure W, y ∈ Δ → z ∈ Δ → y ∈ K \ P → z ∈ K \ P → ∀ i j, y ∈ O i → z ∈ O j → (i ∈ I ↔ j ∈ I) := by
  obtain ⟨o1, hc, hd⟩ := C.split I
  have o2 := (C.split Iᶜ).1
  have hU : ∀ (J : Set ι) y, y ∈ (⋃ i ∈ J, O i) ↔ ∃ k ∈ J, y ∈ O k := fun J y => by simp
  have key := colour_const S.closed S.fin o1 o2 hc hd hΔ oW cW (hW.trans sdiff_subset) (disjoint_left.2 fun x hx => (hW hx).2)
    (fun F hF hne => by
      rintro ⟨⟨y, hy, hyΔ, hyO, hyP⟩, z, hz, hzΔ, hzO, hzP⟩
      obtain ⟨i, hi, hyi⟩ := (hU I y).1 hyO
      obtain ⟨j, hj, hzj⟩ := (hU Iᶜ z).1 hzO
      exact hj (((h1 F hF hne).2 y hy z hz hyΔ hzΔ hyP hzP i j hyi hzj).1 hi))
    (fun F hF hne => (h1 F hF hne).1)
  intro y hy z hz hyΔ hzΔ hyK hzK i j hyi hzj
  by_contra hcon
  refine key ?_
  by_cases hi : i ∈ I
  · have hj : j ∉ I := fun hj => hcon ⟨fun _ => hj, fun _ => hi⟩
    exact ⟨⟨y, hy, hyΔ, hyK.1, (hU _ _).2 ⟨i, hi, hyi⟩, hyK.2⟩, z, hz, hzΔ, hzK.1, (hU _ _).2 ⟨j, hj, hzj⟩, hzK.2⟩
  · have hj : j ∈ I := by by_contra hj; exact hcon ⟨fun h => absurd h hi, fun h => absurd h hj⟩
    exact ⟨⟨z, hz, hzΔ, hzK.1, (hU _ _).2 ⟨j, hj, hzj⟩, hzK.2⟩, y, hy, hyΔ, hyK.1, (hU _ _).2 ⟨i, hi, hyi⟩, hyK.2⟩

/-- **Lemma 6.1, Block 2** (A boundary with both classes): for every splitting of the colours into two non-empty classes there is a component on whose boundary both occur. -/
theorem lemma_6_1_block2 (S : SepData K P) (C : Colouring K P O) (I : Set ι) (h1 : I.Nonempty) (h2 : Iᶜ.Nonempty) :
    ∃ F ∈ Comps K, (∃ i ∈ I, occ P O F i) ∧ ∃ i ∉ I, occ P O F i := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact exists_mixed S C I hi hj

/-- **Lemma 6.1, Block 3** (Colours along one boundary): if both classes occur on `∂F`, then there are two points of `P` on `∂F` at which both accumulate along `∂F`. At most two colours accumulate
along `∂F` at a point of `P`. -/
theorem lemma_6_1_block3 [Finite ι] (S : SepData K P) (C : Colouring K P O) {F : Set Sph} (hF : F ∈ Comps K) :
    (∀ I : Set ι, (∃ i ∈ I, occ P O F i) → (∃ i ∉ I, occ P O F i) → ∃ x ∈ P ∩ frontier F, ∃ y ∈ P ∩ frontier F, x ≠ y ∧
      ∀ z, z = x ∨ z = y → (∃ i ∈ I, i ∈ colAt P O (frontier F) z) ∧ ∃ i ∉ I, i ∈ colAt P O (frontier F) z) ∧
    ∀ x ∈ P ∩ frontier F, (colAt P O (frontier F) x).ncard ≤ 2 := by
  refine ⟨fun I h1 h2 => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, y, hy, hxy, xF, yF, a1, a2, a3, a4⟩ := two_changes S C hF I h1 h2
    refine ⟨x, ⟨hx, xF⟩, y, ⟨hy, yF⟩, hxy, ?_⟩
    rintro z (rfl | rfl)
    · exact ⟨a1, a2⟩
    · exact ⟨a3, a4⟩
  · by_cases h : Nonempty ι
    · obtain ⟨a, b, hab⟩ := colAt_two S C hF hx.1 hx.2 h.some
      exact (ncard_le_ncard hab (toFinite _)).trans (ncard_insert_le _ _ |>.trans (by rw [ncard_singleton]))
    · have : colAt P O (frontier F) x = ∅ := eq_empty_of_forall_notMem fun i _ => h ⟨i⟩
      rw [this, ncard_empty]; omega

/-- **Lemma 6.1, Block 4** (Exactly two colours at a point of P): if at least two colours accumulate at `x ∈ P`, then `x` lies on the boundaries of two components, every colour which accumulates at `x` does so
along both boundaries, and there are exactly two such colours. -/
theorem lemma_6_1_block4 [Finite ι] (hS : Schoenflies) (S : SepData K P) (C : Colouring K P O) {x : Sph} (hx : x ∈ P) (h : (colAt P O K x).Nontrivial) :
    ∃ F₁ ∈ Comps K, ∃ F₂ ∈ Comps K, F₁ ≠ F₂ ∧ x ∈ frontier F₁ ∧ x ∈ frontier F₂ ∧ colAt P O (frontier F₁) x = colAt P O K x ∧
      colAt P O (frontier F₂) x = colAt P O K x ∧ (colAt P O K x).ncard = 2 := by
  obtain ⟨i, hi, j, hj, hij⟩ := h
  obtain ⟨F₁, h1, F₂, h2, h12, x1, x2, s1, s2⟩ := two_comps S C hS hx hij hi hj
  have e1 : colAt P O (frontier F₁) x = colAt P O K x := (colAt_mono (comp_frontier S.closed h1) x).antisymm s1
  refine ⟨F₁, h1, F₂, h2, h12, x1, x2, e1, (colAt_mono (comp_frontier S.closed h2) x).antisymm s2, le_antisymm (e1 ▸ (lemma_6_1_block3 S C h1).2 x ⟨hx, x1⟩) ?_⟩
  rw [← ncard_pair hij]
  exact ncard_le_ncard (pair_subset hi hj) (toFinite _)

/-- **Lemma 6.1, Block 5** (The bound r ≤ p₂): `r ≥ 2` colours; then `r ≤ p₂`, the number of points of `P` on the boundaries of two components. -/
theorem lemma_6_1_block5 [Fintype ι] (hS : Schoenflies) (S : SepData K P) (C : Colouring K P O) (h2 : 2 ≤ Fintype.card ι) :
    (∀ i, ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ i ∈ colAt P O K x ∧ i ∈ colAt P O K y ∧ (colAt P O K x).Nontrivial ∧ (colAt P O K y).Nontrivial) ∧
    Fintype.card ι ≤ (twice K P).ncard := by
  refine ⟨fun i => ?_, (separation hS S C h2).1⟩
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 h2
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨F, hF, h3, h4⟩ := lemma_6_1_block2 S C {i} ⟨i, rfl⟩ ⟨j, hj⟩
  obtain ⟨x, hx, y, hy, hxy, h⟩ := (lemma_6_1_block3 S C hF).1 {i} h3 h4
  have hm := fun z => colAt_mono (P := P) (O := O) (comp_frontier S.closed hF) z
  have hz : ∀ z, z = x ∨ z = y → i ∈ colAt P O K z ∧ (colAt P O K z).Nontrivial := fun z hz => by
    obtain ⟨⟨k, hk, a⟩, l, hl, b⟩ := h z hz
    obtain rfl : k = i := hk
    exact ⟨hm z a, _, hm z a, _, hm z b, fun e => hl e.symm⟩
  exact ⟨x, hx.1, y, hy.1, hxy, (hz x (Or.inl rfl)).1, (hz y (Or.inr rfl)).1, (hz x (Or.inl rfl)).2, (hz y (Or.inr rfl)).2⟩

/-- **Lemma 6.1, Block 6** (The case r = p): `r = p ≥ 2` colours; then `P` lies on the boundaries of two different components. -/
theorem lemma_6_1_block6 [Fintype ι] (hS : Schoenflies) (S : SepData K P) (C : Colouring K P O) (h2 : 2 ≤ Fintype.card ι) (h : Fintype.card ι = P.ncard) :
    ∃ F₁ ∈ Comps K, ∃ F₂ ∈ Comps K, F₁ ≠ F₂ ∧ P ⊆ frontier F₁ ∩ frontier F₂ := (separation hS S C h2).2 h

end Gasket.BlocksSep
