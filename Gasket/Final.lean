import Gasket.Components
import Gasket.MainDetermined
import Gasket.MainFlip
import Gasket.RealG

/-!
# The theorems of the article, under theorems from textbooks only

The hypotheses are the propositions of `Gasket/Textbook.lean`: `Boettcher`, `Schoenflies`, `Caratheodory` for maps with (G); `Boettcher`,
`Schoenflies`, `Mane`, `NoIndifferent` for MS maps. No lemma of the article is assumed. The statements are about the actual map `Rhat lam n m`
on the sphere, its Julia set and the components of the basin of `∞`.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

/-- **Hypothesis (G)** (Definition 2.6) -/
structure HypG (lam : ℂ) (n m : ℕ) : Prop where
  crit : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)
  lc : LocallyConnectedSpace (frontier (Bas lam n m))

/-- **MS map** (Definition 2.5): the free critical points lie on `β` and have finite orbits. (They are then strictly preperiodic, by `lemma_2_8`.) -/
structure IsMS (lam : ℂ) (n m : ℕ) : Prop where
  crit : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)
  fin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite

/-- The components of the basin of `∞`. For MS maps these are the Fatou components (`ms_facts`). -/
def FC (lam : ℂ) (n m : ℕ) : Set (Set Sph) := {U | ∃ x ∈ basin lam n m, U = connectedComponentIn (basin lam n m) x}

/-- everything which the combinatorial part needs, in one statement -/
structure Model {lam : ℂ} {n m : ℕ} [NeZero (n + m)] (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (I : Input lam n m)
    (d : Comp (n + m) → Set Sph) : Prop where
  plane : I.PlaneInput hlam hn hm
  comps : Components I hlam hn hm d

variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)] (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)

theorem model_G (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (h : HypG lam n m) : ∃ I d, Model hlam hn hm I d := by
  obtain ⟨Φ, D⟩ := exists_discCoord hB hC hlam hn hm h.crit h.lc
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS h.crit
  exact ⟨_, _, T.planeInput D hlam hn hm hS h.crit, T.components D hlam hn hm hS h.crit⟩

theorem model_MS (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (h : IsMS lam n m) :
    ∃ I d, Model hlam hn hm I d ∧ I.Shrink hlam hn hm ∧ basin lam n m = (Julia lam n m)ᶜ := by
  obtain ⟨Φ, D⟩ := exists_discCoord_ms hB hM hNI hlam hn hm h.crit h.fin
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS h.crit
  exact ⟨_, _, ⟨T.planeInput D hlam hn hm hS h.crit, T.components D hlam hn hm hS h.crit⟩,
    T.shrink D hlam hn hm hS h.crit hM hNI h.fin, T.basin_compl D hlam hn hm hS h.crit hM hNI h.fin⟩

/-! ### Lemma 2.7 and Theorem A -/

omit [NeZero (n + m)] in
include hlam hn hm in
/-- **Lemma 2.7**: an MS map satisfies (G); the complement of `J` is the basin of `∞`; `J` is connected and locally connected. -/
theorem lemma_2_7 (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (h : IsMS lam n m) :
    HypG lam n m ∧ basin lam n m = (Julia lam n m)ᶜ ∧ IsPreconnected (Julia lam n m) ∧ LocallyConnectedSpace (Julia lam n m) := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨Φ, D⟩ := exists_discCoord_ms hB hM hNI hlam hn hm h.crit h.fin
  obtain ⟨I, d, M, Z, hc⟩ := model_MS hlam hn hm hB hS hM hNI h
  have hP := I.plane hlam hn hm M.plane
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 M.plane.conn
  refine ⟨⟨h.crit, D.locallyConnected⟩, hc, M.plane.conn, ?_⟩
  have hs : Shrinks (I.sys hlam hn hm) := ⟨hP.hg, hP.hR, Z⟩
  exact locallyConnected_of_shrinks (fun w => (isCompact_range ((I.sys hlam hn hm).G_cont hP.hg w)).isClosed) hs

variable {hlam hn hm}

/-- **Theorem A and Corollary 3.4** (without the coordinate on `T`): `β` and `τ` are Jordan curves with the parametrisations `γ`, `δ`, and
they meet exactly in the free critical points. -/
theorem Model.theoremA {I : Input lam n m} {d} (_ : Model hlam hn hm I d) : ∃ γ δ : UnitAddCircle → ℂ, Continuous γ ∧ Injective γ ∧ Continuous δ ∧ Injective δ ∧
    range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m) ∧ range (fun t => (δ t : Sph)) = frontier (Trap lam n m) ∧
    (∀ θ, R lam n m (γ θ) = γ (n • θ)) ∧ (∀ t, R lam n m (δ t) = γ (m • t)) ∧
    frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m := by
  obtain ⟨h1, h2⟩ := Gasket.theoremA hn hm I.rays
  exact ⟨I.γ, I.δ, h1.continuous, h1.injective, h2.continuous, h2.injective, I.range_γ, I.range_δ, I.rays.R_γ, I.rays.R_δ,
    corollary_3_4 I.rays hlam hn hm I.range_γ I.range_δ I.G⟩

/-! ### Theorem C for the actual components -/

theorem Components.mem_FC {I : Input lam n m} {d} (C : Components I hlam hn hm d) {U : Set Sph} : U ∈ FC lam n m ↔ ∃ E, d E = U := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← C.cover] at hx
    obtain ⟨E, hE⟩ := mem_iUnion.1 hx
    exact ⟨E, (C.comp E x hE).symm⟩
  · rintro ⟨E, rfl⟩
    obtain ⟨x, hx⟩ := C.nonempty E
    exact ⟨x, C.cover ▸ mem_iUnion.2 ⟨E, hx⟩, (C.comp E x hx).symm⟩

theorem Components.fr_inter {I : Input lam n m} {d} (C : Components I hlam hn hm d) (E E') :
    frontier (d E) ∩ frontier (d E') = Subtype.val '' ((I.sys hlam hn hm).bd E ∩ (I.sys hlam hn hm).bd E') := by
  rw [C.fr, C.fr, image_inter Subtype.val_injective]

theorem Components.cn_eq {I : Input lam n m} {d} (C : Components I hlam hn hm d) (E E') :
    (frontier (d E) ∩ frontier (d E')).ncard = (I.sys hlam hn hm).cn E E' := by
  rw [C.fr_inter, ncard_image_of_injective _ Subtype.val_injective]; rfl

theorem sys_iter (I : Input lam n m) (k : ℕ) (x : Julia lam n m) :
    (((I.sys hlam hn hm).R^[k] x : Julia lam n m) : Sph) = (Rhat lam n m)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl

theorem sys_crit_iter (I : Input lam n m) (k : ℕ) (x : Julia lam n m) :
    (I.sys hlam hn hm).R^[k] x ∈ range (I.sys hlam hn hm).c ↔ (Rhat lam n m)^[k] x ∈ ((↑) '' Crit lam n m : Set Sph) := by
  rw [I.sys_crit, sys_iter]
  exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩

/-- **Theorem C** for the components of the basin: they are Jordan domains; no point lies on three boundaries; a point lies on two boundaries
if and only if it is an iterated preimage of a free critical point; `B` and `T` touch in `n + m` points, two other components in at most
`max n m` points. -/
theorem Model.theoremC {I : Input lam n m} {d} (M : Model hlam hn hm I d) :
    (∀ U ∈ FC lam n m, ∃ e : UnitAddCircle → Sph, Continuous e ∧ Injective e ∧ range e = frontier U) ∧
    (∀ U ∈ FC lam n m, ∀ V ∈ FC lam n m, ∀ W ∈ FC lam n m, U ≠ V → U ≠ W → V ≠ W → frontier U ∩ frontier V ∩ frontier W = ∅) ∧
    (∀ x, (∃ U ∈ FC lam n m, ∃ V ∈ FC lam n m, U ≠ V ∧ x ∈ frontier U ∧ x ∈ frontier V) ↔
      ∃ k, (Rhat lam n m)^[k] x ∈ ((↑) '' Crit lam n m : Set Sph)) ∧
    (frontier (Bas lam n m) ∩ frontier (Trap lam n m)).ncard = n + m ∧
    (∀ U ∈ FC lam n m, ∀ V ∈ FC lam n m, U ≠ V → ¬(U = Bas lam n m ∧ V = Trap lam n m) → ¬(U = Trap lam n m ∧ V = Bas lam n m) →
      (frontier U ∩ frontier V).Finite ∧ (frontier U ∩ frontier V).ncard ≤ max n m) := by
  have C := M.comps
  set S := I.sys hlam hn hm with hSd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨E, rfl⟩ := C.mem_FC.1 hU
    exact C.curve E
  · intro U hU V hV W hW h1 h2 h3
    obtain ⟨E, rfl⟩ := C.mem_FC.1 hU
    obtain ⟨E', rfl⟩ := C.mem_FC.1 hV
    obtain ⟨E'', rfl⟩ := C.mem_FC.1 hW
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    rw [C.fr_inter] at hx1
    rw [C.fr] at hx2
    obtain ⟨y, ⟨a1, a2⟩, rfl⟩ := hx1
    obtain ⟨y', a3, h⟩ := hx2
    rw [Subtype.val_injective h] at a3
    exact S.no_three (fun h => h1 (congrArg d h)) (fun h => h2 (congrArg d h)) (fun h => h3 (congrArg d h)) a1 a2 a3
  · intro x; constructor
    · rintro ⟨U, hU, V, hV, h, hx1, hx2⟩
      obtain ⟨E, rfl⟩ := C.mem_FC.1 hU
      obtain ⟨E', rfl⟩ := C.mem_FC.1 hV
      have h1 : x ∈ frontier (d E) ∩ frontier (d E') := ⟨hx1, hx2⟩
      rw [C.fr_inter] at h1
      obtain ⟨y, ⟨a1, a2⟩, rfl⟩ := h1
      obtain ⟨k, hk⟩ := (S.double_point_iff y).1 ⟨E, E', fun h' => h (congrArg d h'), a1, a2⟩
      exact ⟨k, (sys_crit_iter I k y).1 hk⟩
    · rintro ⟨k, hk⟩
      have hxJ : x ∈ Julia lam n m := by
        have h1 : (Rhat lam n m)^[k] x ∈ Julia lam n m := by
          obtain ⟨c, hc, h⟩ := hk; rw [← h]; exact frontier_Bas_subset hlam hn hm (I.G c hc)
        clear hk
        induction k with
        | zero => exact h1
        | succ k ih => rw [iterate_succ_apply', R_mem_Julia hlam hn hm] at h1; exact ih h1
      obtain ⟨E, E', h, a1, a2⟩ := (S.double_point_iff ⟨x, hxJ⟩).2 ⟨k, (sys_crit_iter I k ⟨x, hxJ⟩).2 hk⟩
      exact ⟨d E, C.mem_FC.2 ⟨E, rfl⟩, d E', C.mem_FC.2 ⟨E', rfl⟩, fun h' => h (C.inj h'), C.fr E ▸ ⟨_, a1, rfl⟩, C.fr E' ▸ ⟨_, a2, rfl⟩⟩
  · rw [← C.none', ← C.nil, C.cn_eq]; exact S.cn_B_T
  · intro U hU V hV h h1 h2
    obtain ⟨E, rfl⟩ := C.mem_FC.1 hU
    obtain ⟨E', rfl⟩ := C.mem_FC.1 hV
    have hne : E ≠ E' := fun h' => h (congrArg d h')
    refine ⟨by rw [C.fr_inter]; exact (contacts_finite S hne).image _, ?_⟩
    rw [C.cn_eq]
    exact S.cn_le hne (fun h => h1 ⟨h.1 ▸ C.none', h.2 ▸ C.nil⟩) (fun h => h2 ⟨h.1 ▸ C.nil, h.2 ▸ C.none'⟩)

/-! ### Theorem B for the actual curves -/

/-- `x ∈ τ^k` -/
def tauK (lam : ℂ) (n m k : ℕ) : Set Sph := (Rhat lam n m)^[k] ⁻¹' frontier (Trap lam n m)

/-- **Theorem B** (corners lemma) for the actual curves. Let `V` be a component of the basin with `∂V ⊆ τ^{k+1}`. The corners of
`∂V`, that is its points in `R^{-(k+1)}(Crit)`, are `n + m` in number and are exactly the points of `∂V` in `β ∪ τ^0 ∪ ⋯ ∪ τ^k`; exactly `m`
of them lie in `τ^k`, all on the boundary of one component `P` with `∂P ⊆ τ^k`; the other `n` lie in `β ∪ τ^0 ∪ ⋯ ∪ τ^{k-1}`. -/
theorem Model.theoremB {I : Input lam n m} {d} (M : Model hlam hn hm I d) (k : ℕ) {V : Set Sph} (hV : V ∈ FC lam n m)
    (hVk : frontier V ⊆ tauK lam n m (k + 1)) :
    let K := {x ∈ frontier V | (Rhat lam n m)^[k + 1] x ∈ ((↑) '' Crit lam n m : Set Sph)}
    K.ncard = n + m ∧ frontier V ∩ (frontier (Bas lam n m) ∪ ⋃ i ≤ k, tauK lam n m i) = K ∧
    (K ∩ tauK lam n m k).ncard = m ∧
    (∃ P ∈ FC lam n m, frontier P ⊆ tauK lam n m k ∧ K ∩ tauK lam n m k ⊆ frontier P) ∧
    (K \ tauK lam n m k).ncard = n ∧ K \ tauK lam n m k ⊆ frontier (Bas lam n m) ∪ ⋃ i < k, tauK lam n m i := by
  intro K
  have C := M.comps
  set S := I.sys hlam hn hm with hSd
  obtain ⟨E, rfl⟩ := C.mem_FC.1 hV
  have hτ : ∀ x : Julia lam n m, x ∈ S.τ ↔ (x : Sph) ∈ frontier (Trap lam n m) := I.sys_τ hlam hn hm
  have hβ : ∀ x : Julia lam n m, x ∈ S.β ↔ (x : Sph) ∈ frontier (Bas lam n m) := I.sys_β hlam hn hm
  have hτk : ∀ (i : ℕ) (x : Julia lam n m), S.R^[i] x ∈ S.τ ↔ (x : Sph) ∈ tauK lam n m i := fun i x => by
    rw [hτ, sys_iter]; rfl
  have hE : ∀ x ∈ S.bd E, S.R^[k + 1] x ∈ S.τ := fun x hx => (hτk _ x).2 (hVk (C.fr E ▸ ⟨x, hx, rfl⟩))
  have hbt : ∀ x ∈ S.β, x ∈ S.τ → x ∈ range S.c := fun x h1 h2 => S.contact ▸ ⟨h1, h2⟩
  -- `V = U_w` with `|w| = k + 1`
  obtain ⟨w, l, rfl, hwk⟩ : ∃ w l, E = some (w ++ [l]) ∧ w.length = k := by
    cases E with
    | none => exact absurd (hbt _ (S.R_iter_β (S.c_mem_β 0) (k + 1)) (hE _ (S.c_mem_β 0))) (S.norel (k + 1) (by omega) 0)
    | some w =>
      have hlen : w.length = k + 1 := by
        rcases lt_trichotomy w.length (k + 1) with h | h | h
        · exfalso
          have h1 := hE _ ⟨_, S.c_mem_τ 0, rfl⟩
          rw [show k + 1 = (k + 1 - w.length) + w.length by omega, iterate_add_apply, S.R_iter_G] at h1
          exact S.norel _ (by omega) 0 (hbt _ (S.R_iter_β (S.c_mem_β 0) _) h1)
        · exact h
        · exfalso
          obtain ⟨y, ⟨⟨i, rfl⟩, hy⟩⟩ : {y ∈ range S.c | S.g 0 y ∈ S.τ}.Nonempty := by
            rw [nonempty_iff_ne_empty]; intro h0
            have := S.count_τ 0
            rw [h0, ncard_empty] at this; omega
          have h1 := hE _ ⟨_, hy, rfl⟩
          obtain ⟨u, v, rfl, hu⟩ : ∃ u v, w = u ++ v ∧ u.length = k + 1 :=
            ⟨w.take (k + 1), w.drop (k + 1), (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
          rw [S.G_append, ← hu, S.R_iter_G] at h1
          rw [List.length_append, hu] at h
          obtain ⟨p, hp⟩ : ∃ p, v.length = p + 1 := ⟨v.length - 1, by omega⟩
          have h2 := S.R_iter_β (S.R_τ h1) p
          rw [← iterate_succ_apply, Nat.succ_eq_add_one, ← hp, S.R_iter_G] at h2
          obtain ⟨i', hi'⟩ := hbt _ h2 hy
          exact S.norel 1 le_rfl i' (by rw [iterate_one, hi', S.R_g]; exact ⟨i, rfl⟩)
      rcases List.eq_nil_or_concat w with rfl | ⟨w', l, rfl⟩
      · simp at hlen
      · rw [List.concat_eq_append] at hlen ⊢
        exact ⟨w', l, rfl, by simpa using hlen⟩
  subst hwk
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := I.theoremB hlam hn hm w l
  have hlen : (w ++ [l]).length = w.length + 1 := by simp
  have hK : K = Subtype.val '' S.K (w ++ [l]) := by
    ext x; constructor
    · rintro ⟨hx1, hx2⟩
      rw [C.fr] at hx1
      obtain ⟨y, hy, rfl⟩ := hx1
      exact ⟨y, S.mem_K_iff.2 ⟨hy, by rw [hlen]; exact (sys_crit_iter I _ y).2 hx2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a1, a2⟩ := S.mem_K_iff.1 hy
      rw [hlen] at a2
      exact ⟨C.fr _ ▸ ⟨y, a1, rfl⟩, (sys_crit_iter I _ y).1 a2⟩
  have hKt : K ∩ tauK lam n m w.length = Subtype.val '' (S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ}) := by
    rw [hK]; ext x; constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩; exact ⟨y, ⟨hy, (hτk _ y).2 hx⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hx⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, (hτk _ y).1 hx⟩
  have hKd : K \ tauK lam n m w.length = Subtype.val '' (S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ}) := by
    rw [hK]; ext x; constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩; exact ⟨y, ⟨hy, fun h => hx ((hτk _ y).1 h)⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hx⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, fun h => hx ((hτk _ y).2 h)⟩
  refine ⟨by rw [hK, ncard_image_of_injective _ Subtype.val_injective]; exact h1, ?_,
    by rw [hKt, ncard_image_of_injective _ Subtype.val_injective]; exact h2, ⟨d (some w), C.mem_FC.2 ⟨_, rfl⟩, ?_, ?_⟩,
    by rw [hKd, ncard_image_of_injective _ Subtype.val_injective]; exact h4, ?_⟩
  · rw [hK, ← h7]; ext x; constructor
    · rintro ⟨hx1, hx2⟩
      rw [C.fr] at hx1
      obtain ⟨y, hy, rfl⟩ := hx1
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      rcases hx2 with h | h
      · exact Or.inl ((hβ y).2 h)
      · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
        exact Or.inr ⟨i, by rw [hlen]; omega, (hτk i y).2 h⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      refine ⟨C.fr _ ▸ ⟨y, hy, rfl⟩, ?_⟩
      rcases h with h | ⟨i, hi, h⟩
      · exact Or.inl ((hβ y).1 h)
      · exact Or.inr (mem_iUnion₂.2 ⟨i, by rw [hlen] at hi; omega, (hτk i y).1 h⟩)
  · rw [C.fr]
    rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact (hτk _ _).1 (by rw [S.R_iter_G]; exact hz)
  · rw [hKt, C.fr]
    refine image_mono fun x hx => ?_
    obtain ⟨z, ⟨⟨hz, -⟩, -⟩, h⟩ := h3 hx
    exact ⟨z, hz, h⟩
  · rw [hKd]
    rintro _ ⟨y, hy, rfl⟩
    rcases h6 hy with h | ⟨i, hi, h⟩
    · exact Or.inl ((hβ y).1 h)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, (hτk i y).1 h⟩)

/-! ### Homeomorphisms of the sphere -/

theorem image_FC {lam mu : ℂ} {n m n' m' : ℕ} (H : Sph ≃ₜ Sph) (hH : H '' basin lam n m = basin mu n' m') {U : Set Sph} (hU : U ∈ FC lam n m) :
    H '' U ∈ FC mu n' m' := by
  obtain ⟨x, hx, rfl⟩ := hU
  exact ⟨H x, hH ▸ mem_image_of_mem _ hx, by rw [H.image_connectedComponentIn hx, hH]⟩

theorem image_basin {lam mu : ℂ} {n m n' m' : ℕ} {H : Sph ≃ₜ Sph}
    (hJ : H '' Julia lam n m = Julia mu n' m') (h1 : basin lam n m = (Julia lam n m)ᶜ) (h2 : basin mu n' m' = (Julia mu n' m')ᶜ) :
    H '' basin lam n m = basin mu n' m' := by rw [h1, h2, ← hJ, image_compl_eq H.bijective]

/-- **Theorem D(c)** for the actual Julia sets, if the complements are the basins (for MS maps this is `lemma_2_7`). -/
theorem Model.theoremD_c {mu : ℂ} {n' m' : ℕ} [NeZero (n' + m')] {hmu : mu ≠ 0} {hn' : 2 ≤ n'} {hm' : 1 ≤ m'} {I : Input lam n m} {d}
    (M : Model hlam hn hm I d) {I' : Input mu n' m'} {d'} (M' : Model hmu hn' hm' I' d') (h1 : basin lam n m = (Julia lam n m)ᶜ)
    (h2 : basin mu n' m' = (Julia mu n' m')ᶜ) (H : Sph ≃ₜ Sph) (hJ : H '' Julia lam n m = Julia mu n' m') :
    (n = n' ∧ m = m') ∧ (n ≠ m → H '' Bas lam n m = Bas mu n' m' ∧ H '' Trap lam n m = Trap mu n' m') := by
  have C := M.comps
  have C' := M'.comps
  have hb := image_basin hJ h1 h2
  have hb' : H.symm '' basin mu n' m' = basin lam n m := by rw [← hb, ← image_comp]; simp
  choose φ hφ using fun E => C'.mem_FC.1 (image_FC H hb (C.mem_FC.2 ⟨E, rfl⟩))
  have hinj : Injective φ := fun E E' h => C.inj (H.injective.image_injective ((hφ E).symm.trans (h ▸ hφ E')))
  have hsurj : Surjective φ := fun E' => by
    obtain ⟨E, hE⟩ := C.mem_FC.1 (image_FC H.symm hb' (C'.mem_FC.2 ⟨E', rfl⟩))
    refine ⟨E, C'.inj ?_⟩
    rw [hφ, hE, ← image_comp]; simp
  obtain ⟨h3, h4⟩ := theoremD_c_main hlam hmu hn hm hn' hm' I I' (Equiv.ofBijective φ ⟨hinj, hsurj⟩) (fun E E' => by
    change (I'.sys hmu hn' hm').cn (φ E) (φ E') = _
    rw [← C'.cn_eq, ← C.cn_eq, hφ, hφ, ← H.image_frontier, ← H.image_frontier, ← image_inter H.injective,
      ncard_image_of_injective _ H.injective])
  refine ⟨h3, fun hne => ?_⟩
  obtain ⟨h5, h6⟩ := h4 hne
  have h5 : φ none = none := h5
  have h6 : φ (some []) = some [] := h6
  rw [← C.none', ← C.nil, ← C'.none', ← C'.nil, ← hφ, ← hφ, h5, h6]
  exact ⟨rfl, rfl⟩

/-! ### The theorems for MS maps

`hB`, `hS`, `hM`, `hNI` are the theorems from textbooks. -/

section MS

omit [NeZero (n + m)]

variable (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent)
include hB hS hM hNI

/-- **Theorem A(a), (c), Corollary 3.4** for MS maps -/
theorem theoremA_MS (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) : ∃ γ δ : UnitAddCircle → ℂ, Continuous γ ∧ Injective γ ∧
    Continuous δ ∧ Injective δ ∧
    range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m) ∧ range (fun t => (δ t : Sph)) = frontier (Trap lam n m) ∧
    (∀ θ, R lam n m (γ θ) = γ (n • θ)) ∧ (∀ t, R lam n m (δ t) = γ (m • t)) ∧
    frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨I, d, M, -, -⟩ := model_MS hlam hn hm hB hS hM hNI h
  exact M.theoremA

/-- **Theorem B** for MS maps -/
theorem theoremB_MS (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (k : ℕ) {V : Set Sph} (hV : V ∈ FC lam n m)
    (hVk : frontier V ⊆ tauK lam n m (k + 1)) :
    let K := {x ∈ frontier V | (Rhat lam n m)^[k + 1] x ∈ ((↑) '' Crit lam n m : Set Sph)}
    K.ncard = n + m ∧ frontier V ∩ (frontier (Bas lam n m) ∪ ⋃ i ≤ k, tauK lam n m i) = K ∧
    (K ∩ tauK lam n m k).ncard = m ∧
    (∃ P ∈ FC lam n m, frontier P ⊆ tauK lam n m k ∧ K ∩ tauK lam n m k ⊆ frontier P) ∧
    (K \ tauK lam n m k).ncard = n ∧ K \ tauK lam n m k ⊆ frontier (Bas lam n m) ∪ ⋃ i < k, tauK lam n m i := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨I, d, M, -, -⟩ := model_MS hlam hn hm hB hS hM hNI h
  exact M.theoremB k hV hVk

/-- **Theorem C** for MS maps, for the actual Fatou components: Jordan boundaries, (c), and the numbers in (d) for `B`, `T` and the general bound.
The other statements of (b), (d), in terms of words, are in `Input.theoremC`, which applies to the `I` of `model_MS`. -/
theorem theoremC_MS (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) :
    (∀ U ∈ FC lam n m, ∃ e : UnitAddCircle → Sph, Continuous e ∧ Injective e ∧ range e = frontier U) ∧
    (∀ U ∈ FC lam n m, ∀ V ∈ FC lam n m, ∀ W ∈ FC lam n m, U ≠ V → U ≠ W → V ≠ W → frontier U ∩ frontier V ∩ frontier W = ∅) ∧
    (∀ x, (∃ U ∈ FC lam n m, ∃ V ∈ FC lam n m, U ≠ V ∧ x ∈ frontier U ∧ x ∈ frontier V) ↔
      ∃ k, (Rhat lam n m)^[k] x ∈ ((↑) '' Crit lam n m : Set Sph)) ∧
    (frontier (Bas lam n m) ∩ frontier (Trap lam n m)).ncard = n + m ∧
    (∀ U ∈ FC lam n m, ∀ V ∈ FC lam n m, U ≠ V → ¬(U = Bas lam n m ∧ V = Trap lam n m) → ¬(U = Trap lam n m ∧ V = Bas lam n m) →
      (frontier U ∩ frontier V).Finite ∧ (frontier U ∩ frontier V).ncard ≤ max n m) := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨I, d, M, -, -⟩ := model_MS hlam hn hm hB hS hM hNI h
  exact M.theoremC

/-- **Theorem D(a), (b)** for MS maps: homeomorphic Julia sets have the same exponents, and a homeomorphism preserves the set of the free
critical points. (For one MS map and one map with (G) see `theoremD_b_G`.) -/
theorem theoremD_MS {mu : ℂ} {n' m' : ℕ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (h : IsMS lam n m) (h' : IsMS mu n' m') (f : Julia lam n m ≃ₜ Julia mu n' m') : (n = n' ∧ m = m') ∧
      ∀ x : Julia lam n m, (∃ z ∈ Crit lam n m, (x : Sph) = (z : Sph)) ↔ ∃ z ∈ Crit mu n' m', (f x : Sph) = (z : Sph) := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M, -, -⟩ := model_MS hlam hn hm hB hS hM hNI h
  obtain ⟨I', d', M', -, -⟩ := model_MS hmu hn' hm' hB hS hM hNI h'
  exact ⟨theoremD_b_main hlam hmu hn hm hn' hm' I I' M.plane M'.plane h.fin f,
    (theoremD_a_main hlam hmu hn hm hn' hm' I I' M.plane M'.plane f).1⟩

/-- **Theorem D(c)** for MS maps -/
theorem theoremD_c_MS {mu : ℂ} {n' m' : ℕ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (h : IsMS lam n m) (h' : IsMS mu n' m') (H : Sph ≃ₜ Sph) (hJ : H '' Julia lam n m = Julia mu n' m') :
    (n = n' ∧ m = m') ∧ (n ≠ m → H '' Bas lam n m = Bas mu n' m' ∧ H '' Trap lam n m = Trap mu n' m') := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M, -, hc⟩ := model_MS hlam hn hm hB hS hM hNI h
  obtain ⟨I', d', M', -, hc'⟩ := model_MS hmu hn' hm' hB hS hM hNI h'
  exact M.theoremD_c M' hc hc' H hJ

/-- **Corollary 7.7** for MS maps: the Julia set determines the exponents and `λ`. -/
theorem corollary_7_7_MS {mu : ℂ} {n' m' : ℕ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (h : IsMS lam n m) (h' : IsMS mu n' m') (hJ : Julia lam n m = Julia mu n' m') : (n = n' ∧ m = m') ∧ lam = mu := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M, -, -⟩ := model_MS hlam hn hm hB hS hM hNI h
  obtain ⟨I', d', M', -, -⟩ := model_MS hmu hn' hm' hB hS hM hNI h'
  exact corollary_7_7_main hlam hmu hn hm hn' hm' I I' M.plane M'.plane hJ

/-- **Theorem E** (equivalence of (i) and (ii)) for MS maps with `N = n + m = n' + m'`: the combinatorial systems of the two maps exist, and
for them a homeomorphism with the prescribed values exists if and only if the prescription belongs to a consistent family. -/
theorem theoremE_MS {mu : ℂ} {n' m' N : ℕ} [NeZero N] [NeZero (n + m)] [NeZero (n' + m')] (hN : N = n + m) (hN' : N = n' + m')
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (h : IsMS lam n m) (h' : IsMS mu n' m') :
    ∃ I d I' d', Model hlam hn hm I d ∧ Model hmu hn' hm' I' d' ∧ ∀ F : Set (Julia lam n m × Julia mu n' m'),
      F ⊆ (I.sysN hlam hn hm hN).PC ×ˢ (I'.sysN hmu hn' hm' hN').PC →
      ((∃ f : Julia lam n m ≃ₜ Julia mu n' m', ∀ p ∈ F, f p.1 = p.2) ↔
        ∃ 𝒢, Consistent (I.sysN hlam hn hm hN) (I'.sysN hmu hn' hm' hN') 𝒢 ∧ F ∈ 𝒢) := by
  obtain ⟨I, d, M, Z, -⟩ := model_MS hlam hn hm hB hS hM hNI h
  obtain ⟨I', d', M', Z', -⟩ := model_MS hmu hn' hm' hB hS hM hNI h'
  exact ⟨I, d, I', d', M, M', fun F hF => theoremE_main hN hN' hlam hmu hn hm hn' hm' I I' M.plane M'.plane Z Z' hF⟩

/-- **Example 6.6**: for even `n` and `λ = -aⁿ < 0`, if `R_{λ,n,n}` is an MS map, uncountably many homeomorphisms of `J` onto itself are not
the restriction of a homeomorphism of the sphere. (That such a `λ` exists is shown in `Gasket/RealMS.lean`.) -/
theorem example_6_6_MS {a : ℝ} (hL : lam = lamA a n) (hn : 2 ≤ n) (he : Even n) (ha : 0 < a) (h : IsMS lam n n) :
    ¬ {f : Julia lam n n ≃ₜ Julia lam n n | ¬ ∃ H : Sph ≃ₜ Sph, ∀ x : Julia lam n n, H (x : Sph) = f x}.Countable := by
  have : NeZero (n + n) := ⟨by omega⟩
  have hlam : lam ≠ 0 := hL ▸ lamA_ne ha
  obtain ⟨I, d, M, Z, hc⟩ := model_MS hlam hn (show 1 ≤ n by omega) hB hS hM hNI h
  have C := M.comps
  refine fun hcount => example_6_6_main hL hlam hn he ha I M.plane.cont Z (Set.Countable.mono ?_ hcount)
  rintro f hf ⟨H, hH⟩
  refine hf fun E => ?_
  have hJ : H '' Julia lam n n = Julia lam n n := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hH ⟨y, hy⟩]; exact Subtype.coe_prop _
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, Subtype.coe_prop _, by rw [hH, f.apply_symm_apply]⟩
  obtain ⟨E', hE'⟩ := C.mem_FC.1 (image_FC H (image_basin hJ hc hc) (C.mem_FC.2 ⟨E, rfl⟩))
  refine ⟨E', Subtype.val_injective.image_injective ?_⟩
  rw [← C.fr, hE', ← H.image_frontier, C.fr, ← image_comp, ← image_comp]
  exact image_congr fun x _ => (hH x).symm

end MS

/-! ### The theorems for maps with (G) -/

section G

omit [NeZero (n + m)]

variable (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies)
include hB hC hS

/-- **Theorem A(a), (c), Corollary 3.4** under (G) -/
theorem theoremA_G (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG lam n m) : ∃ γ δ : UnitAddCircle → ℂ, Continuous γ ∧ Injective γ ∧
    Continuous δ ∧ Injective δ ∧
    range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m) ∧ range (fun t => (δ t : Sph)) = frontier (Trap lam n m) ∧
    (∀ θ, R lam n m (γ θ) = γ (n • θ)) ∧ (∀ t, R lam n m (δ t) = γ (m • t)) ∧
    frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  exact M.theoremA

/-- **Theorem B** under (G) -/
theorem theoremB_G (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG lam n m) (k : ℕ) {V : Set Sph} (hV : V ∈ FC lam n m)
    (hVk : frontier V ⊆ tauK lam n m (k + 1)) :
    let K := {x ∈ frontier V | (Rhat lam n m)^[k + 1] x ∈ ((↑) '' Crit lam n m : Set Sph)}
    K.ncard = n + m ∧ frontier V ∩ (frontier (Bas lam n m) ∪ ⋃ i ≤ k, tauK lam n m i) = K ∧
    (K ∩ tauK lam n m k).ncard = m ∧
    (∃ P ∈ FC lam n m, frontier P ⊆ tauK lam n m k ∧ K ∩ tauK lam n m k ⊆ frontier P) ∧
    (K \ tauK lam n m k).ncard = n ∧ K \ tauK lam n m k ⊆ frontier (Bas lam n m) ∪ ⋃ i < k, tauK lam n m i := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  exact M.theoremB k hV hVk

/-- **Theorem C** under (G), for the components of the basin of `∞` (the parts listed in `Model.theoremC`) -/
theorem theoremC_G (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG lam n m) :
    (∀ U ∈ FC lam n m, ∃ e : UnitAddCircle → Sph, Continuous e ∧ Injective e ∧ range e = frontier U) ∧
    (∀ U ∈ FC lam n m, ∀ V ∈ FC lam n m, ∀ W ∈ FC lam n m, U ≠ V → U ≠ W → V ≠ W → frontier U ∩ frontier V ∩ frontier W = ∅) ∧
    (∀ x, (∃ U ∈ FC lam n m, ∃ V ∈ FC lam n m, U ≠ V ∧ x ∈ frontier U ∧ x ∈ frontier V) ↔
      ∃ k, (Rhat lam n m)^[k] x ∈ ((↑) '' Crit lam n m : Set Sph)) ∧
    (frontier (Bas lam n m) ∩ frontier (Trap lam n m)).ncard = n + m ∧
    (∀ U ∈ FC lam n m, ∀ V ∈ FC lam n m, U ≠ V → ¬(U = Bas lam n m ∧ V = Trap lam n m) → ¬(U = Trap lam n m ∧ V = Bas lam n m) →
      (frontier U ∩ frontier V).Finite ∧ (frontier U ∩ frontier V).ncard ≤ max n m) := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  exact M.theoremC

/-- **Theorem D(a)** under (G) -/
theorem theoremD_a_G {mu : ℂ} {n' m' : ℕ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (h : HypG lam n m) (h' : HypG mu n' m') (f : Julia lam n m ≃ₜ Julia mu n' m') :
    (∀ x : Julia lam n m, (∃ z ∈ Crit lam n m, (x : Sph) = (z : Sph)) ↔ ∃ z ∈ Crit mu n' m', (f x : Sph) = (z : Sph)) ∧
      ((n = n' ∧ m = m') ∨ (n = m' ∧ m = n')) := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  obtain ⟨I', d', M'⟩ := model_G hmu hn' hm' hB hC hS h'
  exact theoremD_a_main hlam hmu hn hm hn' hm' I I' M.plane M'.plane f

/-- **Theorem D(b)** under (G), if the critical orbits of one of the two maps are finite -/
theorem theoremD_b_G {mu : ℂ} {n' m' : ℕ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (h : HypG lam n m) (h' : HypG mu n' m') (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite)
    (f : Julia lam n m ≃ₜ Julia mu n' m') : n = n' ∧ m = m' := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  obtain ⟨I', d', M'⟩ := model_G hmu hn' hm' hB hC hS h'
  exact theoremD_b_main hlam hmu hn hm hn' hm' I I' M.plane M'.plane hfin f

/-- **Corollary 7.7** under (G) -/
theorem corollary_7_7_G {mu : ℂ} {n' m' : ℕ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (h : HypG lam n m) (h' : HypG mu n' m') (hJ : Julia lam n m = Julia mu n' m') : (n = n' ∧ m = m') ∧ lam = mu := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  obtain ⟨I', d', M'⟩ := model_G hmu hn' hm' hB hC hS h'
  exact corollary_7_7_main hlam hmu hn hm hn' hm' I I' M.plane M'.plane hJ

/-- **Lemma 8.3(b)**: for real `λ > 0`, and for real `λ ≠ 0` with `n` odd, (G) fails. -/
theorem lemma_8_3_b_G {l : ℝ} (hl : l ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hsign : 0 < l ∨ Odd n) : ¬ HypG (l : ℂ) n m := by
  intro h
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G (by exact_mod_cast hl) hn hm hB hC hS h
  exact lemma_8_3_b hl hn hm hsign I.rays I.range_γ I.range_δ h.crit

end G

end Gasket
