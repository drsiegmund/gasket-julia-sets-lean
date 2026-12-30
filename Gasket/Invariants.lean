import Gasket.Coding
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Connected

/-!
# Section 6: cut pairs, Lemma 6.5, Theorem D(a)

The only input from plane topology is Proposition 6.2(b) for two points: `{x,y}` is a cut pair of `J` iff `x` and `y` lie on
two common Fatou boundaries.
-/

namespace Gasket

open Function Set Filter Topology

/-- `{x,y}` is a cut pair: `J ∖ {x,y}` is not connected. -/
def CutPair {J : Type*} [TopologicalSpace J] (x y : J) : Prop := ¬ IsPreconnected ({x, y}ᶜ : Set J)

theorem CutPair.map {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J'] (h : J ≃ₜ J') {x y : J}
    (hc : CutPair x y) : CutPair (h x) (h y) := by
  intro hp
  apply hc
  have := hp.image h.symm h.symm.continuous.continuousOn
  convert this using 1
  ext z
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h z, ⟨fun e => h1 (h.injective e), fun e => h2 (h.injective e)⟩, h.symm_apply_apply z⟩
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨fun e => h1 (by rw [← e, h.apply_symm_apply]), fun e => h2 (by rw [← e, h.apply_symm_apply])⟩

namespace GasketSystem

variable {J : Type*} {N n m : ℕ} {S : GasketSystem J N n m}

/-- Topological input of Section 6. -/
structure Plane [TopologicalSpace J] (S : GasketSystem J N n m) : Prop where
  hg : ∀ j, Continuous (S.g j)
  hR : Continuous S.R
  /-- Proposition 6.2(b) for two points (a consequence of the Jordan curve theorem) -/
  cut : ∀ x y, x ≠ y → (CutPair x y ↔ ∃ E E' : Comp N, E ≠ E' ∧ x ∈ S.bd E ∧ y ∈ S.bd E ∧ x ∈ S.bd E' ∧ y ∈ S.bd E')

section
variable [TopologicalSpace J] (H : S.Plane)
include H

theorem crit_cut {x y : J} (hx : x ∈ range S.c) (hy : y ∈ range S.c) (hne : x ≠ y) : CutPair x y := by
  rw [← S.contact] at hx hy
  exact (H.cut x y hne).2 ⟨none, some [], by simp, hx.1, hy.1, ⟨x, hx.2, rfl⟩, ⟨y, hy.2, rfl⟩⟩

/-- A set of at least three points any two of which form a cut pair lies on two common boundaries. -/
theorem cut_clique {P : Set J} (h3 : 3 ≤ P.ncard) (hP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → CutPair x y) :
    ∃ E E' : Comp N, E ≠ E' ∧ P ⊆ S.bd E ∩ S.bd E' := by
  have hfin : P.Finite := finite_of_ncard_pos (by omega)
  obtain ⟨x, hx⟩ : P.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ P, y ≠ x := by
    by_contra h
    push Not at h
    have : P ⊆ {x} := fun y hy => h y hy
    have := ncard_le_ncard this
    rw [ncard_singleton] at this; omega
  obtain ⟨E, E', hne, h1, h2, h3, h4⟩ := (H.cut x y hxy.symm).1 (hP x hx y hy hxy.symm)
  refine ⟨E, E', hne, fun z hz => ?_⟩
  by_cases hzx : z = x
  · subst hzx; exact ⟨h1, h3⟩
  obtain ⟨F, F', hneF, k1, k2, k3, k4⟩ := (H.cut x z (Ne.symm hzx)).1 (hP x hx z hz (Ne.symm hzx))
  -- `x` lies on at most two boundaries
  have hF : F = E ∨ F = E' := by
    by_contra h; push Not at h; exact S.no_three hne (Ne.symm h.1) (Ne.symm h.2) h1 h3 k1
  have hF' : F' = E ∨ F' = E' := by
    by_contra h; push Not at h; exact S.no_three hne (Ne.symm h.1) (Ne.symm h.2) h1 h3 k3
  rcases hF with rfl | rfl <;> rcases hF' with rfl | rfl
  · exact absurd rfl hneF
  · exact ⟨k2, k4⟩
  · exact ⟨k4, k2⟩
  · exact absurd rfl hneF

theorem cut_clique_card {P : Set J} (h3 : 3 ≤ P.ncard) (hP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → CutPair x y) :
    P.ncard ≤ N ∧ (P.ncard = N → P = range S.c) := by
  obtain ⟨E, E', hne, hsub⟩ := cut_clique H h3 hP
  have hBT : S.bd none ∩ S.bd (some []) = range S.c := by
    rw [← S.contact]; change S.β ∩ (S.G [] '' S.τ) = _
    congr 1; ext x; simp
  have hmax := S.max_lt_N
  by_cases h1 : E = none ∧ E' = some []
  · rw [h1.1, h1.2, hBT] at hsub
    refine ⟨S.ncard_crit ▸ ncard_le_ncard hsub S.crit_finite, fun h => ?_⟩
    exact eq_of_subset_of_ncard_le hsub (by rw [S.ncard_crit, h]) S.crit_finite
  by_cases h2 : E = some [] ∧ E' = none
  · rw [h2.1, h2.2, inter_comm, hBT] at hsub
    refine ⟨S.ncard_crit ▸ ncard_le_ncard hsub S.crit_finite, fun h => ?_⟩
    exact eq_of_subset_of_ncard_le hsub (by rw [S.ncard_crit, h]) S.crit_finite
  have hle := S.cn_le hne h1 h2
  have hfin : (S.bd E ∩ S.bd E').Finite := by
    rcases Nat.lt_trichotomy (dep E) (dep E') with h | h | h
    · cases E' with
      | none => simp [dep] at h
      | some w => exact (S.K_finite w).subset (S.contacts_corners (Nat.lt_succ_iff.mp h))
    · rw [S.contacts_equal hne h]; exact finite_empty
    · cases E with
      | none => simp [dep] at h
      | some w =>
        rw [inter_comm]; exact (S.K_finite w).subset (S.contacts_corners (Nat.lt_succ_iff.mp h))
  have := ncard_le_ncard hsub hfin
  unfold cn at hle
  exact ⟨by omega, by omega⟩

omit H [TopologicalSpace J] in
theorem v_ne (l : ZMod N) : S.v l ≠ S.v (l + 1) := by
  intro h
  have h1 := g_v (S := S) (c_mem_right l)
  have h2 := g_v (S := S) (c_mem_left l)
  rw [h, h2] at h1
  have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
  have := S.c_inj h1; simp at this

omit H [TopologicalSpace J] in
theorem X_eq (l : ZMod N) : S.X l = S.g l '' {S.v l, S.v (l + 1)}ᶜ := by
  have h1 := g_v (S := S) (c_mem_right l)
  have h2 := g_v (S := S) (c_mem_left l)
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, h⟩
    refine ⟨y, ?_, rfl⟩
    rintro (rfl | h')
    · exact h (Or.inl h1)
    · rw [mem_singleton_iff] at h'; subst h'; exact h (Or.inr h2)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    rintro (h | h)
    · rw [← h1] at h; exact hy (Or.inl (S.g_injective l h))
    · rw [mem_singleton_iff, ← h2] at h; exact hy (Or.inr (S.g_injective l h))

/-- **Lemma 6.4**: `X_l` is connected. -/
theorem X_preconnected (l : ZMod N) : IsPreconnected (S.X l) := by
  rw [X_eq]
  refine IsPreconnected.image ?_ _ (H.hg l).continuousOn
  by_contra h
  obtain ⟨E, E', hne, h1, _, h3, _⟩ := (H.cut _ _ (v_ne l)).1 h
  obtain ⟨k, hk⟩ := (S.double_point_iff _).1 ⟨E, E', hne, h1, h3⟩
  exact v_orbit _ _ hk

omit H [TopologicalSpace J] in
theorem X_nonempty (l : ZMod N) : (S.X l).Nonempty := by
  rw [X_eq]
  refine ⟨_, S.c 0, ?_, rfl⟩
  rintro (h | h)
  · exact v_orbit (S := S) l 0 ⟨0, h⟩
  · exact v_orbit (S := S) (l + 1) 0 ⟨0, h⟩

omit H in
theorem X_closure [T1Space J] [PreconnectedSpace J] [CompactSpace J] [T2Space J] (hg : ∀ j, Continuous (S.g j))
    (l : ZMod N) : closure (S.X l) = range (S.g l) := by
  have : Nontrivial J := ⟨⟨S.v 0, S.v (0 + 1), v_ne 0⟩⟩
  have : ConnectedSpace J := { toNonempty := ⟨S.c 0⟩ }
  have hd : Dense ({S.v l, S.v (l + 1)}ᶜ : Set J) := by
    have := (dense_univ (X := J)).sdiff_finite (t := {S.v l, S.v (l + 1)}) (by simp)
    rwa [← compl_eq_univ_sdiff] at this
  rw [X_eq, (hg l).isClosedMap.closure_image_eq_of_continuous (hg l), hd.closure_eq, image_univ]

omit H [TopologicalSpace J] in
theorem mem_X_unique {x : J} {i j} (hi : x ∈ S.X i) (hj : x ∈ S.X j) : i = j := by
  by_contra hne
  have : x ∈ range (S.g i) ∩ range (S.g j) := ⟨hi.1, hj.1⟩
  rw [S.inter i j hne] at this
  exact hi.2 this.1

omit H [TopologicalSpace J] in
theorem exists_X {x : J} (hx : x ∉ range S.c) : ∃ j, x ∈ S.X j := by
  obtain ⟨j, hj⟩ := S.cover x
  refine ⟨j, ⟨_, hj⟩, ?_⟩
  rintro (h | h)
  · exact hx ⟨_, h.symm⟩
  · exact hx ⟨_, (mem_singleton_iff.1 h).symm⟩

omit H in
/-- A connected set which avoids `Crit` lies in one `X_j`; only the continuity of the `g_j` is used. -/
theorem subset_X_of [CompactSpace J] [T2Space J] (hg : ∀ j, Continuous (S.g j)) {A : Set J} (hA : IsPreconnected A) (hc : ∀ x ∈ A, x ∉ range S.c)
    {x : J} {j} (hx : x ∈ A) (hxj : x ∈ S.X j) : A ⊆ S.X j := by
  have := S.neZero
  have hcl : ∀ i, IsClosed (range (S.g i)) := fun i => (isCompact_range (hg i)).isClosed
  have hV : IsClosed (⋃ i ∈ {i : ZMod N | i ≠ j}, range (S.g i)) :=
    (Set.toFinite _).isClosed_biUnion fun i _ => hcl i
  have := (isPreconnected_iff_subset_of_disjoint_closed.1 hA) (range (S.g j)) _ (hcl j) hV ?_ ?_
  · rcases this with h | h
    · intro y hy
      obtain ⟨i, hi⟩ := exists_X (hc y hy)
      by_cases hij : i = j
      · subst hij; exact hi
      · exact absurd (S.inter_crit hij hi.1 (h hy)) (hc y hy)
    · exfalso
      have h1 := h hx
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at h1
      obtain ⟨i, hij, hi⟩ := h1
      exact hc x hx (S.inter_crit hij hi hxj.1)
  · intro y _
    obtain ⟨i, hi⟩ := S.cover y
    by_cases hij : i = j
    · subst hij; exact Or.inl ⟨_, hi⟩
    · exact Or.inr (by simp only [mem_iUnion, mem_ofPred_eq, exists_prop]; exact ⟨i, hij, _, hi⟩)
  · rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hy, h1, h2⟩
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at h2
    obtain ⟨i, hij, hi⟩ := h2
    exact hc y hy (S.inter_crit hij hi h1)

/-- A connected set which avoids `Crit` lies in one `X_j`. -/
theorem subset_X [CompactSpace J] [T2Space J] {A : Set J} (hA : IsPreconnected A) (hc : ∀ x ∈ A, x ∉ range S.c)
    {x : J} {j} (hx : x ∈ A) (hxj : x ∈ S.X j) : A ⊆ S.X j := subset_X_of H.hg hA hc hx hxj

end

/-- A map of `ℤ/N` which moves neighbours to neighbours and is injective is of the form `l ↦ ±l + r`. -/
theorem dihedral (S : GasketSystem J N n m) {f : ZMod N → ZMod N} (hf : Injective f)
    (hadj : ∀ l, f (l + 1) = f l + 1 ∨ f l = f (l + 1) + 1) : ∃ σ : Aut N, ∀ l, f l = act σ l := by
  have := S.neZero
  have h2 := two_ne (S := S)
  have hne : ∀ l : ZMod N, l + 1 + 1 ≠ l := fun l h => h2 (by rw [add_assoc] at h; exact left_eq_add.1 h.symm)
  rcases hadj 0 with h0 | h0
  · refine ⟨(true, f 0), ?_⟩
    have key : ∀ k : ℕ, f (k : ZMod N) = k + f 0 ∧ f ((k : ZMod N) + 1) = k + 1 + f 0 := by
      intro k
      induction k with
      | zero => constructor
                · simp
                · rw [Nat.cast_zero, h0]; ring
      | succ k ih =>
        refine ⟨by push_cast; exact ih.2, ?_⟩
        push_cast
        rcases hadj ((k : ZMod N) + 1) with h | h
        · rw [h, ih.2]; ring
        · exfalso
          have : f ((k : ZMod N) + 1 + 1) = f k := by
            rw [ih.1]; rw [ih.2] at h; linear_combination -h
          exact hne _ (hf this)
    intro l
    have := (key l.val).1
    rw [ZMod.natCast_zmod_val] at this
    rw [this]; simp [act]
  · refine ⟨(false, f 0), ?_⟩
    have key : ∀ k : ℕ, f (k : ZMod N) = -k + f 0 ∧ f ((k : ZMod N) + 1) = -(k + 1) + f 0 := by
      intro k
      induction k with
      | zero => constructor
                · simp
                · rw [Nat.cast_zero]; linear_combination -h0
      | succ k ih =>
        refine ⟨by push_cast; exact ih.2, ?_⟩
        push_cast
        rcases hadj ((k : ZMod N) + 1) with h | h
        · exfalso
          have : f ((k : ZMod N) + 1 + 1) = f k := by
            rw [ih.1]; rw [ih.2] at h; linear_combination h
          exact hne _ (hf this)
        · rw [ih.2] at h; linear_combination -h
    intro l
    have := (key l.val).1
    rw [ZMod.natCast_zmod_val] at this
    rw [this]; simp [act]

end GasketSystem

open GasketSystem

variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

theorem crit_invariant_aux {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J'] {N n m N' n' m' : ℕ}
    {S : GasketSystem J N n m} {S' : GasketSystem J' N' n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') :
    N ≤ N' ∧ (N = N' → h '' range S.c = range S'.c) := by
  have hcard : (h '' range S.c).ncard = N := by rw [ncard_image_of_injective _ h.injective, S.ncard_crit]
  have := cut_clique_card H' (P := h '' range S.c) (by rw [hcard]; exact S.N_ge) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact (crit_cut H hx hy (fun e => hne (by rw [e]))).map h)
  rw [hcard] at this; exact this

/-- `N` is a topological invariant and `h(Crit) = Crit'` (first part of Theorem D(a)). -/
theorem crit_invariant {N n m N' n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N' n' m'}
    (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') : N = N' ∧ h '' range S.c = range S'.c := by
  have h1 := crit_invariant_aux H H' h
  have h2 := crit_invariant_aux H' H h.symm
  have hN : N = N' := le_antisymm h1.1 h2.1
  exact ⟨hN, h1.2 hN⟩

/-- **Lemma 6.5**, the case of the empty word: a homeomorphism `J → J'` permutes the pieces of level one by an
automorphism of the cyclic graph. This is the hypothesis `hcan` of `theoremE_forward`. -/
theorem pieces_canonical {N n m n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'}
    (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') :
    ∃ σ : Aut N, ∀ l, h '' range (S.g l) = range (S'.g (act σ l)) := by
  have hC := (crit_invariant H H' h).2
  have hC' := (crit_invariant H' H h.symm).2
  have fwd : ∀ l, ∃ j, h '' S.X l ⊆ S'.X j := by
    intro l
    obtain ⟨x, hx⟩ := X_nonempty (S := S) l
    have hav : ∀ y ∈ h '' S.X l, y ∉ range S'.c := by
      rintro _ ⟨y, hy, rfl⟩ hyc
      rw [← hC] at hyc
      obtain ⟨z, ⟨i, rfl⟩, hz⟩ := hyc
      have hzy := h.injective hz
      have h1 : S.X l ⊆ {y | y ∉ range S.c} := by
        rw [X_eq]
        rintro _ ⟨u, hu, rfl⟩ ⟨a, ha⟩
        have hmem : S.c a ∈ range (S.g l) := ⟨u, ha.symm⟩
        have : u = S.v a := by rw [v, ha, S.R_g]
        by_cases hal : a = l
        · subst hal; exact hu (Or.inl this)
        · rcases common_point (S := S) hal (c_mem_right a) hmem with ⟨_, e⟩ | ⟨e, _⟩
          · exact hal (S.c_inj e)
          · subst e; exact hu (Or.inr this)
      exact h1 hy ⟨i, hzy⟩
    obtain ⟨j, hj⟩ := exists_X (hav _ ⟨x, hx, rfl⟩)
    exact ⟨j, subset_X H' ((X_preconnected H l).image h h.continuous.continuousOn) hav ⟨x, hx, rfl⟩ hj⟩
  have bwd : ∀ j, ∃ l, h.symm '' S'.X j ⊆ S.X l := by
    intro l
    obtain ⟨x, hx⟩ := X_nonempty (S := S') l
    have hav : ∀ y ∈ h.symm '' S'.X l, y ∉ range S.c := by
      rintro _ ⟨y, hy, rfl⟩ hyc
      rw [← hC'] at hyc
      obtain ⟨z, ⟨i, rfl⟩, hz⟩ := hyc
      have hzy := h.symm.injective hz
      have h1 : S'.X l ⊆ {y | y ∉ range S'.c} := by
        rw [X_eq]
        rintro _ ⟨u, hu, rfl⟩ ⟨a, ha⟩
        have hmem : S'.c a ∈ range (S'.g l) := ⟨u, ha.symm⟩
        have : u = S'.v a := by rw [v, ha, S'.R_g]
        by_cases hal : a = l
        · subst hal; exact hu (Or.inl this)
        · rcases common_point (S := S') hal (c_mem_right a) hmem with ⟨_, e⟩ | ⟨e, _⟩
          · exact hal (S'.c_inj e)
          · subst e; exact hu (Or.inr this)
      exact h1 hy ⟨i, hzy⟩
    obtain ⟨j, hj⟩ := exists_X (hav _ ⟨x, hx, rfl⟩)
    exact ⟨j, subset_X H ((X_preconnected H' l).image h.symm h.symm.continuous.continuousOn) hav ⟨x, hx, rfl⟩ hj⟩
  choose f hf using fwd
  have heq : ∀ l, h '' S.X l = S'.X (f l) := by
    intro l
    refine (hf l).antisymm fun y hy => ?_
    obtain ⟨l', hl'⟩ := bwd (f l)
    obtain ⟨x, hx⟩ := X_nonempty (S := S) l
    have h1 : x ∈ S.X l' := hl' ⟨h x, hf l ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩
    have := mem_X_unique hx h1
    subst this
    exact ⟨h.symm y, hl' ⟨y, hy, rfl⟩, h.apply_symm_apply y⟩
  have hpiece : ∀ l, h '' range (S.g l) = range (S'.g (f l)) := by
    intro l
    rw [← X_closure H.hg, ← X_closure H'.hg, h.image_closure, heq]
  have hfinj : Injective f := by
    intro a b hab
    have : h '' S.X a = h '' S.X b := by rw [heq, heq, hab]
    have := h.injective.image_injective this
    obtain ⟨x, hx⟩ := X_nonempty (S := S) a
    exact mem_X_unique hx (this ▸ hx)
  obtain ⟨σ, hσ⟩ := dihedral S hfinj (by
    intro l
    have hne : f l ≠ f (l + 1) := by
      have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
      intro h; have := hfinj h; simp at this
    have h1 : h (S.c (l + 1)) ∈ range (S'.g (f l)) := by rw [← hpiece]; exact ⟨_, c_mem_left l, rfl⟩
    have h2 : h (S.c (l + 1)) ∈ range (S'.g (f (l + 1))) := by rw [← hpiece]; exact ⟨_, c_mem_right _, rfl⟩
    rcases common_point hne h1 h2 with ⟨e, _⟩ | ⟨e, _⟩
    · exact Or.inl e
    · exact Or.inr e)
  exact ⟨σ, fun l => by rw [hpiece, hσ]⟩

/-- **Theorem E** in the form of the article: for two maps with the same `N`, a homeomorphism `J → J'` satisfying `F`
exists iff `F` belongs to a consistent family. -/
theorem theoremE {J J' : Type*} [TopologicalSpace J] [T2Space J] [CompactSpace J] [PreconnectedSpace J]
    [TopologicalSpace J'] [T2Space J'] [CompactSpace J']
    [PreconnectedSpace J'] {N n m n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'}
    (H : S.Plane) (H' : S'.Plane) (hS : Shrinks S) (hS' : Shrinks S')
    {F : Set (J × J')} (hFP : F ⊆ S.PC ×ˢ S'.PC) :
    (∃ h : J ≃ₜ J', ∀ p ∈ F, h p.1 = p.2) ↔ ∃ 𝒢, Consistent S S' 𝒢 ∧ F ∈ 𝒢 := by
  constructor
  · rintro ⟨h, hF⟩
    exact theoremE_forward H.hg H.hR H'.hg H'.hR (pieces_canonical H H') hFP h hF
  · rintro ⟨𝒢, h𝒢, hF⟩
    exact theoremE_backward hS hS' h𝒢 hF

/-- (6.1): `v_j ∈ X_l ⇒ v_{j+1} ∈ X_{l+n}`. -/
def Shift {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m) : Prop :=
  ∀ j l, S.v j ∈ range (S.g l) → S.v (j + 1) ∈ range (S.g (l + n))

/-- (6.1) follows from the rotation `ρ` of `J` with `R ∘ ρ = ρⁿ ∘ R`, `ρ(c_j) = c_{j+1}`, `ρ(J_l) ⊆ J_{l+1}`. -/
theorem shift_of_rotation {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m) (ρ : J → J)
    (h1 : ∀ x, S.R (ρ x) = ρ^[n] (S.R x)) (h2 : ∀ j, ρ (S.c j) = S.c (j + 1))
    (h3 : ∀ l x, x ∈ range (S.g l) → ρ x ∈ range (S.g (l + 1))) : Shift S := by
  intro j l h
  have e : S.v (j + 1) = ρ^[n] (S.v j) := by rw [v, ← h2, h1]; rfl
  have : ∀ k : ℕ, ρ^[k] (S.v j) ∈ range (S.g (l + k)) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih => rw [iterate_succ_apply']; push_cast; rw [← add_assoc]; exact h3 _ _ ih
  rw [e]; exact this n

/-- **Theorem D(a)**: a homeomorphism `J → J'` maps `Crit` onto `Crit'`, and `{n,m} = {n',m'}`. -/
theorem theoremD_a {N n m N' n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N' n' m'}
    (H : S.Plane) (H' : S'.Plane) (hsh : Shift S) (hsh' : Shift S') (h : J ≃ₜ J') :
    h '' range S.c = range S'.c ∧ ((n = n' ∧ m = m') ∨ (n = m' ∧ m = n')) := by
  obtain ⟨rfl, hC⟩ := crit_invariant H H' h
  refine ⟨hC, ?_⟩
  obtain ⟨σ, hσ⟩ := pieces_canonical H H' h
  obtain ⟨h₀, hv0, hv1⟩ := restrict_homeo H.hg H.hR H'.hg H'.hR h hσ 0
  obtain ⟨σ₀, hσ₀⟩ := pieces_canonical H H' h₀
  obtain ⟨a, ha⟩ := S.cover (S.v 0)
  have ha0 : S.v 0 ∈ range (S.g a) := ⟨_, ha⟩
  have ha1 := hsh 0 a ha0
  have hb0 : S'.v (cor σ 0) ∈ range (S'.g (act σ₀ a)) := by rw [← hv1.1, ← hσ₀]; exact ⟨_, ha0, rfl⟩
  have hb1 : S'.v (cor σ (0 + 1)) ∈ range (S'.g (act σ₀ (a + n))) := by rw [← hv1.2, ← hσ₀]; exact ⟨_, ha1, rfl⟩
  have uniq : ∀ j i i', S'.v j ∈ range (S'.g i) → S'.v j ∈ range (S'.g i') → i = i' := by
    intro j i i' h1 h2
    by_contra hne
    exact v_orbit (S := S') j 0 (S'.inter_crit hne h1 h2)
  -- the two critical values are `n'` steps apart in `J'`
  have hstep : act σ₀ (a + n) = act σ₀ a + n' ∨ act σ₀ a = act σ₀ (a + n) + n' := by
    rcases σ with ⟨_ | _, r⟩
    · right
      have e : cor (false, r) 0 = cor (false, r) (0 + 1) + 1 := by simp [cor, act]
      rw [e] at hb0
      exact uniq _ _ _ hb0 (hsh' _ _ hb1)
    · left
      have e : cor (true, r) (0 + 1) = cor (true, r) 0 + 1 := by simp [cor, act]; ring
      rw [e] at hb1
      exact uniq _ _ _ hb1 (hsh' _ _ hb0)
  have hcast : (n : ZMod N) = n' ∨ ((n + n' : ℕ) : ZMod N) = 0 := by
    push_cast
    rcases σ₀ with ⟨_ | _, r⟩ <;> simp only [act, if_true, if_false, Bool.false_eq_true] at hstep
    · rcases hstep with h | h
      · right; linear_combination -h
      · left; linear_combination h
    · rcases hstep with h | h
      · left; linear_combination h
      · right; linear_combination -h
  have e1 := S.hN; have e2 := S'.hN; have := S.hm; have := S'.hm; have := S.hn; have := S'.hn
  rcases hcast with h | h
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    left; omega
  · rw [ZMod.natCast_eq_zero_iff] at h
    obtain ⟨q, hq⟩ := h
    have : q = 1 := by
      have h1 : q ≠ 0 := by rintro rfl; omega
      have h2 : q < 2 := by
        by_contra h; push Not at h
        have := Nat.mul_le_mul_left N h; omega
      omega
    subst this
    right; omega

end Gasket
