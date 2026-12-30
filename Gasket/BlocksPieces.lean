import Gasket.CutTwo
import Gasket.MainDetermined
import Gasket.Blocks

/-!
# Pieces and invariants in blocks (Lemmas 6.4, 6.5, Proposition 6.2 for two points, Theorem D, Corollary 7.7)

`lemma_6_5_block1` and `lemma_6_5_block3` are Blocks 1 and 3 in the proof of Lemma 6.5 (Blocks 2 and 4 are in `BlocksMore.lean`), `theoremD_c_block1` and `theoremD_c_block2` those of
Theorem D(c). `S.bd E` is the boundary of the component `E` (`none` is `B`, `some w` is `U_w`),
`range (S.G w)` is the piece `J_w`, `S.K w` the set of corners of `U_w`, and `CutPair x y` says that `J` without `x`, `y` is not connected.
`Con Q a b` says that `a` and `b` lie in one connected subset of `Q`.
-/

namespace Gasket.BlocksPieces

open Function Set Filter Topology GasketSystem

/-! ### What two points can do -/

section angle
variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m) [TopologicalSpace J] [T2Space J] [CompactSpace J]

omit [NeZero N] in
/-- **Attaching the curves** -/
theorem attach_curves (S : GasketSystem J N n m) (hden : ∀ x : J, x ∈ closure (⋃ k, {y | S.R^[k] y ∈ S.β})) {P : Set J} (hP : P.Finite) (h2 : P.ncard ≤ 2)
    (h : ∀ E : Comp N, ∀ a ∈ S.bd E \ P, ∀ b ∈ S.bd E \ P, Con Pᶜ a b) : IsPreconnected Pᶜ :=
  S.compl_preconnected hden hP h2 h

/-- **One point does not cut**: neither `J` nor any piece `J_w` is cut by one point -/
theorem one_point_no_cut (hγ : Continuous A.γ) (hδ : Continuous A.δ) (hg : ∀ j, Continuous (A.g j))
    (hden : ∀ x : J, x ∈ closure (⋃ k, {y | A.toSystem.R^[k] y ∈ A.toSystem.β})) (x : J) :
    IsPreconnected ({x}ᶜ : Set J) ∧ ∀ w, IsPreconnected (range (A.toSystem.G w) \ {x}) :=
  ⟨A.no_cut_point hγ hδ hg hden x, fun w => A.cell_minus hγ hδ hg hden w x⟩

omit [TopologicalSpace J] [T2Space J] [CompactSpace J] in
/-- **Pieces separate the points of a curve** -/
theorem pieces_separate {E : Comp N} {x y : J} (hx : x ∈ A.toSystem.bd E) (hy : y ∈ A.toSystem.bd E) (hxy : x ≠ y) :
    ∃ r, ∀ w : List (ZMod N), w.length = r → ¬ (x ∈ range (A.toSystem.G w) ∧ y ∈ range (A.toSystem.G w)) :=
  A.separate hx hy hxy

/-- **A common point of two pieces**: a point `x` of two different pieces of one level lies on the boundaries of exactly two components, and
each of the two boundaries contains further points of both pieces. -/
theorem two_components (hg : ∀ j, Continuous (A.g j)) (hR : Continuous A.R) (hγ : Continuous A.γ) (hδ : Continuous A.δ) {v v' : List (ZMod N)}
    (hl : v.length = v'.length) (hne : v ≠ v') {x : J} (hx : x ∈ range (A.toSystem.G v)) (hx' : x ∈ range (A.toSystem.G v')) :
    ∃ E E' : Comp N, E ≠ E' ∧ (∀ F, x ∈ A.toSystem.bd F ↔ F = E ∨ F = E') ∧ ∀ F, x ∈ A.toSystem.bd F →
      (∃ p ∈ A.toSystem.bd F, p ≠ x ∧ p ∈ range (A.toSystem.G v)) ∧ ∃ p ∈ A.toSystem.bd F, p ≠ x ∧ p ∈ range (A.toSystem.G v') := by
  obtain ⟨v₀, j, j', u, u', rfl, rfl, hc⟩ := A.toSystem.cell_split hl hne hx hx'
  obtain ⟨E₁, E₂, h12, h1, h2⟩ := (A.toSystem.double_point_iff x).2 ⟨_, hc⟩
  refine ⟨E₁, E₂, h12, fun F => ⟨fun h => ?_, by rintro (rfl | rfl) <;> assumption⟩, fun F hF =>
    ⟨A.contact_enters hg hR hγ hδ hx hc hF, A.contact_enters hg hR hγ hδ hx' hc hF⟩⟩
  by_contra hcon; push Not at hcon
  exact A.toSystem.no_three h12 (Ne.symm hcon.1) (Ne.symm hcon.2) h1 h2 h

/-- **The other points of a boundary curve**: if `x ≠ y` lie on `∂E` and on no second common boundary, then all other points of `∂E` lie in one connected subset of
`J` without `x`, `y`. -/
theorem pass_by (hg : ∀ j, Continuous (A.g j)) (hR : Continuous A.R) (hγ : Continuous A.γ) (hδ : Continuous A.δ)
    (hden : ∀ x : J, x ∈ closure (⋃ k, {y | A.toSystem.R^[k] y ∈ A.toSystem.β})) {x y : J} (hxy : x ≠ y) {E : Comp N}
    (hxE : x ∈ A.toSystem.bd E) (hyE : y ∈ A.toSystem.bd E) (hno' : ∀ E' : Comp N, E' ≠ E → x ∈ A.toSystem.bd E' → y ∉ A.toSystem.bd E') :
    ∀ a ∈ A.toSystem.bd E \ {x, y}, ∀ b ∈ A.toSystem.bd E \ {x, y}, Con ({x, y}ᶜ : Set J) a b := by
  intro a ha b hb
  obtain ⟨e, he, hi, hr⟩ := A.param hγ hδ hg E
  obtain ⟨r, hsep⟩ := A.separate hxE hyE hxy
  have hcell : ∀ v : List (ZMod N), v.length = r → x ∈ range (A.toSystem.G v) → ∀ p ∈ range (A.toSystem.G v) \ {x},
      ∀ q ∈ range (A.toSystem.G v) \ {x}, Con ({x, y}ᶜ : Set J) p q := fun v hv hx p hp q hq =>
    ⟨_, fun t ht h => h.elim ht.2 fun h => hsep v hv ⟨hx, h ▸ ht.1⟩, A.cell_minus hγ hδ hg hden v x, hp, hq⟩
  -- all cells at `x` are joined without `x` and `y`
  have hall : ∀ v v' : List (ZMod N), v.length = r → v'.length = r → x ∈ range (A.toSystem.G v) → x ∈ range (A.toSystem.G v') →
      ∀ p ∈ range (A.toSystem.G v) \ {x}, ∀ q ∈ range (A.toSystem.G v') \ {x}, Con ({x, y}ᶜ : Set J) p q := by
    intro v v' hv hv' hx hx' p hp q hq
    by_cases hvv : v = v'
    · subst hvv; exact hcell v hv hx p hp q hq
    obtain ⟨v₀, j, j', u, u', rfl, rfl, hc⟩ := A.toSystem.cell_split (hv.trans hv'.symm) hvv hx hx'
    obtain ⟨E', hE', hxE'⟩ : ∃ E' : Comp N, E' ≠ E ∧ x ∈ A.toSystem.bd E' := by
      obtain ⟨E₁, E₂, h12, h1, h2⟩ := (A.toSystem.double_point_iff x).2 ⟨_, hc⟩
      by_cases h : E₁ = E
      · exact ⟨E₂, fun h' => h12 (h.trans h'.symm), h2⟩
      · exact ⟨E₁, h, h1⟩
    have hyE' := hno' E' hE' hxE'
    obtain ⟨p₁, h1, h2, h3⟩ := A.contact_enters hg hR hγ hδ hx hc hxE'
    obtain ⟨p₂, h1', h2', h3'⟩ := A.contact_enters hg hR hγ hδ hx' hc hxE'
    obtain ⟨e', he', hi', hr'⟩ := A.param hγ hδ hg E'
    have hmid : Con ({x, y}ᶜ : Set J) p₁ p₂ := ⟨A.toSystem.bd E' \ {x}, fun t ht h => h.elim ht.2 fun h => hyE' (h ▸ ht.1),
      hr' ▸ AngleData.circle_minus he' hi' x, ⟨h1, h2⟩, ⟨h1', h2'⟩⟩
    exact ((hcell _ hv hx p hp p₁ ⟨h3, h2⟩).trans hmid).trans (hcell _ hv' hx' p₂ ⟨h3', h2'⟩ q hq)
  -- the two arcs of the curve
  obtain ⟨a₀, ha₀⟩ : x ∈ range e := hr ▸ hxE
  obtain ⟨b₀, hb₀⟩ : y ∈ range e := hr ▸ hyE
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a₀
  obtain ⟨β', hβ, rfl⟩ : ∃ s ∈ Ico α (α + 1), (s : UnitAddCircle) = b₀ := by
    have := (AddCircle.coe_image_Ico_eq (1 : ℝ) α).symm ▸ mem_univ b₀; exact this
  have ha₀ : e (α : UnitAddCircle) = x := ha₀
  have hαβ : α < β' := lt_of_le_of_ne hβ.1 fun h => hxy (by rw [← ha₀, ← hb₀, h])
  have hec : Continuous fun s : ℝ => e (s : UnitAddCircle) := he.comp (AddCircle.continuous_mk' 1)
  have hinj : ∀ s t : ℝ, |s - t| < 1 → e (s : UnitAddCircle) = e (t : UnitAddCircle) → s = t := fun s t h h' => by
    have h1 : ((s - t : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hi h', sub_self]
    rw [abs_lt] at h
    exact sub_eq_zero.1 (coe_small h1 h.1 h.2)
  have hyβ : e ((β' - 1 : ℝ) : UnitAddCircle) = y := by
    rw [← hb₀]; congr 1; rw [AddCircle.coe_sub, sub_eq_self]; have := coe_int 1; exact_mod_cast this
  have hA₁ : ∀ s ∈ Ioo α β', ∀ t ∈ Ioo α β', Con ({x, y}ᶜ : Set J) (e (s : UnitAddCircle)) (e (t : UnitAddCircle)) := fun s hs t ht =>
    ⟨_, by
      rintro _ ⟨u, hu, rfl⟩ (h | h)
      · exact hu.1.ne' (hinj u α (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hβ.2]) (h.trans ha₀.symm))
      · exact hu.2.ne (hinj u β' (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hβ.2]) (Eq.trans h hb₀.symm)),
      isPreconnected_Ioo.image (fun s : ℝ => e (s : UnitAddCircle)) hec.continuousOn, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
  have hA₂ : ∀ s ∈ Ioo (β' - 1) α, ∀ t ∈ Ioo (β' - 1) α, Con ({x, y}ᶜ : Set J) (e (s : UnitAddCircle)) (e (t : UnitAddCircle)) := fun s hs t ht =>
    ⟨_, by
      rintro _ ⟨u, hu, rfl⟩ (h | h)
      · exact hu.2.ne (hinj u α (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hβ.1]) (h.trans ha₀.symm))
      · exact hu.1.ne' (hinj u (β' - 1) (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hβ.1]) (Eq.trans h hyβ.symm)),
      isPreconnected_Ioo.image (fun s : ℝ => e (s : UnitAddCircle)) hec.continuousOn, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
  have hnear : ∀ᶠ s : ℝ in 𝓝 α, ∀ v : List (ZMod N), v.length = r → e (s : UnitAddCircle) ∈ range (A.toSystem.G v) → x ∈ range (A.toSystem.G v) :=
    hec.continuousAt (by change _ ∈ 𝓝 (e (α : UnitAddCircle)); rw [ha₀]; exact A.toSystem.near_cell hg r x)
  obtain ⟨s₁, hs₁, hn₁⟩ : ∃ s : ℝ, s ∈ Ioo α β' ∧ ∀ v : List (ZMod N), v.length = r → e (s : UnitAddCircle) ∈ range (A.toSystem.G v) → x ∈ range (A.toSystem.G v) := by
    obtain ⟨s, h1, h2⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hαβ)).exists
    exact ⟨s, h2, h1⟩
  obtain ⟨s₂, hs₂, hn₂⟩ : ∃ s : ℝ, s ∈ Ioo (β' - 1) α ∧ ∀ v : List (ZMod N), v.length = r → e (s : UnitAddCircle) ∈ range (A.toSystem.G v) → x ∈ range (A.toSystem.G v) := by
    obtain ⟨s, h1, h2⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (by linarith [hβ.2] : β' - 1 < α))).exists
    exact ⟨s, h2, h1⟩
  have hmid : Con ({x, y}ᶜ : Set J) (e (s₁ : UnitAddCircle)) (e (s₂ : UnitAddCircle)) := by
    obtain ⟨v₁, hv₁, h1⟩ := A.toSystem.G_cover r (e (s₁ : UnitAddCircle))
    obtain ⟨v₂, hv₂, h2⟩ := A.toSystem.G_cover r (e (s₂ : UnitAddCircle))
    exact hall v₁ v₂ hv₁ hv₂ (hn₁ v₁ hv₁ ⟨_, h1⟩) (hn₂ v₂ hv₂ ⟨_, h2⟩) _ ⟨⟨_, h1⟩, fun h => (hA₁ s₁ hs₁ s₁ hs₁).left (Or.inl h)⟩
      _ ⟨⟨_, h2⟩, fun h => (hA₂ s₂ hs₂ s₂ hs₂).left (Or.inl h)⟩
  have hbase : ∀ p ∈ A.toSystem.bd E \ {x, y}, Con ({x, y}ᶜ : Set J) (e (s₁ : UnitAddCircle)) p := by
    rintro p ⟨hp, hpP⟩
    rw [← hr] at hp
    obtain ⟨t, rfl⟩ := hp
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (β' - 1) (β' - 1 + 1), (s : UnitAddCircle) = t := by
      have := (AddCircle.coe_image_Ico_eq (1 : ℝ) (β' - 1)).symm ▸ mem_univ t; exact this
    rcases lt_trichotomy s α with h | h | h
    · refine hmid.trans (hA₂ s₂ hs₂ s ⟨lt_of_le_of_ne hs.1 fun h' => hpP (Or.inr ?_), h⟩)
      rw [← h']; exact hyβ
    · exact absurd (Or.inl (by rw [h]; exact ha₀)) hpP
    · exact hA₁ s₁ hs₁ s ⟨h, by linarith [hs.2]⟩
  exact (hbase a ha).symm.trans (hbase b hb)

/-- **Cut pairs** (Proposition 6.2(b)), "only if", from `attach_curves`, `one_point_no_cut`, `pass_by` -/
theorem cut_pairs_only_if (hg : ∀ j, Continuous (A.g j)) (hR : Continuous A.R) (hγ : Continuous A.γ) (hδ : Continuous A.δ)
    (hden : ∀ x : J, x ∈ closure (⋃ k, {y | A.toSystem.R^[k] y ∈ A.toSystem.β})) {x y : J} (hxy : x ≠ y) (hcut : CutPair x y) :
    ∃ E E' : Comp N, E ≠ E' ∧ x ∈ A.toSystem.bd E ∧ y ∈ A.toSystem.bd E ∧ x ∈ A.toSystem.bd E' ∧ y ∈ A.toSystem.bd E' := by
  by_contra hcon
  refine hcut (attach_curves A.toSystem hden (toFinite _) (ncard_pair hxy).le fun E a ha b hb => ?_)
  obtain ⟨e, he, hi, hr⟩ := A.param hγ hδ hg E
  by_cases hyE : y ∈ A.toSystem.bd E
  · by_cases hxE : x ∈ A.toSystem.bd E
    · exact pass_by A hg hR hγ hδ hden hxy hxE hyE (fun E' h h3 h4 => hcon ⟨E, E', h.symm, hxE, hyE, h3, h4⟩) a ha b hb
    · exact ⟨A.toSystem.bd E \ {y}, fun p hp h => h.elim (fun h => hxE (h ▸ hp.1)) hp.2, hr ▸ AngleData.circle_minus he hi y,
        ⟨ha.1, fun h => ha.2 (Or.inr h)⟩, ⟨hb.1, fun h => hb.2 (Or.inr h)⟩⟩
  · exact ⟨A.toSystem.bd E \ {x}, fun p hp h => h.elim hp.2 fun h => hyE (h ▸ hp.1), hr ▸ AngleData.circle_minus he hi x,
      ⟨ha.1, fun h => ha.2 (Or.inl h)⟩, ⟨hb.1, fun h => hb.2 (Or.inl h)⟩⟩

end angle

/-! ### The critical points and the pieces -/

section pieces
variable {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J'] {N n m : ℕ} {S : GasketSystem J N n m}

/-- **The largest clique of cut pairs** (Proposition 6.2(c)) -/
theorem largest_clique (H : S.Plane) : ((range S.c).ncard = N ∧ ∀ x ∈ range S.c, ∀ y ∈ range S.c, x ≠ y → CutPair x y) ∧
    ∀ P : Set J, 3 ≤ P.ncard → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → CutPair x y) → P.ncard ≤ N ∧ (P.ncard = N → P = range S.c) :=
  ⟨⟨S.ncard_crit, fun _ hx _ hy h => crit_cut H hx hy h⟩, fun _ h3 hP => cut_clique_card H h3 hP⟩

/-- there are no infinite sets of this kind either (`ncard` does not see them) -/
theorem clique_finite (H : S.Plane) (P : Set J) (hP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → CutPair x y) : P.Finite := by
  by_contra h
  obtain ⟨Q, hQ, hQf, hc⟩ := Set.Infinite.exists_subset_ncard_eq h (N + 1)
  have := S.N_ge
  have := (cut_clique_card H (P := Q) (by omega) fun x hx y hy => hP x (hQ hx) y (hQ hy)).1
  omega

variable [CompactSpace J] [T2Space J] [PreconnectedSpace J] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- **Lemma 6.5, Block 1** (h maps Crit onto Crit') -/
theorem lemma_6_5_block1 {N' n' m' : ℕ} {S' : GasketSystem J' N' n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') :
    N = N' ∧ h '' range S.c = range S'.c := crit_invariant H H' h

omit [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J] in
theorem X_avoid {l : ZMod N} : S.X l ⊆ (range S.c)ᶜ := by
  rintro x hx ⟨a, rfl⟩
  by_cases hal : a = l
  · subst hal; exact hx.2 (Or.inl rfl)
  · rcases common_point (S := S) hal (c_mem_right a) hx.1 with ⟨_, e⟩ | ⟨e, _⟩
    · exact hal (S.c_inj e)
    · exact hx.2 (Or.inr (by rw [mem_singleton_iff, e]))

/-- **The cycle of pieces** (Lemma 6.4): the `X_l` are the components of `J ∖ Crit`, the closure of `X_l` is `J_l`, and two different pieces meet if and
only if they are neighbours, in one point. -/
theorem piece_ring (H : S.Plane) : (∀ x ∉ range S.c, ∃ l, x ∈ S.X l) ∧ (∀ l, ∀ x ∈ S.X l, connectedComponentIn (range S.c)ᶜ x = S.X l) ∧
    (∀ l, closure (S.X l) = range (S.g l)) ∧ (∀ l, range (S.g l) ∩ range (S.g (l + 1)) = {S.c (l + 1)}) ∧
    ∀ i l, i ≠ l → ((range (S.g i) ∩ range (S.g l)).Nonempty ↔ l = i + 1 ∨ i = l + 1) := by
  have hne : ∀ l : ZMod N, l ≠ l + 1 := fun l h => by
    have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
    simp at h
  refine ⟨fun x hx => exists_X hx, fun l x hx => ?_, fun l => X_closure H.hg l, fun l => ?_, fun i l hil => ⟨?_, ?_⟩⟩
  · refine Subset.antisymm ?_ ((X_preconnected H l).subset_connectedComponentIn hx X_avoid)
    exact subset_X H isPreconnected_connectedComponentIn (fun y hy => connectedComponentIn_subset _ _ hy) (mem_connectedComponentIn (X_avoid hx)) hx
  · ext x; constructor
    · rintro ⟨h1, h2⟩
      rcases common_point (hne l) h1 h2 with ⟨_, e⟩ | ⟨e, _⟩
      · exact e
      · exfalso; apply two_ne (S := S); linear_combination -e
    · rintro rfl; exact ⟨c_mem_left l, c_mem_right _⟩
  · rintro ⟨x, h1, h2⟩
    exact (common_point hil h1 h2).imp And.left And.left
  · rintro (rfl | rfl)
    · exact ⟨_, c_mem_left i, c_mem_right _⟩
    · exact ⟨_, c_mem_right _, c_mem_left l⟩

/-- **The cyclic order of the pieces** (Lemma 6.5, Block 2, without the uniqueness) -/
theorem cyclic_order {n' m' : ℕ} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') :
    ∃ ε r : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∀ l, h '' range (S.g l) = range (S'.g (ε * l + r)) := by
  obtain ⟨⟨b, r⟩, hσ⟩ := pieces_canonical H H' h
  cases b
  · exact ⟨-1, r, Or.inr rfl, fun l => by rw [hσ]; simp [act]⟩
  · exact ⟨1, r, Or.inl rfl, fun l => by rw [hσ]; simp [act]⟩

/-- **Lemma 6.5, Block 3** (The homeomorphisms h_l): `h_l = R' ∘ h ∘ g_l` is a homeomorphism `J → J'`, and it maps the two critical values `v_l`, `v_{l+1}` to two
neighbouring critical values `v'_i`, `v'_{i+1}`, in some order. -/
theorem lemma_6_5_block3 {n' m' : ℕ} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') (l : ZMod N) :
    ∃ u : J ≃ₜ J', (∀ x, u x = S'.R (h (S.g l x))) ∧ ∃ i, (u (S.v l) = S'.v i ∧ u (S.v (l + 1)) = S'.v (i + 1)) ∨
      (u (S.v l) = S'.v (i + 1) ∧ u (S.v (l + 1)) = S'.v i) := by
  obtain ⟨⟨b, r⟩, hσ⟩ := pieces_canonical H H' h
  obtain ⟨u, h0, h1, h2⟩ := restrict_homeo H.hg H.hR H'.hg H'.hR h hσ l
  refine ⟨u, h0, ?_⟩
  cases b
  · refine ⟨cor (false, r) (l + 1), Or.inr ⟨?_, h2⟩⟩
    rw [h1]; congr 1; simp [cor, act]; ring
  · refine ⟨cor (true, r) l, Or.inl ⟨h1, ?_⟩⟩
    rw [h2]; congr 1; simp [cor, act]; ring

/-- **Pieces of all levels** (Lemma 6.5, Block 4, without the uniqueness) -/
theorem all_levels {n' m' : ℕ} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') (w : List (ZMod N)) :
    ∃ w' : List (ZMod N), w'.length = w.length ∧ h '' range (S.G w) = range (S'.G w') ∧ h '' S.K w = S'.K w' :=
  (corners_canonical H H' w h).imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩

end pieces

/-! ### The exponents -/

section exponents
variable {J J' : Type*} {N n m N' n' m' : ℕ} [NeZero N] [NeZero N'] (A : AngleData J N n m) (A' : AngleData J' N' n' m')

/-- **The indices of the critical values** (formula (6.1)): every critical value lies in exactly one `X_l`, and `v_{j+1}` lies `n` steps after `v_j`. -/
theorem index_shift : (∀ j, ∃! l, A.toSystem.v j ∈ A.toSystem.X l) ∧ ∀ j l, A.toSystem.v j ∈ A.toSystem.X l → A.toSystem.v (j + 1) ∈ A.toSystem.X (l + n) := by
  have h0 : ∀ j, A.toSystem.v j ∉ range A.toSystem.c := fun j => v_orbit j 0
  have h1 : ∀ j l, A.toSystem.v j ∈ range (A.toSystem.g l) → A.toSystem.v j ∈ A.toSystem.X l := fun j l h =>
    ⟨h, by rintro (e | e); exacts [h0 j ⟨_, e.symm⟩, h0 j ⟨_, (mem_singleton_iff.1 e).symm⟩]⟩
  refine ⟨fun j => ?_, fun j l h => h1 _ _ (A.shift j l h.1)⟩
  obtain ⟨l, hl⟩ := exists_X (h0 j)
  exact ⟨l, hl, fun i hi => mem_X_unique hi hl⟩

variable [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- **The unordered pair of exponents** (Theorem D(a)) -/
theorem pair_exponents (H : A.toSystem.Plane) (H' : A'.toSystem.Plane) (h : J ≃ₜ J') : (n = n' ∧ m = m') ∨ (n = m' ∧ m = n') :=
  (theoremD_a' A A' H H' h).2

/-- **The exponents** (Theorem D(b)), from Theorem F(a) -/
theorem same_exponents (H : A.toSystem.Plane) (H' : A'.toSystem.Plane) (h : J ≃ₜ J') : n = n' ∧ m = m' :=
  (Blocks.theoremF_a_block6 A A' H H' h).1.imp Eq.symm Eq.symm

end exponents

/-! ### Position in the sphere -/

section sphere
variable {J J' : Type*} {N n m N' n' m' : ℕ} (S : GasketSystem J N n m) (S' : GasketSystem J' N' n' m')

/-- **Theorem D(c), Block 1** (A criterion for depth one) -/
theorem theoremD_c_block1 : (∀ j, S.cn none (some [j]) = n ∧ S.cn (some []) (some [j]) = m) ∧
    ∀ E : Comp N, E ≠ none → E ≠ some [] → (S.cn none E + S.cn (some []) E = N ↔ ∃ j, E = some [j]) := by
  refine ⟨S.depth_one_contacts, fun E h1 h2 => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp h1
    rcases List.eq_nil_or_concat' w with rfl | ⟨u, i, rfl⟩
    · exact absurd rfl h2
    · rcases S.recognise_parent (by simp) (by simp [dep]) (by simp [dep]) s with h | h
      · simp at h
      · rw [Option.some.injEq] at h; subst h; exact ⟨i, rfl⟩
  · rintro ⟨j, rfl⟩
    rw [(S.depth_one_contacts j).1, (S.depth_one_contacts j).2, S.hN]

/-- **Theorem D(c), Block 2**, first part: a bijection of the components which preserves the contact numbers maps the pair `B, T` to the pair `B', T'`. -/
theorem theoremD_c_block2_pair (Φ : Comp N ≃ Comp N') (hΦ : ∀ E E', S'.cn (Φ E) (Φ E') = S.cn E E') (hN : N = N') :
    (Φ none = none ∧ Φ (some []) = some []) ∨ (Φ none = some [] ∧ Φ (some []) = none) := by
  have h := hΦ none (some [])
  rw [S.cn_B_T] at h
  by_contra hc
  push Not at hc
  have := S'.cn_le (E := Φ none) (E' := Φ (some [])) (by simp) (fun h => hc.1 h.1 h.2) (fun h => hc.2 h.1 h.2)
  have := S'.max_lt_N; omega

/-- **Theorem D(c), Block 2** (The images of `B` and `T`): if moreover `(n',m') = (n,m)` (`same_exponents`) and `n ≠ m`, then `B ↦ B'` and `T ↦ T'`. -/
theorem theoremD_c_block2 (Φ : Comp N ≃ Comp N') (hΦ : ∀ E E', S'.cn (Φ E) (Φ E') = S.cn E E') (hn : n = n') (hm : m = m') (hnm : n ≠ m) :
    Φ none = none ∧ Φ (some []) = some [] := by
  have hN : N = N' := by rw [S.hN, S'.hN, hn, hm]
  rcases theoremD_c_block2_pair S S' Φ hΦ hN with h | h
  · exact h
  exfalso
  have b := S.depth_one_contacts 0
  have k1 := hΦ none (some [0]); have k2 := hΦ (some []) (some [0])
  rw [h.1, b.1] at k1; rw [h.2, b.2] at k2
  have := S.hN
  obtain ⟨i, hi⟩ := ((theoremD_c_block1 S').2 (Φ (some [0])) (by rw [← h.2]; simp) (by rw [← h.1]; simp)).1 (by omega)
  rw [hi, (S'.depth_one_contacts i).2] at k1
  omega

end sphere

/-! ### The actual maps -/

section maps
open Complex OnePoint

variable {lam : ℂ} {n m : ℕ}

/-- **Two common boundary points cut** (Proposition 6.2). Here it is read off from the assumption `P`; the proof is `separate_pair`, and `cut_pairs` states it for the actual maps
without `P`. -/
theorem common_points_cut [NeZero (n + m)] (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (I : Input lam n m) (P : I.PlaneInput hlam hn hm) (x y : Julia lam n m) (hxy : x ≠ y)
    {E E' : Comp (n + m)} (hE : E ≠ E') (h1 : x ∈ (I.sys hlam hn hm).bd E) (h2 : y ∈ (I.sys hlam hn hm).bd E) (h3 : x ∈ (I.sys hlam hn hm).bd E')
    (h4 : y ∈ (I.sys hlam hn hm).bd E') : CutPair x y := (P.cut x y hxy).2 ⟨E, E', hE, h1, h2, h3, h4⟩

/-- **Cut pairs for the actual maps** (Proposition 6.2(b) for two points): under (G), Böttcher, Carathéodory and Schoenflies the map has the data used above (`I`), the hypotheses of `attach_curves` to `pass_by`
hold for them, and two points of `J` cut if and only if they lie on the boundaries of two common components. -/
theorem cut_pairs [NeZero (n + m)] (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (hL : LocallyConnectedSpace (frontier (Bas lam n m))) :
    ∃ I : Input lam n m, I.PlaneInput hlam hn hm ∧ (I.toAngleData hlam hn hm).toSystem.Plane ∧
      (∀ x, x ∈ closure (⋃ k, {y | (I.toAngleData hlam hn hm).toSystem.R^[k] y ∈ (I.toAngleData hlam hn hm).toSystem.β})) ∧
      ∀ x y : Julia lam n m, x ≠ y → (CutPair x y ↔ ∃ E E' : Comp (n + m), E ≠ E' ∧ x ∈ (I.sys hlam hn hm).bd E ∧ y ∈ (I.sys hlam hn hm).bd E ∧
        x ∈ (I.sys hlam hn hm).bd E' ∧ y ∈ (I.sys hlam hn hm).bd E') := by
  obtain ⟨Φ, D⟩ := exists_discCoord hB hC hlam hn hm hG hL
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS hG
  have P := T.planeInput D hlam hn hm hS hG
  exact ⟨T.input D hlam hn hm hS hG, P, Input.plane _ hlam hn hm P, T.dense_sys D hlam hn hm hS hG, P.cut⟩

/-- **The Julia set determines the map** (Corollary 7.7); the exponents come from `same_exponents`. -/
theorem determined {mu : ℂ} {n' m' : ℕ} [NeZero (n + m)] [NeZero (n' + m')] (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (I : Input lam n m) (I' : Input mu n' m')
    (P : I.PlaneInput hlam hn hm) (P' : I'.PlaneInput hmu hn' hm') (hJ : Julia lam n m = Julia mu n' m') :
    (n = n' ∧ m = m') ∧ lam = mu := by
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have : PreconnectedSpace (Julia mu n' m') := isPreconnected_iff_preconnectedSpace.1 P'.conn
  obtain ⟨rfl, rfl⟩ := same_exponents _ _ (I.plane hlam hn hm P) (I'.plane hmu hn' hm' P') (Homeomorph.setCongr hJ)
  exact ⟨⟨rfl, rfl⟩, corollary_7_7_equal_exponents hlam hmu hn hm I.rays I'.rays I.range_γ I.range_δ I'.range_γ I'.range_δ I.G I'.G hJ⟩

end maps

end Gasket.BlocksPieces
