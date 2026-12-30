import Gasket.BlocksPieces
import Gasket.Final
import Gasket.TheoremC

/-!
# Lemmas 6.4 and 6.5 as stated, the classes of corners, the contact numbers, and Theorem D for all maps with (G)

The first part is about the combinatorial system `S` of a map: `S.G w` is the branch `G_w`, `range (S.G w)` the piece `J_w`, `S.X l` the piece `J_l` without
its two critical points, `S.K w` the set of corners of `U_w`. The second part states the lemmas for the actual maps: for *every* model (`Model`), and models exist by
`model_G` and `model_MS`.
-/

namespace Gasket

open Function Set Filter Topology GasketSystem

/-- **Lemma 6.4** -/
structure Lemma_6_4 {J : Type*} [TopologicalSpace J] {N n m : ℕ} (S : GasketSystem J N n m) : Prop where
  /-- the `X_l` cover `J ∖ Crit` -/
  cover : ⋃ l, S.X l = (range S.c)ᶜ
  nonempty : ∀ l, (S.X l).Nonempty
  disj : ∀ i l, i ≠ l → Disjoint (S.X i) (S.X l)
  /-- they are its components -/
  comp : ∀ l, ∀ x ∈ S.X l, connectedComponentIn (range S.c)ᶜ x = S.X l
  closure_X : ∀ l, closure (S.X l) = range (S.g l)
  piece : ∀ l, range (S.g l) = S.X l ∪ {S.c l, S.c (l + 1)}
  meet : ∀ i l, i ≠ l → ((range (S.g i) ∩ range (S.g l)).Nonempty ↔ i - l = 1 ∨ i - l = -1)
  inter : ∀ l, range (S.g l) ∩ range (S.g (l + 1)) = {S.c (l + 1)}
  /-- `R` maps `J_l` homeomorphically onto `J` -/
  homeo : ∀ l, ∃ e : range (S.g l) ≃ₜ J, ∀ x, e x = S.R x

/-- **Lemma 6.5** for a homeomorphism `h : J → J'` and two maps with the same `N`: `t w` is the word `w̃` -/
def Lemma_6_5 {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J'] {N n m n' m' : ℕ} (S : GasketSystem J N n m) (S' : GasketSystem J' N n' m')
    (h : J ≃ₜ J') : Prop :=
  ∃ t : List (ZMod N) → List (ZMod N), ∀ w, (t w).length = w.length ∧ h '' range (S.G w) = range (S'.G (t w)) ∧
    (∀ v : List (ZMod N), v.length = w.length → h '' range (S.G w) = range (S'.G v) → v = t w) ∧ h '' S.K w = S'.K (t w) ∧
    ∃ u : J ≃ₜ J', (∀ x, u x = S'.R^[w.length] (h (S.G w x))) ∧ u '' range S.c = range S'.c ∧
      ∃ ε r : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∀ l, u '' S.X l = S'.X (ε * l + r) ∧ u '' range (S.g l) = range (S'.g (ε * l + r)) ∧
        t (w ++ [l]) = t w ++ [ε * l + r]

theorem X_eq_sdiff {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m) (l : ZMod N) : S.X l = range (S.g l) \ range S.c := by
  ext x; constructor
  · exact fun hx => ⟨hx.1, BlocksPieces.X_avoid hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rintro (e | e); exacts [h2 ⟨_, e.symm⟩, h2 ⟨_, (mem_singleton_iff.1 e).symm⟩]⟩

theorem range_G_append {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m) (w : List (ZMod N)) (l : ZMod N) :
    range (S.G (w ++ [l])) = S.G w '' range (S.g l) := by
  rw [← range_comp]; congr 1; ext x; rw [S.G_append]; rfl

/-- **The classes of corners** for the word `w = ul`; `x ∼ y` means `x = y` or `{x, y}` is a cut pair -/
structure CornerClasses {J : Type*} [TopologicalSpace J] {N n m : ℕ} (S : GasketSystem J N n m) (u : List (ZMod N)) (l : ZMod N) : Prop where
  symm : ∀ x ∈ S.K (u ++ [l]), ∀ y ∈ S.K (u ++ [l]), (x = y ∨ CutPair x y) → (y = x ∨ CutPair y x)
  trans : ∀ x ∈ S.K (u ++ [l]), ∀ y ∈ S.K (u ++ [l]), ∀ z ∈ S.K (u ++ [l]), (x = y ∨ CutPair x y) → (y = z ∨ CutPair y z) → (x = z ∨ CutPair x z)
  /-- the `m` corners on the boundary of the parent are one class -/
  parent : ∀ x ∈ S.K (u ++ [l]) ∩ S.bd (some u), {y ∈ S.K (u ++ [l]) | x = y ∨ CutPair x y} = S.K (u ++ [l]) ∩ S.bd (some u)
  card_parent : (S.K (u ++ [l]) ∩ S.bd (some u)).ncard = m
  card_other : (S.K (u ++ [l]) \ S.bd (some u)).ncard = n
  /-- two corners are equivalent if and only if they lie on the boundary of the same component different from `U_w` -/
  common : ∀ x ∈ S.K (u ++ [l]), ∀ y ∈ S.K (u ++ [l]),
    (x = y ∨ CutPair x y) ↔ ∃ E : Comp N, E ≠ some (u ++ [l]) ∧ x ∈ S.bd E ∧ y ∈ S.bd E

theorem cornerClasses_system {J : Type*} [TopologicalSpace J] {N n m : ℕ} {S : GasketSystem J N n m} (H : S.Plane) (u : List (ZMod N)) (l : ZMod N) :
    CornerClasses S u l := by
  set w := u ++ [l] with hw
  have hne : (some u : Comp N) ≠ some w := by simp [hw]
  have h1 : ∀ x ∈ S.K w, x ∈ S.bd (some w) := fun x hx => (S.mem_K_iff.1 hx).1
  have h2 : ∀ x ∈ S.K w, ∃ E : Comp N, E ≠ some w ∧ x ∈ S.bd E := fun x hx => by
    obtain ⟨E, E', h3, h4, h5⟩ := (S.double_point_iff x).2 ⟨_, (S.mem_K_iff.1 hx).2⟩
    by_cases h6 : E = some w
    · exact ⟨E', fun h => h3 (h6.trans h.symm), h5⟩
    · exact ⟨E, h6, h4⟩
  have h3 : ∀ x ∈ S.K w, ∀ E E' : Comp N, E ≠ some w → E' ≠ some w → x ∈ S.bd E → x ∈ S.bd E' → E = E' := fun x hx E E' e e' i i' => by
    by_contra h; exact S.no_three h e e' i i' (h1 x hx)
  have hc : ∀ x ∈ S.K w, ∀ y ∈ S.K w, (x = y ∨ CutPair x y) ↔ ∃ E : Comp N, E ≠ some w ∧ x ∈ S.bd E ∧ y ∈ S.bd E := by
    intro x hx y hy
    constructor
    · rintro (rfl | h)
      · obtain ⟨E, e, i⟩ := h2 x hx; exact ⟨E, e, i, i⟩
      · by_cases hxy : x = y
        · subst hxy; obtain ⟨E, e, i⟩ := h2 x hx; exact ⟨E, e, i, i⟩
        obtain ⟨E, E', e, i1, i2, i3, i4⟩ := (H.cut x y hxy).1 h
        by_cases h6 : E = some w
        · exact ⟨E', fun h => e (h6.trans h.symm), i3, i4⟩
        · exact ⟨E, h6, i1, i2⟩
    · rintro ⟨E, e, i, i'⟩
      by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr ((H.cut x y hxy).2 ⟨E, some w, e, i, i', h1 x hx, h1 y hy⟩)
  have hm : (S.K w ∩ S.bd (some u)).ncard = m := by
    refine Eq.trans (congrArg ncard ?_) (S.cn_parent u l)
    ext x
    exact ⟨fun h => ⟨h.2, h1 x h.1⟩, fun h => ⟨S.contacts_corners (by simp [dep, hw]) h, h.1⟩⟩
  refine ⟨fun x hx y hy h => ?_, fun x hx y hy z hz h h' => ?_, fun x hx => ?_, hm, ?_, hc⟩
  · obtain ⟨E, e, i, i'⟩ := (hc x hx y hy).1 h; exact (hc y hy x hx).2 ⟨E, e, i', i⟩
  · obtain ⟨E, e, i, i'⟩ := (hc x hx y hy).1 h
    obtain ⟨E', e', j, j'⟩ := (hc y hy z hz).1 h'
    obtain rfl := h3 y hy E E' e e' i' j
    exact (hc x hx z hz).2 ⟨E, e, i, j'⟩
  · ext y; constructor
    · rintro ⟨hy, h⟩
      obtain ⟨E, e, i, i'⟩ := (hc x hx.1 y hy).1 h
      obtain rfl := h3 x hx.1 E _ e hne i hx.2
      exact ⟨hy, i'⟩
    · exact fun hy => ⟨hy.1, (hc x hx.1 y hy.1).2 ⟨_, hne, hx.2, hy.2⟩⟩
  · have := ncard_inter_add_ncard_sdiff_eq_ncard (S.K w) (S.bd (some u)) (S.K_finite _)
    have h4 := S.ncard_K w
    have h5 := S.hN
    change (S.K w \ S.bd (some u)).ncard = n
    omega

section abstract
variable {J J' : Type*} [TopologicalSpace J] [TopologicalSpace J'] {N n m : ℕ} {S : GasketSystem J N n m}
variable [CompactSpace J] [T2Space J] [PreconnectedSpace J] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

omit [PreconnectedSpace J] in
/-- `R^k` maps every piece of level `k` homeomorphically onto `J` -/
theorem piece_homeo (hg : ∀ j, Continuous (S.g j)) (w : List (ZMod N)) : ∃ e : range (S.G w) ≃ₜ J, ∀ x, e x = S.R^[w.length] x := by
  have hc := S.G_cont hg w
  let f : J ≃ range (S.G w) := Equiv.ofInjective _ (S.G_injective w)
  have hf : Continuous f := hc.subtype_mk _
  refine ⟨(hf.homeoOfEquivCompactToT2).symm, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := f.surjective x
  change f.symm (f y) = _
  rw [Equiv.symm_apply_apply]
  exact (S.R_iter_G w y).symm

theorem lemma_6_4_system (H : S.Plane) : Lemma_6_4 S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := BlocksPieces.piece_ring H
  refine ⟨?_, X_nonempty, fun i l hil => ?_, h2, h3, fun l => ?_, fun i l hil => ?_, h4, fun l => ?_⟩
  · ext x; rw [mem_iUnion]
    exact ⟨fun ⟨l, hl⟩ => BlocksPieces.X_avoid hl, h1 x⟩
  · exact Set.disjoint_left.2 fun x hi hl => hil (mem_X_unique hi hl)
  · rw [X, Set.sdiff_union_of_subset]
    rintro x (rfl | h)
    · exact c_mem_right l
    · rw [mem_singleton_iff.1 h]; exact ⟨_, (Classical.choose_spec (h4 l ▸ mem_singleton _ : S.c (l + 1) ∈ range (S.g l) ∩ _).1)⟩
  · rw [h5 i l hil]
    constructor
    · rintro (rfl | rfl)
      · right; ring
      · left; ring
    · rintro (h | h)
      · right; linear_combination h
      · left; linear_combination -h
  · obtain ⟨e, he⟩ := piece_homeo H.hg [l]
    have : range (S.G [l]) = range (S.g l) := rfl
    exact ⟨e, he⟩

omit [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J] in
/-- different words of the same length have different pieces -/
theorem piece_inj {v w : List (ZMod N)} (hl : v.length = w.length) (h : range (S.G v) = range (S.G w)) : v = w := by
  induction v generalizing w with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons i v ih =>
    cases w with
    | nil => simp at hl
    | cons j w =>
      have hh : ∀ (k : ZMod N) (u : List (ZMod N)), range (S.G (k :: u)) = S.g k '' range (S.G u) := fun k u => by rw [← range_comp]; rfl
      have hij : i = j := by
        by_contra hij
        have h1 : S.K (i :: v) ⊆ {S.c i, S.c (i + 1)} := by
          rintro _ ⟨x, _, rfl⟩
          have h2 : S.G (i :: v) x ∈ range (S.G (j :: w)) := h ▸ ⟨x, rfl⟩
          have h3 : S.G (i :: v) x ∈ range (S.g i) ∩ range (S.g j) := ⟨⟨_, rfl⟩, by obtain ⟨y, hy⟩ := h2; exact ⟨_, hy⟩⟩
          rw [S.inter i j hij] at h3; exact h3.1
        have h2 := ncard_le_ncard h1 (by simp)
        rw [S.ncard_K] at h2
        have h3 : ({S.c i, S.c (i + 1)} : Set J).ncard ≤ 2 := ncard_insert_le _ _ |>.trans (by simp)
        have := S.N_ge; omega
      subst hij
      rw [hh, hh] at h
      have hinj : Injective (S.g i) := S.G_injective [i]
      rw [ih (by simpa using hl) (hinj.image_injective h)]

/-- the homeomorphism `h_w = (R')^{|w|} ∘ h ∘ G_w` and the word `w̃` -/
theorem restrict_word {n' m' : ℕ} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) (w : List (ZMod N)) (h : J ≃ₜ J') :
    ∃ (w' : List (ZMod N)) (u : J ≃ₜ J'), w'.length = w.length ∧ ∀ x, h (S.G w x) = S'.G w' (u x) := by
  induction w generalizing h with
  | nil => exact ⟨[], h, rfl, fun _ => rfl⟩
  | cons l w ih =>
    obtain ⟨ε, r, -, hσ⟩ := BlocksPieces.cyclic_order H H' h
    obtain ⟨u, hu, -⟩ := BlocksPieces.lemma_6_5_block3 H H' h l
    obtain ⟨w', u', hl, h2⟩ := ih u
    refine ⟨(ε * l + r) :: w', u', by simp [hl], fun x => ?_⟩
    have h3 : h (S.g l (S.G w x)) ∈ range (S'.g (ε * l + r)) := hσ l ▸ ⟨_, ⟨_, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := h3
    have h4 : u (S.G w x) = y := by rw [hu, ← hy, S'.R_g]
    rw [G_cons, G_cons, ← h2, h4, hy]

theorem lemma_6_5_system {n' m' : ℕ} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') : Lemma_6_5 S S' h := by
  choose t u hl hu using fun w => restrict_word H H' w h
  have hr : ∀ w, ∀ A : Set J, h '' (S.G w '' A) = S'.G (t w) '' (u w '' A) := fun w A => by
    rw [image_image, image_image]; exact image_congr fun x _ => hu w x
  have hp : ∀ w, h '' range (S.G w) = range (S'.G (t w)) := fun w => by
    rw [← image_univ, hr, image_univ, (u w).surjective.range_eq, image_univ]
  have huniq : ∀ w v, v.length = w.length → h '' range (S.G w) = range (S'.G v) → v = t w := fun w v h1 h2 =>
    piece_inj (h1.trans (hl w).symm) (h2.symm.trans (hp w))
  refine ⟨t, fun w => ⟨hl w, hp w, huniq w, ?_, u w, fun x => ?_, (BlocksPieces.lemma_6_5_block1 H H' (u w)).2, ?_⟩⟩
  · rw [K, hr, (BlocksPieces.lemma_6_5_block1 H H' (u w)).2]; rfl
  · rw [hu, ← hl w, S'.R_iter_G]
  · obtain ⟨ε, r, hε, hσ⟩ := BlocksPieces.cyclic_order H H' (u w)
    refine ⟨ε, r, hε, fun l => ⟨?_, hσ l, ?_⟩⟩
    · rw [X_eq_sdiff, X_eq_sdiff, image_sdiff (u w).injective, hσ, (BlocksPieces.lemma_6_5_block1 H H' (u w)).2]
    · refine (huniq (w ++ [l]) _ (by simp [hl]) ?_).symm
      rw [range_G_append, hr, hσ, range_G_append]

end abstract

/-! ### The actual maps -/

section actual
variable {lam mu : ℂ} {n m n' m' : ℕ}

/-- **The contact numbers** for the components `d E` of the model: `d none = B`, `d (some []) = T`, `d (some w) = U_w`; `c(U, V)` is the number of common boundary points -/
structure ContactCounts [NeZero (n + m)] (d : Comp (n + m) → Set Sph) : Prop where
  /-- (i) -/
  depth_one : ∀ E : Comp (n + m), E ≠ none → E ≠ some [] →
    ((frontier (d E) ∩ frontier (d none)).ncard + (frontier (d E) ∩ frontier (d (some []))).ncard = n + m ↔ ∃ j, E = some [j])
  depth_one_values : ∀ j, (frontier (d (some [j])) ∩ frontier (d none)).ncard = n ∧ (frontier (d (some [j])) ∩ frontier (d (some []))).ncard = m
  /-- (ii) -/
  grandchild : ∀ j, ∃ l, (frontier (d (some [j, l])) ∩ frontier (d none)).ncard = n ∧ (frontier (d (some [j, l])) ∩ frontier (d (some [j]))).ncard = m
  /-- (iii); the parent of `U_{ul}` is `U_u`, and `dep` is `0` for `B` and `|w| + 1` for `U_w` -/
  parent : ∀ (u : List (ZMod (n + m))) (l) (E₁ E₂ : Comp (n + m)), 1 ≤ u.length → E₁ ≠ E₂ → dep E₁ < dep (some (u ++ [l])) → dep E₂ < dep (some (u ++ [l])) →
    (frontier (d (some (u ++ [l]))) ∩ frontier (d E₁)).ncard + (frontier (d (some (u ++ [l]))) ∩ frontier (d E₂)).ncard = n + m →
    (E₁ = some u ∨ E₂ = some u) ∧ (frontier (d (some (u ++ [l]))) ∩ frontier (d (some u))).ncard = m

variable [NeZero (n + m)] {hlam : lam ≠ 0} {hn : 2 ≤ n} {hm : 1 ≤ m} {I : Input lam n m} {d : Comp (n + m) → Set Sph}

theorem Model.lemma_6_4 (M : Model hlam hn hm I d) : Lemma_6_4 (I.sys hlam hn hm) := by
  have := Subtype.preconnectedSpace M.plane.conn
  exact lemma_6_4_system (I.plane hlam hn hm M.plane)

theorem Model.cornerClasses (M : Model hlam hn hm I d) (u : List (ZMod (n + m))) (l) : CornerClasses (I.sys hlam hn hm) u l :=
  cornerClasses_system (I.plane hlam hn hm M.plane) u l

theorem Model.contactCounts (M : Model hlam hn hm I d) : ContactCounts (n := n) (m := m) d := by
  have hc : ∀ E E', (frontier (d E) ∩ frontier (d E')).ncard = (I.sys hlam hn hm).cn E' E := fun E E' => by rw [inter_comm]; exact M.comps.cn_eq E' E
  obtain ⟨h1, h2⟩ := BlocksPieces.theoremD_c_block1 (I.sys hlam hn hm)
  refine ⟨fun E h h' => by rw [hc, hc]; exact h2 E h h', fun j => by rw [hc, hc]; exact h1 j, fun j => ?_, fun u l E₁ E₂ _ hne hd1 hd2 h => ?_⟩
  · obtain ⟨l, hl⟩ := (I.toAngleData hlam hn hm).exists_arc j
    refine ⟨l, ?_⟩
    rw [hc, hc]; exact (I.sys hlam hn hm).exists_grandchild hl
  · rw [hc, hc] at h; rw [hc]
    simp only [dep, List.length_append, List.length_singleton] at hd1 hd2
    exact ⟨(I.sys hlam hn hm).recognise_parent hne (by cases E₁ <;> simp_all [dep])
      (by cases E₂ <;> simp_all [dep]) h, (I.sys hlam hn hm).cn_parent u l⟩

variable [NeZero (n' + m')] {hmu : mu ≠ 0} {hn' : 2 ≤ n'} {hm' : 1 ≤ m'} {I' : Input mu n' m'} {d' : Comp (n' + m') → Set Sph}

/-- **Lemma 6.5** for the actual maps: `N = N'`, and with the letters of both maps in `ℤ/N` all statements of `Lemma_6_5`. -/
theorem Model.lemma_6_5 (M : Model hlam hn hm I d) (M' : Model hmu hn' hm' I' d') (h : Julia lam n m ≃ₜ Julia mu n' m') :
    n + m = n' + m' ∧ ∀ (N : ℕ) [NeZero N] (hN : N = n + m) (hN' : N = n' + m'), Lemma_6_5 (I.sysN hlam hn hm hN) (I'.sysN hmu hn' hm' hN') h := by
  have := Subtype.preconnectedSpace M.plane.conn
  have := Subtype.preconnectedSpace M'.plane.conn
  have H := I.plane hlam hn hm M.plane
  have H' := I'.plane hmu hn' hm' M'.plane
  refine ⟨(crit_invariant H H' h).1, fun N _ hN hN' => lemma_6_5_system ?_ ?_ h⟩
  · subst hN; exact H
  · subst hN'; exact H'

/-- **Theorem D(a), (b)** without the hypothesis that one of the maps is an MS map -/
theorem Model.theoremD (M : Model hlam hn hm I d) (M' : Model hmu hn' hm' I' d') (h : Julia lam n m ≃ₜ Julia mu n' m') :
    (∀ x : Julia lam n m, (∃ z ∈ Crit lam n m, (x : Sph) = (z : Sph)) ↔ ∃ z ∈ Crit mu n' m', (h x : Sph) = (z : Sph)) ∧ n = n' ∧ m = m' := by
  have := Subtype.preconnectedSpace M.plane.conn
  have := Subtype.preconnectedSpace M'.plane.conn
  exact ⟨(theoremD_a_main hlam hmu hn hm hn' hm' I I' M.plane M'.plane h).1, BlocksPieces.same_exponents (I.toAngleData hlam hn hm) (I'.toAngleData hmu hn' hm')
    (I.plane hlam hn hm M.plane) (I'.plane hmu hn' hm' M'.plane) h⟩

end actual

/-- **Theorem D(a), (b)** for any two maps with (G): the Julia set determines the pair `(n, m)`. -/
theorem theoremD_G {lam mu : ℂ} {n m n' m' : ℕ} (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (h : HypG lam n m) (h' : HypG mu n' m') (f : Julia lam n m ≃ₜ Julia mu n' m') :
    (∀ x : Julia lam n m, (∃ z ∈ Crit lam n m, (x : Sph) = (z : Sph)) ↔ ∃ z ∈ Crit mu n' m', (f x : Sph) = (z : Sph)) ∧ n = n' ∧ m = m' := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  obtain ⟨I', d', M'⟩ := model_G hmu hn' hm' hB hC hS h'
  exact M.theoremD M' f

end Gasket
