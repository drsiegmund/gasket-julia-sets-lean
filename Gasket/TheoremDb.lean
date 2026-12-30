import Gasket.Invariants

/-!
# Theorem D(b): the ordered pair `(n,m)`

The counting argument at the end of the proof is checked here. Its geometric input, the existence of a split word,
is a hypothesis; the first step of its proof is `exists_orbit_outside`.
-/

namespace Gasket

open Function Set Topology
open GasketSystem

variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- **Lemma 6.5**, corner sets: `h(K_w) = K'_{w̃}` with `|w̃| = |w|`. -/
theorem corners_canonical {N n m n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'}
    (H : S.Plane) (H' : S'.Plane) (w : List (ZMod N)) (h : J ≃ₜ J') :
    ∃ w' : List (ZMod N), w'.length = w.length ∧ h '' S.K w = S'.K w' ∧ h '' range (S.G w) = range (S'.G w') := by
  induction w generalizing h with
  | nil =>
    refine ⟨[], rfl, ?_, ?_⟩
    · have := (crit_invariant H H' h).2
      have e : S.K [] = range S.c := by simp [K, G]
      have e' : S'.K [] = range S'.c := by simp [K, G]
      rw [e, e', this]
    · have e : range (S.G []) = univ := eq_univ_of_forall fun x => ⟨x, rfl⟩
      have e' : range (S'.G []) = univ := eq_univ_of_forall fun x => ⟨x, rfl⟩
      rw [e, e', image_univ, h.surjective.range_eq]
  | cons l w ih =>
    obtain ⟨σ, hσ⟩ := pieces_canonical H H' h
    obtain ⟨hl, h0, _, _⟩ := restrict_homeo H.hg H.hR H'.hg H'.hR h hσ l
    obtain ⟨w', hw', hK, hG⟩ := ih hl
    have key : ∀ y, h (S.g l y) = S'.g (act σ l) (hl y) := fun y => by
      rw [h0, g_R]; rw [← hσ]; exact ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨act σ l :: w', by simp [hw'], ?_, ?_⟩
    · have e : S.K (l :: w) = S.g l '' S.K w := by simp only [K, image_image]; rfl
      have e' : S'.K (act σ l :: w') = S'.g (act σ l) '' S'.K w' := by simp only [K, image_image]; rfl
      rw [e, e', ← hK, image_image, image_image]; simp only [key]
    · have e : range (S.G (l :: w)) = S.g l '' range (S.G w) := by rw [← range_comp]; rfl
      have e' : range (S'.G (act σ l :: w')) = S'.g (act σ l) '' range (S'.G w') := by rw [← range_comp]; rfl
      rw [e, e', ← hG, image_image, image_image]; simp only [key]

namespace GasketSystem
variable {N n m : ℕ} {S : GasketSystem J N n m}

/-- the class of the corner `x` of `U_w` -/
def cls (S : GasketSystem J N n m) (w : List (ZMod N)) (x : J) : Set J := {y ∈ S.K w | y = x ∨ CutPair x y}

/-- the corners on the parent / the other corners -/
def onParent (S : GasketSystem J N n m) (w : List (ZMod N)) (l : ZMod N) : Set J :=
  S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ}
def offParent (S : GasketSystem J N n m) (w : List (ZMod N)) (l : ZMod N) : Set J :=
  S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ}

omit [CompactSpace J] [T2Space J] [PreconnectedSpace J] in
/-- **The corners on the parent**: they form one class. -/
theorem cls_parent (H : S.Plane) {w : List (ZMod N)} {l : ZMod N} {x : J} (hx : x ∈ S.onParent w l) :
    S.cls (w ++ [l]) x = S.onParent w l := by
  have hbx : x ∈ S.bd (some w) ∩ S.bd (some (w ++ [l])) := by rw [S.parent_contacts]; exact hx
  have hww : (some w : Comp N) ≠ some (w ++ [l]) := by
    intro h; rw [Option.some.injEq] at h; have := congrArg List.length h; simp at this
  ext y; constructor
  · rintro ⟨hy, rfl | hc⟩
    · exact hx
    · by_cases hxy : x = y
      · exact hxy ▸ hx
      obtain ⟨E, E', hne, h1, h2, h3, h4⟩ := (H.cut x y hxy).1 hc
      have hbd : y ∈ S.bd (some (w ++ [l])) := (S.mem_K_iff.1 hy).1
      have hE : some w = E ∨ some w = E' := by
        by_contra h; push Not at h
        exact S.no_three hne (Ne.symm h.1) (Ne.symm h.2) h1 h3 hbx.1
      have hyp : y ∈ S.bd (some w) := by rcases hE with rfl | rfl <;> assumption
      have h5 : y ∈ S.bd (some w) ∩ S.bd (some (w ++ [l])) := ⟨hyp, hbd⟩
      rw [S.parent_contacts] at h5; exact h5
  · intro hy
    have hby : y ∈ S.bd (some w) ∩ S.bd (some (w ++ [l])) := by rw [S.parent_contacts]; exact hy
    refine ⟨hy.1, ?_⟩
    by_cases hxy : y = x
    · exact Or.inl hxy
    · exact Or.inr ((H.cut x y (Ne.symm hxy)).2 ⟨_, _, hww, hbx.1, hby.1, hbx.2, hby.2⟩)

omit [CompactSpace J] [T2Space J] [PreconnectedSpace J] in
theorem cls_off (H : S.Plane) {w : List (ZMod N)} {l : ZMod N} {x : J} (hx : x ∈ S.offParent w l) :
    S.cls (w ++ [l]) x ⊆ S.offParent w l := by
  rintro y ⟨hy, h⟩
  refine ⟨hy, fun hyp => ?_⟩
  have hyP : y ∈ S.onParent w l := ⟨hy, hyp⟩
  have := cls_parent H hyP
  have hx' : x ∈ S.cls (w ++ [l]) y := by
    refine ⟨hx.1, ?_⟩
    rcases h with rfl | h
    · exact Or.inl rfl
    · refine Or.inr ?_
      unfold CutPair at h ⊢; rwa [pair_comm]
  rw [this] at hx'; exact hx.2 hx'.2

/-- A split word `w l`: two of the `n` corners off the parent are not equivalent. -/
def Split (S : GasketSystem J N n m) : Prop :=
  ∃ (w : List (ZMod N)) (l : ZMod N), ∃ x ∈ S.offParent w l, ∃ y ∈ S.offParent w l, x ≠ y ∧ ¬ CutPair x y

end GasketSystem

/-- **Theorem D(b)**, given a split word for `R`. -/
theorem theoremD_b {N n m N' n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N' n' m'}
    (H : S.Plane) (H' : S'.Plane) (hsh : Shift S) (hsh' : Shift S') (hsplit : S.Split) (h : J ≃ₜ J') :
    n = n' ∧ m = m' := by
  obtain ⟨rfl, _⟩ := crit_invariant H H' h
  rcases (theoremD_a H H' hsh hsh' h).2 with hh | ⟨h1, h2⟩
  · exact hh
  by_cases hnm : n = m
  · omega
  exfalso
  obtain ⟨w, l, x, hx, y, hy, hxy, hncut⟩ := hsplit
  obtain ⟨w', hw', hK, _⟩ := corners_canonical H H' (w ++ [l]) h
  obtain ⟨u, r, rfl⟩ : ∃ u r, w' = u ++ [r] := by
    rcases List.eq_nil_or_concat' w' with rfl | ⟨u, r, rfl⟩
    · simp at hw'
    · exact ⟨u, r, rfl⟩
  -- `h` maps classes to classes
  have hcls : ∀ z, h '' S.cls (w ++ [l]) z = S'.cls (u ++ [r]) (h z) := by
    intro z; ext t; constructor
    · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
      refine ⟨hK ▸ ⟨t, ht, rfl⟩, ?_⟩
      rcases ht' with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (hc.map h)
    · rintro ⟨ht, ht'⟩
      rw [← hK] at ht
      obtain ⟨t, ht, rfl⟩ := ht
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      rcases ht' with e | hc
      · exact Or.inl (h.injective e)
      · refine Or.inr ?_
        have := hc.map h.symm
        rwa [h.symm_apply_apply, h.symm_apply_apply] at this
  have cP : (S.onParent w l).ncard = m := (S.theoremB_b w l).1
  have cO : (S.offParent w l).ncard = n := (S.theoremB_c w l).1
  have cP' : (S'.onParent u r).ncard = m' := (S'.theoremB_b u r).1
  have cO' : (S'.offParent u r).ncard = n' := (S'.theoremB_c u r).1
  have fin' : (S'.offParent u r).Finite := (S'.K_finite _).sdiff
  -- a corner `p` on the parent; its class has `m` elements
  obtain ⟨p, hp⟩ : (S.onParent w l).Nonempty := nonempty_of_ncard_ne_zero (by have := S.hm; omega)
  have hpc := cls_parent H hp
  have hhp : (S'.cls (u ++ [r]) (h p)).ncard = m := by
    rw [← hcls, ncard_image_of_injective _ h.injective, hpc, cP]
  have hpK : h p ∈ S'.K (u ++ [r]) := hK ▸ ⟨p, hp.1, rfl⟩
  have hpoff : h p ∈ S'.offParent u r := by
    refine ⟨hpK, fun hc => ?_⟩
    rw [cls_parent H' (⟨hpK, hc⟩ : h p ∈ S'.onParent u r), cP'] at hhp; omega
  -- so its image is the whole set of `n' = m` corners off the parent
  have hfull : S'.cls (u ++ [r]) (h p) = S'.offParent u r :=
    eq_of_subset_of_ncard_le (cls_off H' hpoff) (by rw [hhp, cO']; omega) fin'
  -- hence the images of `x` and `y` lie on the parent, and are equivalent
  have himg : ∀ z ∈ S.offParent w l, h z ∈ S'.onParent u r := by
    intro z hz
    have hzK : h z ∈ S'.K (u ++ [r]) := hK ▸ ⟨z, hz.1, rfl⟩
    refine ⟨hzK, ?_⟩
    by_contra hc
    have : h z ∈ S'.cls (u ++ [r]) (h p) := by rw [hfull]; exact ⟨hzK, hc⟩
    rw [← hcls, hpc] at this
    obtain ⟨z', hz', e⟩ := this
    rw [h.injective e] at hz'
    exact hz.2 hz'.2
  have h3 := cls_parent H' (himg x hx)
  have h4 : h y ∈ S'.cls (u ++ [r]) (h x) := by rw [h3]; exact himg y hy
  rcases h4.2 with e | hc
  · exact hxy (h.injective e).symm
  · apply hncut
    have := hc.map h.symm
    rwa [h.symm_apply_apply, h.symm_apply_apply] at this

/-- **The orbit leaves the arc**: let `f` be a self-map of a set which is injective on `A₀`, let `0 ∈ A₀` have a
finite orbit and suppose `0` is not periodic. Then the orbit of `0` leaves `A₀`. -/
theorem exists_orbit_outside {T : Type*} (f : T → T) (z : T) (A₀ : Set T) (hinj : InjOn f A₀)
    (hfin : (range fun k => f^[k] z).Finite) (hper : ∀ k ≥ 1, f^[k] z ≠ z) : ∃ k, f^[k] z ∉ A₀ := by
  by_contra hcon
  push Not at hcon
  have hninj : ¬ Injective (fun k => f^[k] z) := fun hi => (infinite_range_of_injective hi) hfin
  rw [Injective] at hninj
  push Not at hninj
  obtain ⟨i, j, hij, hne⟩ := hninj
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm (Ne.symm hne) (by omega)
  -- cancel `f` step by step
  have key : ∀ i d, f^[i] z = f^[i + d] z → z = f^[d] z := by
    intro i
    induction i with
    | zero => intro d h; simpa using h
    | succ i ih =>
      intro d h
      apply ih
      have e : i + 1 + d = (i + d) + 1 := by omega
      rw [e, iterate_succ_apply', iterate_succ_apply'] at h
      exact hinj (hcon _) (hcon _) h
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  exact hper d (by omega) (key i d hij).symm

end Gasket
