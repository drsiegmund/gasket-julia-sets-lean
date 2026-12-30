/-
Steps of the reasons in Sections 5 and 6 of the article.
The names say which block or lemma of the article the step belongs to.
-/
import Gasket.BlocksFlip
import Gasket.TheoremC

open Set Topology Filter Function

namespace Gasket.StepsContact

/-! ### Section 5 -/

/-- "The Fatou set is the basin of `∞`": an open set disjoint from `B` misses the closure of `B`; so `V ⊆ Ω` -/
theorem basinG_sub {X : Type*} [TopologicalSpace X] {B V : Set X} (hV : IsOpen V) (h : Disjoint V B) : V ⊆ (closure B)ᶜ :=
  fun _ hx hB => (h.closure_right hV).le_bot ⟨hx, hB⟩

/-- "The Fatou set is the basin of `∞`": `V ⊆ Ω` is open and `∂V` does not meet `Ω`; as `Ω` is connected, `V = Ω` -/
theorem basinG_eq {X : Type*} [TopologicalSpace X] {O V : Set X} (hO : IsPreconnected O) (hV : IsOpen V) (hne : V.Nonempty) (hVO : V ⊆ O)
    (hf : Disjoint (frontier V) O) : V = O := by
  refine hVO.antisymm ?_
  have := hO.subset_left_of_subset_union hV (isClosed_closure (s := V)).isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) (by obtain ⟨v, hv⟩ := hne; exact ⟨v, hVO hv, hv⟩)
  · exact this
  · by_cases h : x ∈ closure V
    · left
      by_contra hxV
      exact hf.le_bot ⟨⟨h, by rwa [hV.interior_eq]⟩, hx⟩
    · exact Or.inr h

/-- "Two formulas for `J`": if a union of finitely many closed sets is connected, any two of the sets are joined by a chain in which neighbours meet -/
theorem remains_chain {X ι : Type*} [TopologicalSpace X] [Finite ι] {D : ι → Set X} (hD : ∀ i, IsClosed (D i)) (hne : ∀ i, (D i).Nonempty)
    (h : IsPreconnected (⋃ i, D i)) (i j : ι) : Relation.ReflTransGen (fun a b => (D a ∩ D b).Nonempty) i j := by
  by_contra hij
  let I : Set ι := {k | Relation.ReflTransGen (fun a b => (D a ∩ D b).Nonempty) i k}
  have h1 : IsClosed (⋃ k ∈ I, D k) := (toFinite I).isClosed_biUnion fun k _ => hD k
  have h2 : IsClosed (⋃ k ∈ Iᶜ, D k) := (toFinite Iᶜ).isClosed_biUnion fun k _ => hD k
  obtain ⟨a, ha⟩ := hne i
  obtain ⟨b, hb⟩ := hne j
  obtain ⟨x, -, hx1, hx2⟩ := (isPreconnected_closed_iff.1 h) _ _ h1 h2
    (fun x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      by_cases e : k ∈ I
      · exact Or.inl (mem_iUnion₂.2 ⟨k, e, hk⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, e, hk⟩))
    ⟨a, mem_iUnion.2 ⟨i, ha⟩, mem_iUnion₂.2 ⟨i, Relation.ReflTransGen.refl, ha⟩⟩ ⟨b, mem_iUnion.2 ⟨j, hb⟩, mem_iUnion₂.2 ⟨j, hij, hb⟩⟩
  obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.1 hx1
  obtain ⟨l, hl, hlx⟩ := mem_iUnion₂.1 hx2
  exact hl (Relation.ReflTransGen.tail hk ⟨x, hkx, hlx⟩)

/-- "Two formulas for `J`": every disc `D i` is replaced by a connected set `E i`, and `E i`, `E j` meet whenever `D i`, `D j` did; then the new union
is connected -/
theorem remains_step {X ι : Type*} [TopologicalSpace X] [Finite ι] {D E : ι → Set X} (hD : ∀ i, IsClosed (D i)) (hne : ∀ i, (D i).Nonempty)
    (h : IsPreconnected (⋃ i, D i)) (hE : ∀ i, IsPreconnected (E i)) (hm : ∀ i j, (D i ∩ D j).Nonempty → (E i ∩ E j).Nonempty) :
    IsPreconnected (⋃ i, E i) :=
  IsPreconnected.iUnion_of_reflTransGen hE fun i j => (remains_chain hD hne h i j).lift id fun a b hab => hm a b hab

/-- "Small cells": a connected set covered by `q` relatively open pieces of diameter at most `η`: any two points are joined by a chain -/
theorem shrink_chain {X ι : Type*} [TopologicalSpace X] {A : Set X} {O : ι → Set X} (hO : ∀ i, IsOpen (O i)) (hA : IsPreconnected A)
    (hc : A ⊆ ⋃ i, O i) {i j : ι} (hi : (A ∩ O i).Nonempty) (hj : (A ∩ O j).Nonempty) :
    Relation.ReflTransGen (fun a b => (A ∩ O a ∩ O b).Nonempty) i j := by
  by_contra hij
  let I : Set ι := {k | Relation.ReflTransGen (fun a b => (A ∩ O a ∩ O b).Nonempty) i k}
  obtain ⟨x, hxA, hx1, hx2⟩ := hA (⋃ k ∈ I, O k) (⋃ k ∈ Iᶜ, O k) (isOpen_biUnion fun k _ => hO k) (isOpen_biUnion fun k _ => hO k)
    (fun x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hc hx)
      by_cases e : k ∈ I
      · exact Or.inl (mem_iUnion₂.2 ⟨k, e, hk⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, e, hk⟩))
    (by obtain ⟨a, ha, h⟩ := hi; exact ⟨a, ha, mem_iUnion₂.2 ⟨i, Relation.ReflTransGen.refl, h⟩⟩)
    (by obtain ⟨a, ha, h⟩ := hj; exact ⟨a, ha, mem_iUnion₂.2 ⟨j, hij, h⟩⟩)
  obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.1 hx1
  obtain ⟨l, hl, hlx⟩ := mem_iUnion₂.1 hx2
  exact hl (Relation.ReflTransGen.tail hk ⟨x, ⟨hxA, hkx⟩, hlx⟩)

/-- "No point on three boundaries": with depths `a ≤ b ≤ c`, neighbours in the list having different depths, the critical time would be both `b` and `c` -/
theorem three_ages {p : ℕ → Prop} (h1 : ∀ i j, p i → p j → i = j) {b c : ℕ} (hbc : b ≠ c) (hb : p b) (hc : p c) : False := hbc (h1 _ _ hb hc)

/-! ### Section 6 -/

section Flip
variable {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m)

/-- two different pieces of level one have at most one common point -/
theorem pieces_one {i j : ZMod N} (hij : i ≠ j) : (range (S.g i) ∩ range (S.g j)).Subsingleton := by
  have hN : 3 ≤ N := by have := S.hn; have := S.hm; have := S.hN; omega
  have : Fact (2 < N) := ⟨hN⟩
  have two : (2 : ZMod N) ≠ 0 := fun h => by
    have h4 : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h4
    have := Nat.le_of_dvd (by norm_num) h4; omega
  rw [S.inter i j hij]
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hx1 hx2 hy1 hy2
  by_contra hxy
  have key : ∀ a b : ZMod N, S.c a = S.c b → a = b := fun a b h => S.c_inj h
  rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
  · exact hxy rfl
  · rcases hx2 with h | h
    · exact hij (key _ _ h)
    · rcases hy2 with h' | h'
      · have h1 := key _ _ h; have h2 := key _ _ h'
        exact two (by linear_combination h2 - h1)
      · exact hij (add_right_cancel (key _ _ h'))
  · rcases hy2 with h | h
    · exact hij (key _ _ h)
    · rcases hx2 with h' | h'
      · have h1 := key _ _ h; have h2 := key _ _ h'
        exact two (by linear_combination h2 - h1)
      · exact hij (add_right_cancel (key _ _ h'))
  · exact hxy rfl

theorem G_inj (w : List (ZMod N)) : Injective (S.G w) := fun x y h => by
  rw [← S.R_iter_G w x, ← S.R_iter_G w y, h]

/-- "Images of boundaries are not boundaries": two different pieces `J_{ui}`, `J_{uj}` with the same beginning `u` have at most one common point -/
theorem torn_one (u : List (ZMod N)) {i j : ZMod N} (hij : i ≠ j) : (range (S.G (u ++ [i])) ∩ range (S.G (u ++ [j]))).Subsingleton := by
  rintro x ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ y ⟨⟨a', rfl⟩, ⟨b', hb'⟩⟩
  simp only [S.G_append, GasketSystem.G_cons, GasketSystem.G_nil] at *
  exact congrArg (S.G u) (pieces_one S hij ⟨⟨a, rfl⟩, ⟨b, G_inj S u hb⟩⟩ ⟨⟨a', rfl⟩, ⟨b', G_inj S u hb'⟩⟩)

theorem range_sub (u v : List (ZMod N)) : range (S.G (u ++ v)) ⊆ range (S.G u) := by
  rintro _ ⟨x, rfl⟩; exact ⟨S.G v x, (S.G_append u v x).symm⟩

theorem P_eq (l l' : ZMod N) (k : ℕ) : S.P l l' k = range (S.G (List.replicate k l ++ [l'])) := by
  ext x; simp [GasketSystem.P, S.G_append]

/-- "Images of boundaries are not boundaries": for `w = l^k` and `i ≠ l, l'` the piece `J_{wi}` has only finitely many points in common with all the pieces `J_{w_s}` -/
theorem torn_finite {l l' i : ZMod N} (hll : l ≠ l') (hi : i ≠ l) (hi' : i ≠ l') (k : ℕ) :
    (range (S.G (List.replicate k l ++ [i])) ∩ ⋃ s, S.P l l' s).Finite := by
  have hsub : range (S.G (List.replicate k l ++ [i])) ∩ ⋃ s, S.P l l' s ⊆
      (⋃ s ∈ Finset.range (k + 1), range (S.G (List.replicate k l ++ [i])) ∩ S.P l l' s) ∪
        (range (S.G (List.replicate k l ++ [i])) ∩ range (S.G (List.replicate k l ++ [l]))) := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 hx'
    rcases Nat.lt_or_ge k s with h | h
    · refine Or.inr ⟨hx, ?_⟩
      rw [P_eq] at hs
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      have e : List.replicate (k + t + 1) l ++ [l'] = (List.replicate k l ++ [l]) ++ (List.replicate t l ++ [l']) := by
        rw [show k + t + 1 = k + (1 + t) by ring, List.replicate_add, List.replicate_add]; simp
      rw [e] at hs
      exact range_sub S _ _ hs
    · exact Or.inl (mem_iUnion₂.2 ⟨s, by simp; omega, hx, hs⟩)
  refine Finite.subset (Finite.union ?_ (torn_one S _ hi).finite) hsub
  refine (Finset.range (k + 1)).finite_toSet.biUnion fun s hs => ?_
  have hs : s ≤ k := by have := Finset.mem_range.1 hs; omega
  rw [P_eq]
  rcases hs.eq_or_lt with rfl | h
  · exact (torn_one S _ hi').finite
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine (torn_one S (List.replicate s l) hll).finite.subset (inter_subset_inter_left _ ?_)
    have e : List.replicate (s + t + 1) l ++ [i] = (List.replicate s l ++ [l]) ++ (List.replicate t l ++ [i]) := by
      rw [show s + t + 1 = s + (1 + t) by ring, List.replicate_add, List.replicate_add]; simp
    rw [e]; exact range_sub S _ _

/-- "The pieces `J_{w_k}` are disjoint and shrink to a point": a fixed point of `R` in `J_l` does not lie in `J_{w_k}`, because its image, the point itself, would be a critical value
in `J_l` -/
theorem small_fix {l l' : ZMod N} (hll : l ≠ l') (hl : S.NoCV l) {x₀ : J} (hx : x₀ ∈ range (S.g l)) (hR : S.R x₀ = x₀) (k : ℕ) :
    x₀ ∉ S.P l l' k := by
  rintro ⟨y, hy⟩
  have h1 : x₀ ∈ range (S.g l') := by
    have h2 := S.R_iter_G (List.replicate k l) (S.g l' y)
    have h3 : S.R^[k] x₀ = x₀ := iterate_fixed hR k
    simp only [List.length_replicate] at h2
    rw [show S.G (List.replicate k l) (S.g l' y) = x₀ from hy, h3] at h2
    exact ⟨y, h2.symm⟩
  have h2 : x₀ ∈ range S.c := by
    have : x₀ ∈ range (S.g l) ∩ range (S.g l') := ⟨hx, h1⟩
    rw [S.inter l l' hll] at this
    rcases this.1 with h | h
    · exact ⟨_, h.symm⟩
    · exact ⟨_, (mem_singleton_iff.1 h).symm⟩
  obtain ⟨a, rfl⟩ := h2
  exact hl a (by rw [hR]; exact hx)

/-- "`ι` exchanges `e_j` and `a_j`", for the whole piece: `ι` maps `J_j` into itself and `R ∘ ι = M ∘ R` on `J_j`; then `g_j(M(y)) = ι(g_j(y))` -/
theorem sides_all {j : ZMod N} {ι M : J → J} (h1 : ∀ y, ι (S.g j y) ∈ range (S.g j)) (h2 : ∀ x, S.R (ι x) = M (S.R x)) (y : J) :
    S.g j (M y) = ι (S.g j y) := by
  obtain ⟨z, hz⟩ := h1 y
  have : M y = z := by rw [← S.R_g j z, hz, h2, S.R_g]
  rw [this, hz]

end Flip

/-- "Uncountably many homeomorphisms": closed sets which shrink to `x₀`; every other point has a neighbourhood which meets only finitely many of them -/
theorem flipmany_nhds {X : Type*} [TopologicalSpace X] [T2Space X] {P : ℕ → Set X} {x₀ x : X} (h : ∀ U ∈ 𝓝 x₀, ∀ᶠ k in atTop, P k ⊆ U)
    (hx : x ≠ x₀) : ∃ U ∈ 𝓝 x, {k | (P k ∩ U).Nonempty}.Finite := by
  obtain ⟨V, U, hV, hU, hxV, hxU, hd⟩ := t2_separation hx
  refine ⟨V, hV.mem_nhds hxV, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h U (hU.mem_nhds hxU))
  refine (Finset.range K).finite_toSet.subset fun k hk => ?_
  obtain ⟨y, hy, hyV⟩ := hk
  by_contra hkK
  exact hd.le_bot ⟨hyV, hK k (by simpa using hkK) hy⟩

/-- "Uncountably many homeomorphisms": on such a neighbourhood `f_A` agrees with `f_{A'}` for the finite set `A'` of those indices; so it is continuous -/
theorem flipmany_cont {X : Type*} [TopologicalSpace X] {P : ℕ → Set X} {f : Set ℕ → X → X} {q : ℕ → X → X}
    (hf : ∀ A, ∀ k ∈ A, ∀ x ∈ P k, f A x = q k x) (hf' : ∀ A x, (∀ k ∈ A, x ∉ P k) → f A x = x) (hfin : ∀ A : Set ℕ, A.Finite → Continuous (f A))
    {x : X} {U : Set X} (hU : U ∈ 𝓝 x) (h : {k | (P k ∩ U).Nonempty}.Finite) (A : Set ℕ) : ContinuousAt (f A) x := by
  set A' : Set ℕ := A ∩ {k | (P k ∩ U).Nonempty} with hA'
  refine ((hfin A' (h.subset inter_subset_right)).continuousAt).congr ?_
  filter_upwards [hU] with y hy
  by_cases hk : ∃ k ∈ A, y ∈ P k
  · obtain ⟨k, hkA, hky⟩ := hk
    rw [hf A k hkA y hky, hf A' k ⟨hkA, y, hky, hy⟩ y hky]
  · push Not at hk
    rw [hf' A y hk, hf' A' y fun k hk' => hk k hk'.1]

/-- Lemma "Homeomorphisms respect the pieces", the formula for the word of `h(J_{wl})`: a map on words which respects beginnings and lengths is given letter by letter -/
theorem canonical_letters {N : ℕ} {t : List (ZMod N) → List (ZMod N)} (h1 : ∀ w, (t w).length = w.length) (h2 : ∀ w l, t w <+: t (w ++ [l])) :
    ∃ σ : List (ZMod N) → ZMod N → ZMod N, ∀ w l, t (w ++ [l]) = t w ++ [σ w l] := by
  have : ∀ w l, ∃ a, t (w ++ [l]) = t w ++ [a] := fun w l => by
    obtain ⟨r, hr⟩ := h2 w l
    have hlen := congrArg List.length hr
    simp only [List.length_append, h1, List.length_cons, List.length_nil] at hlen
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (by omega : r.length = 1)
    exact ⟨a, hr.symm⟩
  choose σ hσ using this
  exact ⟨σ, hσ⟩

end Gasket.StepsContact
