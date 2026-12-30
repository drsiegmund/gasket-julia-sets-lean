import Gasket.Separation
import Gasket.TheoremC

/-!
# Proposition 6.2: finite cut sets, for any number of points
-/

namespace Gasket

open Function Set Topology Complex GasketSystem
open OnePoint hiding some

/-- the components of a set `X` -/
def CompsOf (X : Set Sph) : Set (Set Sph) := {V | ∃ x ∈ X, V = connectedComponentIn X x}

/-! ### At most `max 1 p₂` components -/

section
variable {K P : Set Sph}

/-- `K \ P` can be divided into `r` relatively open parts -/
def Divides (K P : Set Sph) (r : ℕ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (O : ι → Set Sph), Fintype.card ι = r ∧ Colouring K P O

theorem Divides.le (hS : Schoenflies) (S : SepData K P) {r : ℕ} (h : Divides K P r) : r ≤ max 1 (twice K P).ncard := by
  obtain ⟨ι, _, O, rfl, C⟩ := h
  by_cases h2 : 2 ≤ Fintype.card ι
  · exact (separation hS S C h2).1.trans (le_max_right _ _)
  · exact le_max_of_le_left (by omega)

/-- the components of `K \ P` divide it, and their number is at most `max 1 p₂` -/
theorem comps_divide (hS : Schoenflies) (S : SepData K P) : (CompsOf (K \ P)).Finite ∧ (CompsOf (K \ P)).ncard ≤ max 1 (twice K P).ncard ∧
    ((K \ P).Nonempty → Divides K P (CompsOf (K \ P)).ncard) := by
  classical
  rcases (K \ P).eq_empty_or_nonempty with h0 | hne
  · have : CompsOf (K \ P) = ∅ := by
      rw [h0]; exact eq_empty_of_forall_notMem fun V ⟨x, hx, _⟩ => hx
    rw [this]; exact ⟨finite_empty, by simp, fun h => absurd h (by simp [h0])⟩
  have h1 : Divides K P 1 := ⟨Unit, inferInstance, fun _ => univ, rfl, fun _ => isOpen_univ, fun x _ => mem_iUnion.2 ⟨(), trivial⟩,
    fun _ _ _ _ _ _ => rfl, fun _ => by simpa using hne⟩
  set B := max 1 (twice K P).ncard
  set r := Nat.findGreatest (Divides K P) B with hr
  have hrD : Divides K P r := Nat.findGreatest_spec (le_max_left _ _) h1
  have hmax : ∀ s, Divides K P s → s ≤ r := fun s hs => Nat.le_findGreatest (hs.le hS S) hs
  obtain ⟨ι, _, O, hc, C⟩ := hrD
  -- the members of a largest division are connected
  have hcon : ∀ i, IsPreconnected ((K \ P) ∩ O i) := by
    intro i u v ou ov huv hu hv
    by_contra hd
    have hd' : ∀ x ∈ (K \ P) ∩ O i, x ∈ u → x ∉ v := fun x hx h1 h2 => hd ⟨x, hx, h1, h2⟩
    let O' : Option ι → Set Sph := fun o => o.elim (O i ∩ v) fun j => if j = i then O i ∩ u else O j
    have hsub : ∀ j, O' (some j) ⊆ O j := by
      intro j x hx
      change x ∈ (if j = i then O i ∩ u else O j) at hx
      split_ifs at hx with h
      · exact h ▸ hx.1
      · exact hx
    have hi : ∀ x, x ∈ O' (some i) → x ∈ u := fun x hx => by
      change x ∈ (if i = i then O i ∩ u else O i) at hx; rw [if_pos rfl] at hx; exact hx.2
    have := hmax (r + 1) ⟨Option ι, inferInstance, O', by rw [Fintype.card_option, hc], ?_, ?_, ?_, ?_⟩
    · omega
    · rintro (_ | j)
      · exact (C.op i).inter ov
      · change IsOpen (if j = i then O i ∩ u else O j); split_ifs
        · exact (C.op i).inter ou
        · exact C.op j
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 (C.cover hx)
      by_cases h : j = i
      · subst h
        rcases huv ⟨hx, hj⟩ with h | h
        · refine mem_iUnion.2 ⟨some j, ?_⟩
          change x ∈ (if j = j then O j ∩ u else O j); rw [if_pos rfl]; exact ⟨hj, h⟩
        · exact mem_iUnion.2 ⟨none, hj, h⟩
      · refine mem_iUnion.2 ⟨some j, ?_⟩
        change x ∈ (if j = i then O i ∩ u else O j); rwa [if_neg h]
    · rintro x hx (_ | j) (_ | k) h1 h2
      · rfl
      · obtain rfl := C.disj x hx i k h1.1 (hsub k h2)
        exact absurd h1.2 (hd' x ⟨hx, h1.1⟩ (hi x h2))
      · obtain rfl := C.disj x hx i j h2.1 (hsub j h1)
        exact absurd h2.2 (hd' x ⟨hx, h2.1⟩ (hi x h1))
      · rw [C.disj x hx j k (hsub j h1) (hsub k h2)]
    · rintro (_ | j)
      · obtain ⟨x, hx, h⟩ := hv; exact ⟨x, hx.1, hx.2, h⟩
      · by_cases h : j = i
        · subst h
          obtain ⟨x, hx, h⟩ := hu
          refine ⟨x, hx.1, ?_⟩
          change x ∈ (if j = j then O j ∩ u else O j); rw [if_pos rfl]; exact ⟨hx.2, h⟩
        · obtain ⟨x, hx, h'⟩ := C.ne j
          refine ⟨x, hx, ?_⟩
          change x ∈ (if j = i then O i ∩ u else O j); rwa [if_neg h]
  -- so they are the components
  have hcomp : ∀ i, ∀ x ∈ (K \ P) ∩ O i, connectedComponentIn (K \ P) x = (K \ P) ∩ O i := by
    intro i x hx
    apply subset_antisymm
    · intro y hy
      have hyK := connectedComponentIn_subset _ _ hy
      refine ⟨hyK, ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (C.cover hyK)
      rwa [one_colour C isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_connectedComponentIn hx.1) hy hx.2 hj]
    · exact (hcon i).subset_connectedComponentIn hx inter_subset_left
  have he : CompsOf (K \ P) = range fun i => (K \ P) ∩ O i := by
    ext V; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (C.cover hx)
      exact ⟨i, (hcomp i x ⟨hx, hi⟩).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := C.ne i
      exact ⟨x, hx.1, (hcomp i x hx).symm⟩
  have hinj : Injective fun i => (K \ P) ∩ O i := by
    intro i j hij
    obtain ⟨x, hx⟩ := C.ne i
    have hx' : x ∈ (K \ P) ∩ O j := by have : (K \ P) ∩ O i = (K \ P) ∩ O j := hij; rwa [← this]
    exact C.disj x hx.1 i j hx.2 hx'.2
  have hn : (CompsOf (K \ P)).ncard = Fintype.card ι := by
    rw [he, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card]
  refine ⟨he ▸ finite_range _, ?_, fun _ => ?_⟩
  · rw [hn, hc]; exact Nat.findGreatest_le _
  · rw [hn]; exact ⟨ι, inferInstance, O, rfl, C⟩

/-! ### Exactly `p` components -/

/-- a connected set without `x`, `y` does not join the two arcs of `∂E` between the common boundary points `x`, `y` of `E` and `E'` -/
theorem no_join (hS : Schoenflies) (hK : IsClosed K) (hJ : ∀ F ∈ Comps K, IsJordanDomain F) {E E' : Set Sph} (hE : E ∈ Comps K) (hE' : E' ∈ Comps K)
    (hne : E ≠ E') {e : UnitAddCircle → Sph} (he : Continuous e) (hi : Injective e) (hr : range e = frontier E) {α t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : e (α : UnitAddCircle) ∈ frontier E') (hy : e ((α + t : ℝ) : UnitAddCircle) ∈ frontier E') {A : Set Sph} (hA : IsPreconnected A)
    (hAK : A ⊆ K \ {e (α : UnitAddCircle), e ((α + t : ℝ) : UnitAddCircle)}) {s s' : ℝ} (hs : s ∈ Ioo α (α + t)) (hs' : s' ∈ Ioo (α + t) (α + 1))
    (h1 : e (s : UnitAddCircle) ∈ A) (h2 : e (s' : UnitAddCircle) ∈ A) : False := by
  obtain ⟨oE, cE, -⟩ := hJ E hE
  obtain ⟨oE', cE', e', he', hi', hr'⟩ := hJ E' hE'
  let φ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
  have hφ : ∀ f : UnitAddCircle → Sph, range (f ∘ φ) = range f := fun f => by rw [range_comp, φ.surjective.range_eq, image_univ]
  let p : ℝ → Sph := fun s => e (s : UnitAddCircle)
  have hp : Continuous p := he.comp (AddCircle.continuous_mk' 1)
  have hpi : ∀ u v : ℝ, p u = p v → u - v ∈ Ioo (-1 : ℝ) 1 → u = v := fun u v h huv => by
    have h' : ((u - v : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hi h, sub_self]
    linarith [coe_small h' huv.1 huv.2]
  have hEK := comp_frontier hK hE
  have hdis : ∀ {F}, F ∈ Comps K → Disjoint F (range e ∪ A) := fun hF => (comp_disj hF).mono_right
    (union_subset (hr ▸ hEK) (hAK.trans sdiff_subset))
  refine separate_pair hS (J := range e ∪ A) (D := E) (D' := E') oE cE.isPreconnected cE.nonempty oE' cE'.isPreconnected cE'.nonempty
    (disjoint_left.2 fun u h h' => hne (comp_unique hE hE' h h')) (hdis hE) (hdis hE') (e := e ∘ φ) (e' := e' ∘ φ) (he.comp φ.continuous)
    (hi.comp φ.injective) (by rw [hφ, hr]) (he'.comp φ.continuous) (hi'.comp φ.injective) (by rw [hφ, hr']) (by rw [hφ]; exact subset_union_left)
    (x := p α) (y := p (α + t)) (by rw [hφ]; exact ⟨_, rfl⟩) (by rw [hφ]; exact ⟨_, rfl⟩) (by rw [hφ, hr']; exact hx) (by rw [hφ, hr']; exact hy)
    (fun h => by have := hpi _ _ h ⟨by linarith [ht.2], by linarith [ht.1]⟩; linarith [ht.1]) ?_
  have hu : (range e ∪ A) \ {p α, p (α + t)} = (p '' Ioo α (α + t) ∪ A) ∪ p '' Ioo (α + t) (α + 1) := by
    ext z; constructor
    · rintro ⟨⟨θ, rfl⟩ | hz, hz'⟩
      · obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Ico α (α + 1), (u : UnitAddCircle) = θ := by
          have := (AddCircle.coe_image_Ico_eq (1 : ℝ) α).symm ▸ mem_univ θ; exact this
        rcases lt_trichotomy u (α + t) with h | h | h
        · rcases hu.1.lt_or_eq with h' | h'
          · exact Or.inl (Or.inl ⟨u, ⟨h', h⟩, rfl⟩)
          · exact absurd (Or.inl (by rw [← h']) : p u ∈ ({p α, p (α + t)} : Set Sph)) hz'
        · exact absurd (Or.inr (by rw [h]; rfl) : p u ∈ ({p α, p (α + t)} : Set Sph)) hz'
        · exact Or.inr ⟨u, ⟨h, hu.2⟩, rfl⟩
      · exact Or.inl (Or.inr hz)
    · rintro ((⟨u, hu, rfl⟩ | hz) | ⟨u, hu, rfl⟩)
      · refine ⟨Or.inl ⟨_, rfl⟩, ?_⟩
        rintro (h | h)
        · have := hpi _ _ h ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩; linarith [hu.1]
        · have := hpi _ _ h ⟨by linarith [hu.1, ht.2], by linarith [hu.2]⟩; linarith [hu.2]
      · exact ⟨Or.inr hz, (hAK hz).2⟩
      · refine ⟨Or.inl ⟨_, rfl⟩, ?_⟩
        rintro (h | h)
        · have := hpi _ _ h ⟨by linarith [hu.1, ht.1], by linarith [hu.2]⟩; linarith [hu.1, ht.1]
        · have := hpi _ _ h ⟨by linarith [hu.1], by linarith [hu.2, ht.1]⟩; linarith [hu.1]
  rw [hu]
  have c1 : IsPreconnected (p '' Ioo α (α + t) ∪ A) := (isPreconnected_Ioo.image p hp.continuousOn).union (p s) ⟨s, hs, rfl⟩ h1 hA
  exact c1.union (p s') (Or.inr h2) ⟨s', hs', rfl⟩ (isPreconnected_Ioo.image p hp.continuousOn)

theorem comps_ge (hS : Schoenflies) (S : SepData K P) {E E' : Set Sph} (hE : E ∈ Comps K) (hE' : E' ∈ Comps K) (hne : E ≠ E')
    (hP : P ⊆ frontier E ∩ frontier E') : P.ncard ≤ (CompsOf (K \ P)).ncard := by
  obtain ⟨-, -, e, he, hi, hr⟩ := S.jordan E hE
  have hlift : ∀ q ∈ P, ∃ α : ℝ, e (α : UnitAddCircle) = q := fun q hq => by
    obtain ⟨a, rfl⟩ : q ∈ range e := hr ▸ (hP hq).1
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a; exact ⟨α, rfl⟩
  choose! α hα using hlift
  -- the distance from one point to another in the positive direction
  let t : Sph → Sph → ℝ := fun q q' => Int.fract (α q' - α q)
  have ht : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → 0 < t q q' ∧ t q q' < 1 ∧ e ((α q + t q q' : ℝ) : UnitAddCircle) = q' := by
    intro q hq q' hq' hqq
    have h1 : ((α q + t q q' : ℝ) : UnitAddCircle) = (α q' : UnitAddCircle) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨-⌊α q' - α q⌋, ?_⟩
      have := Int.self_sub_floor (α q' - α q)
      change _ = α q + Int.fract (α q' - α q) - α q'
      rw [← this, zsmul_eq_mul]; push_cast; ring
    have h2 : e ((α q + t q q' : ℝ) : UnitAddCircle) = q' := by rw [h1, hα q' hq']
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h => hqq ?_, Int.fract_lt_one _, h2⟩
    rw [← h, add_zero, hα q hq] at h2; exact h2
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → ε < t q q' := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → ε < t q q' := by
      rw [Filter.eventually_all_finite S.fin]; intro q hq
      rw [Filter.eventually_all_finite S.fin]; intro q' hq'
      by_cases h : q = q'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (ht q hq q' hq' h).1)] with ε hε _ using hε
    obtain ⟨ε, h1, h2, h3⟩ := (h1.and ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 from nhdsWithin_le_nhds (Iio_mem_nhds one_pos)).and
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin))).exists
    exact ⟨ε, h3, h2, h1⟩
  let r : Sph → Sph := fun q => e ((α q + ε : ℝ) : UnitAddCircle)
  have hsymm : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → t q q' + ε < 1 := by
    intro q hq q' hq' hqq
    have h1 := hε q' hq' q hq (Ne.symm hqq)
    have h2 : t q' q + t q q' = 1 := by
      have h3 := ht q hq q' hq' hqq
      have h4 : Int.fract (-(α q' - α q)) = 1 - Int.fract (α q' - α q) := Int.fract_neg fun h => h3.1.ne' h
      change Int.fract (α q - α q') + Int.fract (α q' - α q) = 1
      rw [← neg_sub, h4]; ring
    linarith
  have hpi : ∀ u v : ℝ, e (u : UnitAddCircle) = e (v : UnitAddCircle) → u - v ∈ Ioo (-1 : ℝ) 1 → u = v := fun u v h huv => by
    have h' : ((u - v : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hi h, sub_self]
    linarith [coe_small h' huv.1 huv.2]
  have hrK : ∀ q ∈ P, r q ∈ K \ P := by
    intro q hq
    refine ⟨comp_frontier S.closed hE (hr ▸ ⟨_, rfl⟩), fun h => ?_⟩
    by_cases hqq : q = r q
    · have := hpi (α q + ε) (α q) (by rw [hα q hq]; exact hqq.symm) ⟨by linarith, by linarith⟩; linarith
    · obtain ⟨h1, h2, h3⟩ := ht q hq _ h hqq
      have h4 := hε q hq _ h hqq
      have := hpi _ _ h3 ⟨by linarith, by linarith⟩; linarith
  have hinj : InjOn (fun q => connectedComponentIn (K \ P) (r q)) P := by
    intro q hq q' hq' h
    by_contra hqq
    obtain ⟨h1, h2, h3⟩ := ht q hq q' hq' hqq
    have h4 : r q' = e ((α q + t q q' + ε : ℝ) : UnitAddCircle) := by
      change e _ = e _
      rw [AddCircle.coe_add, AddCircle.coe_add _ (α q + t q q') ε]
      congr 2; exact hi (by rw [h3, hα q' hq'])
    refine no_join hS S.closed S.jordan hE hE' hne he hi hr (α := α q) (t := t q q') ⟨h1, h2⟩ (by rw [hα q hq]; exact (hP hq).2) (by rw [h3]; exact (hP hq').2)
      (A := connectedComponentIn (K \ P) (r q)) isPreconnected_connectedComponentIn ?_ (s := α q + ε) (s' := α q + t q q' + ε)
      ⟨by linarith, by linarith [hε q hq q' hq' hqq]⟩ ⟨by linarith, by linarith [hsymm q hq q' hq' hqq]⟩ (mem_connectedComponentIn (hrK q hq)) ?_
    · refine (connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right ?_)
      rw [hα q hq, h3]; rintro _ (rfl | rfl) <;> assumption
    · rw [← h4]; have := mem_connectedComponentIn (hrK q' hq'); 
      rwa [← show connectedComponentIn (K \ P) (r q) = connectedComponentIn (K \ P) (r q') from h] at this
  rw [← hinj.ncard_image]
  exact ncard_le_ncard (by rintro _ ⟨q, hq, rfl⟩; exact ⟨_, hrK q hq, rfl⟩) (comps_divide hS S).1

/-- **Proposition 6.2(b)** for a general `K` -/
theorem comps_eq_iff (hS : Schoenflies) (S : SepData K P) (h2 : 2 ≤ P.ncard) : (CompsOf (K \ P)).ncard = P.ncard ↔
    ∃ E ∈ Comps K, ∃ E' ∈ Comps K, E ≠ E' ∧ P ⊆ frontier E ∩ frontier E' := by
  constructor
  · intro h
    obtain ⟨h1, -, h3⟩ := comps_divide hS S
    have hne : (K \ P).Nonempty := by
      obtain ⟨V, x, hx, -⟩ := nonempty_of_ncard_ne_zero (show (CompsOf (K \ P)).ncard ≠ 0 by omega); exact ⟨x, hx⟩
    obtain ⟨ι, _, O, hc, C⟩ := h3 hne
    exact (separation hS S C (by omega)).2 (by omega)
  · rintro ⟨E, hE, E', hE', hne, hP⟩
    refine le_antisymm ((comps_divide hS S).2.1.trans (max_le (by omega) (ncard_le_ncard (sep_subset _ _) S.fin))) (comps_ge hS S hE hE' hne hP)

theorem preconn_iff (hf : (CompsOf (K \ P)).Finite) : IsPreconnected (K \ P) ↔ (CompsOf (K \ P)).ncard ≤ 1 := by
  rw [ncard_le_one hf]; constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [h.connectedComponentIn hx, h.connectedComponentIn hy]
  · intro h
    refine isPreconnected_of_forall_pair fun x hx y hy => ⟨connectedComponentIn (K \ P) x, connectedComponentIn_subset _ _, mem_connectedComponentIn hx, ?_,
      isPreconnected_connectedComponentIn⟩
    rw [h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩]; exact mem_connectedComponentIn hy

end

/-! ### The Julia set -/

/-- the points whose orbit meets the free critical points: `⋃ R^{-k}(Crit)` -/
def preCrit (lam : ℂ) (n m : ℕ) : Set Sph := {x | ∃ k, (Rhat lam n m)^[k] x ∈ ((↑) '' Crit lam n m : Set Sph)}

/-- `{x, y}` is a cut pair of `X`: the points are different and `X \ {x, y}` is not connected -/
def IsCutPair (X : Set Sph) (x y : Sph) : Prop := x ≠ y ∧ x ∈ X ∧ y ∈ X ∧ ¬ IsPreconnected (X \ {x, y})

/-- **Proposition 6.2** (finite cut sets of `J`), all parts -/
structure CutSetsJ (lam : ℂ) (n m : ℕ) : Prop where
  /-- (a) -/
  a : ∀ P ⊆ Julia lam n m, P.Finite → P.Nonempty → (CompsOf (Julia lam n m \ P)).Finite ∧
    (CompsOf (Julia lam n m \ P)).ncard ≤ max 1 (P ∩ preCrit lam n m).ncard
  a_one : ∀ P ⊆ Julia lam n m, P.Finite → (P ∩ preCrit lam n m).ncard ≤ 1 → IsPreconnected (Julia lam n m \ P)
  a_no_cut : ∀ x ∈ Julia lam n m, IsPreconnected (Julia lam n m \ {x})
  /-- (b) -/
  b : ∀ P ⊆ Julia lam n m, 2 ≤ P.ncard → ((CompsOf (Julia lam n m \ P)).ncard = P.ncard ↔
    ∃ E ∈ Comps (Julia lam n m), ∃ E' ∈ Comps (Julia lam n m), E ≠ E' ∧ P ⊆ frontier E ∩ frontier E')
  b_pair : ∀ x ∈ Julia lam n m, ∀ y ∈ Julia lam n m, x ≠ y → (IsCutPair (Julia lam n m) x y ↔
    ∃ E ∈ Comps (Julia lam n m), ∃ E' ∈ Comps (Julia lam n m), E ≠ E' ∧ x ∈ frontier E ∧ y ∈ frontier E ∧ x ∈ frontier E' ∧ y ∈ frontier E')
  /-- (c) -/
  c_crit : ((↑) '' Crit lam n m : Set Sph) ⊆ Julia lam n m ∧ ((↑) '' Crit lam n m : Set Sph).ncard = n + m ∧
    (CompsOf (Julia lam n m \ (↑) '' Crit lam n m)).ncard = n + m
  c_unique : ∀ P ⊆ Julia lam n m, P.ncard = n + m → (CompsOf (Julia lam n m \ P)).ncard = n + m → P = (↑) '' Crit lam n m
  c_other : ∀ P ⊆ Julia lam n m, P.ncard = n + m → P ≠ (↑) '' Crit lam n m → (CompsOf (Julia lam n m \ P)).ncard ≤ n + m - 1
  c_pairs : ∀ x ∈ ((↑) '' Crit lam n m : Set Sph), ∀ y ∈ ((↑) '' Crit lam n m : Set Sph), x ≠ y → IsCutPair (Julia lam n m) x y
  c_clique : ∀ P ⊆ Julia lam n m, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → IsCutPair (Julia lam n m) x y) →
    P.encard ≤ n + m ∧ (P.encard = n + m → P = (↑) '' Crit lam n m)

variable {lam : ℂ} {n m : ℕ}

theorem StructureC.cutSets [NeZero (n + m)] {S U : List (ZMod (n + m)) → Set Sph} (h : StructureC lam n m S U) (hS : Schoenflies) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hBT : frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m) : CutSetsJ lam n m := by
  set J := Julia lam n m with hJd
  have hJc : IsClosed J := isClosed_frontier
  have hJord : ∀ F ∈ Comps J, IsJordanDomain F := fun F hF => by
    obtain ⟨E, rfl⟩ := (h.fatou F).1 hF; exact h.jordan E
  have hthree : ∀ x, ∀ F₁ ∈ Comps J, ∀ F₂ ∈ Comps J, ∀ F₃ ∈ Comps J, F₁ ≠ F₂ → F₁ ≠ F₃ → F₂ ≠ F₃ → x ∈ frontier F₁ → x ∈ frontier F₂ → x ∉ frontier F₃ := by
    intro x F₁ h1 F₂ h2 F₃ h3 h12 h13 h23 x1 x2 x3
    obtain ⟨E₁, rfl⟩ := (h.fatou _).1 h1
    obtain ⟨E₂, rfl⟩ := (h.fatou _).1 h2
    obtain ⟨E₃, rfl⟩ := (h.fatou _).1 h3
    have : x ∈ (∅ : Set Sph) := h.no_three E₁ E₂ E₃ (fun e => h12 (e ▸ rfl)) (fun e => h13 (e ▸ rfl)) (fun e => h23 (e ▸ rfl)) ▸ ⟨⟨x1, x2⟩, x3⟩
    exact this
  have hS' : ∀ P ⊆ J, P.Finite → SepData J P := fun P hP hf => ⟨hJc, hJord, hf, hP, fun x _ => hthree x⟩
  have htw : ∀ P, twice J P = P ∩ preCrit lam n m := by
    intro P; ext x
    refine and_congr_right fun _ => Iff.trans ?_ (h.double x)
    constructor
    · rintro ⟨F₁, h1, F₂, h2, h12, x1, x2⟩
      obtain ⟨E₁, rfl⟩ := (h.fatou _).1 h1
      obtain ⟨E₂, rfl⟩ := (h.fatou _).1 h2
      exact ⟨E₁, E₂, fun e => h12 (e ▸ rfl), x1, x2⟩
    · rintro ⟨E₁, E₂, h12, x1, x2⟩
      exact ⟨_, (h.fatou _).2 ⟨E₁, rfl⟩, _, (h.fatou _).2 ⟨E₂, rfl⟩, fun e => h12 (h.fatou_inj e), x1, x2⟩
  have ha : ∀ P ⊆ J, P.Finite → (CompsOf (J \ P)).Finite ∧ (CompsOf (J \ P)).ncard ≤ max 1 (P ∩ preCrit lam n m).ncard := fun P hP hf => by
    obtain ⟨h1, h2, -⟩ := comps_divide hS (hS' P hP hf)
    exact ⟨h1, htw P ▸ h2⟩
  have ha1 : ∀ P ⊆ J, P.Finite → (P ∩ preCrit lam n m).ncard ≤ 1 → IsPreconnected (J \ P) := fun P hP hf h1 => by
    obtain ⟨h2, h3⟩ := ha P hP hf
    exact (preconn_iff h2).2 (h3.trans (max_le le_rfl h1))
  have hb : ∀ P ⊆ J, 2 ≤ P.ncard → ((CompsOf (J \ P)).ncard = P.ncard ↔ ∃ E ∈ Comps J, ∃ E' ∈ Comps J, E ≠ E' ∧ P ⊆ frontier E ∩ frontier E') :=
    fun P hP h2 => comps_eq_iff hS (hS' P hP (finite_of_ncard_pos (by omega))) h2
  have hpair : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → (IsCutPair J x y ↔
      ∃ E ∈ Comps J, ∃ E' ∈ Comps J, E ≠ E' ∧ x ∈ frontier E ∧ y ∈ frontier E ∧ x ∈ frontier E' ∧ y ∈ frontier E') := by
    intro x hx y hy hxy
    have hP : ({x, y} : Set Sph) ⊆ J := by rintro _ (rfl | rfl) <;> assumption
    have hc : ({x, y} : Set Sph).ncard = 2 := ncard_pair hxy
    obtain ⟨h1, h2⟩ := ha _ hP (toFinite _)
    have h3 : (({x, y} : Set Sph) ∩ preCrit lam n m).ncard ≤ 2 := hc ▸ ncard_le_ncard inter_subset_left
    have h4 := hb _ hP hc.ge
    rw [hc] at h4
    have h5 : IsCutPair J x y ↔ (CompsOf (J \ {x, y})).ncard = 2 := by
      constructor
      · rintro ⟨-, -, -, h6⟩
        rw [preconn_iff h1] at h6
        have : max 1 (({x, y} : Set Sph) ∩ preCrit lam n m).ncard ≤ 2 := max_le (by norm_num) h3
        omega
      · intro h6
        exact ⟨hxy, hx, hy, fun h7 => by rw [preconn_iff h1] at h7; omega⟩
    rw [h5, h4]
    constructor
    · rintro ⟨E, hE, E', hE', hne, hs⟩
      exact ⟨E, hE, E', hE', hne, (hs (Or.inl rfl)).1, (hs (Or.inr rfl)).1, (hs (Or.inl rfl)).2, (hs (Or.inr rfl)).2⟩
    · rintro ⟨E, hE, E', hE', hne, h6, h7, h8, h9⟩
      refine ⟨E, hE, E', hE', hne, ?_⟩
      rintro _ (rfl | rfl)
      exacts [⟨h6, h8⟩, ⟨h7, h9⟩]
  have hBc : Bas lam n m ∈ Comps J := (h.fatou _).2 ⟨none, rfl⟩
  have hTc : Trap lam n m ∈ Comps J := (h.fatou _).2 ⟨some [], h.trap.symm⟩
  have hne : Bas lam n m ≠ Trap lam n m := fun e => by
    have : (none : Comp (n + m)) = some [] := h.fatou_inj (e.trans h.trap.symm)
    simp at this
  have hcl : ∀ F ∈ Comps J, ∀ F' ∈ Comps J, F ≠ F' → closure F ∩ closure F' = frontier F ∩ frontier F' := fun F hF F' hF' hne =>
    closure_inter_closure (comp_open hJc hF) (comp_open hJc hF') (comps_disjoint hF hF' hne)
  have hCrit : ((↑) '' Crit lam n m : Set Sph).ncard = n + m := by rw [← hBT, ← hcl _ hBc _ hTc hne]; exact h.c_BT
  have hCJ : ((↑) '' Crit lam n m : Set Sph) ⊆ J := by rw [← hBT]; exact inter_subset_left.trans (comp_frontier hJc hBc)
  -- two different components have at least `N` common boundary points only if they are `B` and `T`
  have hmax : ∀ F ∈ Comps J, ∀ F' ∈ Comps J, F ≠ F' → (frontier F ∩ frontier F').Finite ∧ ((frontier F ∩ frontier F').ncard < n + m ∨
      frontier F ∩ frontier F' = (↑) '' Crit lam n m) := by
    intro F hF F' hF' hFF
    rw [← hcl F hF F' hF' hFF]
    obtain ⟨E, rfl⟩ := (h.fatou _).1 hF
    obtain ⟨E', rfl⟩ := (h.fatou _).1 hF'
    have hEE : E ≠ E' := fun e => hFF (e ▸ rfl)
    by_cases h1 : E = none ∧ E' = some []
    · have e : closure (fam (Bas lam n m) U E) ∩ closure (fam (Bas lam n m) U E') = (↑) '' Crit lam n m := by
        rw [hcl _ hF _ hF' hFF, h1.1, h1.2]; change frontier (Bas lam n m) ∩ frontier (U []) = _; rw [h.trap, hBT]
      exact ⟨e ▸ finite_of_ncard_pos (by omega), Or.inr e⟩
    by_cases h2 : E = some [] ∧ E' = none
    · have e : closure (fam (Bas lam n m) U E) ∩ closure (fam (Bas lam n m) U E') = (↑) '' Crit lam n m := by
        rw [hcl _ hF _ hF' hFF, h2.1, h2.2]; change frontier (U []) ∩ frontier (Bas lam n m) = _; rw [h.trap, inter_comm, hBT]
      exact ⟨e ▸ finite_of_ncard_pos (by omega), Or.inr e⟩
    obtain ⟨h3, h4, h5⟩ := h.c_le E E' hEE h1 h2
    exact ⟨h3, Or.inl (h4.trans_lt h5)⟩
  have hunique : ∀ P : Set Sph, n + m ≤ P.ncard → ∀ F ∈ Comps J, ∀ F' ∈ Comps J, F ≠ F' → P ⊆ frontier F ∩ frontier F' → P = (↑) '' Crit lam n m := by
    intro P hP F hF F' hF' hFF hs
    obtain ⟨h1, h2 | h2⟩ := hmax F hF F' hF' hFF
    · have := ncard_le_ncard hs h1; omega
    · rw [h2] at hs h1; exact eq_of_subset_of_ncard_le hs (by omega) h1
  have hun : ∀ P ⊆ J, P.ncard = n + m → (CompsOf (J \ P)).ncard = n + m → P = (↑) '' Crit lam n m := by
    intro P hP h1 h2
    obtain ⟨E, hE, E', hE', hEE, hs⟩ := (hb P hP (by omega)).1 (h2.trans h1.symm)
    exact hunique P h1.ge E hE E' hE' hEE hs
  refine ⟨fun P hP hf _ => ha P hP hf, ha1, fun x hx => ha1 {x} (singleton_subset_iff.2 hx) (finite_singleton x) ?_, hb, hpair,
    ⟨hCJ, hCrit, ((hb _ hCJ (by omega)).2 ⟨_, hBc, _, hTc, hne, hBT.ge⟩).trans hCrit⟩, hun, fun P hP h1 h2 => ?_, fun x hx y hy hxy => ?_, fun P hP hc => ?_⟩
  · exact (ncard_le_ncard inter_subset_left (finite_singleton x)).trans (ncard_singleton x).le
  · have h3 := (ha P hP (finite_of_ncard_pos (by omega))).2
    have h4 := ncard_le_ncard (inter_subset_left : P ∩ preCrit lam n m ⊆ P) (finite_of_ncard_pos (by omega))
    have h5 : (CompsOf (J \ P)).ncard ≠ n + m := fun e => h2 (hun P hP h1 e)
    have : max 1 (P ∩ preCrit lam n m).ncard ≤ n + m := max_le (by omega) (by omega)
    change (CompsOf (J \ P)).ncard ≤ _
    omega
  · rw [hpair x (hCJ hx) y (hCJ hy) hxy]
    rw [← hBT] at hx hy
    exact ⟨_, hBc, _, hTc, hne, hx.1, hy.1, hx.2, hy.2⟩
  · -- cliques
    by_cases h3 : ∃ x ∈ P, ∃ y ∈ P, x ≠ y
    swap
    · push Not at h3
      have : P.encard ≤ 1 := encard_le_one_iff.2 fun a b ha hb => h3 a ha b hb
      have h4 : (1 : ℕ∞) < n + m := by exact_mod_cast (by omega : 1 < n + m)
      exact ⟨this.trans h4.le, fun h => absurd (h ▸ this) (not_le.2 h4)⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := h3
    by_cases h4 : P ⊆ {x, y}
    · have : P.encard ≤ 2 := (encard_le_encard h4).trans (encard_pair hxy).le
      have h5 : (2 : ℕ∞) < n + m := by exact_mod_cast (by omega : 2 < n + m)
      exact ⟨this.trans h5.le, fun h => absurd (h ▸ this) (not_le.2 h5)⟩
    obtain ⟨F, hF, F', hF', hFF, x1, y1, x2, y2⟩ := (hpair x (hP hx) y (hP hy) hxy).1 (hc x hx y hy hxy)
    have hsub : P ⊆ frontier F ∩ frontier F' := by
      intro z hz
      by_cases hzx : x = z
      · exact hzx ▸ ⟨x1, x2⟩
      obtain ⟨E, hE, E', hE', hEE, a1, a2, a3, a4⟩ := (hpair x (hP hx) z (hP hz) hzx).1 (hc x hx z hz hzx)
      have two : ∀ G ∈ Comps J, x ∈ frontier G → G = E ∨ G = E' := fun G hG hxG => by
        by_contra h; push Not at h
        exact hthree x E hE E' hE' G hG hEE h.1.symm h.2.symm a1 a3 hxG
      have hz : ∀ G, G = E ∨ G = E' → z ∈ frontier G := by rintro G (rfl | rfl) <;> assumption
      exact ⟨hz F (two F hF x1), hz F' (two F' hF' x2)⟩
    obtain ⟨h5, h6⟩ := hmax F hF F' hF' hFF
    have hPf := h5.subset hsub
    rw [← Set.Finite.cast_ncard_eq hPf]
    have h7 := ncard_le_ncard hsub h5
    refine ⟨?_, fun h => hunique P (by exact_mod_cast h.ge) F hF F' hF' hFF hsub⟩
    rcases h6 with h6 | h6
    · exact_mod_cast (h7.trans h6.le)
    · rw [h6, hCrit] at h7; exact_mod_cast h7

/-- **Proposition 6.2** for maps with (G) -/
theorem prop_6_2_G (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hSu : SullivanG) (hlam : lam ≠ 0) (hn : 2 ≤ n)
    (hm : 1 ≤ m) (h : HypG lam n m) : CutSetsJ lam n m := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨Φ, D⟩ := exists_discCoord hB hC hlam hn hm h.crit h.lc
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS h.crit
  let I := T.input D hlam hn hm hS h.crit
  exact (T.structureC D hlam hn hm hS h.crit (hSu hlam hn hm h)).cutSets hS hn hm
    (corollary_3_4 I.rays hlam hn hm I.range_γ I.range_δ h.crit)

/-- **Proposition 6.2** for MS maps -/
theorem prop_6_2_MS (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n)
    (hm : 1 ≤ m) (h : IsMS lam n m) : CutSetsJ lam n m := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨Φ, D⟩ := exists_discCoord_ms hB hM hNI hlam hn hm h.crit h.fin
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS h.crit
  let I := T.input D hlam hn hm hS h.crit
  exact (T.structureC D hlam hn hm hS h.crit (T.basin_compl D hlam hn hm hS h.crit hM hNI h.fin)).cutSets hS hn hm
    (corollary_3_4 I.rays hlam hn hm I.range_γ I.range_δ h.crit)

end Gasket
