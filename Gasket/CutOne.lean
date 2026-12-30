import Gasket.Delta
import Mathlib.Data.Set.Finite.List

/-!
# Proposition 6.2(b) for two points, first half: a cut pair lies on two common boundary curves

The article obtains this from Lemma 6.1 (plane topology). Here is a different proof inside `J`, from the cells `G_v(J)` and the
curves `γ`, `δ`: if two points `x ≠ y` do not lie on two common curves, then one can pass by `x` along the curves without meeting `y`.
-/

namespace Gasket

open Function Set Filter Topology GasketSystem

/-! ### Joining points by connected subsets -/

/-- `a` and `b` lie in a common connected subset of `Q` -/
def Con {X : Type*} [TopologicalSpace X] (Q : Set X) (a b : X) : Prop := ∃ C ⊆ Q, IsPreconnected C ∧ a ∈ C ∧ b ∈ C

namespace Con
variable {X : Type*} [TopologicalSpace X] {Q : Set X} {a b c : X}

theorem symm (h : Con Q a b) : Con Q b a := by obtain ⟨C, h1, h2, h3, h4⟩ := h; exact ⟨C, h1, h2, h4, h3⟩
theorem trans (h : Con Q a b) (h' : Con Q b c) : Con Q a c := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  obtain ⟨C', h1', h2', h3', h4'⟩ := h'
  exact ⟨C ∪ C', union_subset h1 h1', h2.union b h4 h3' h2', Or.inl h3, Or.inr h4'⟩
theorem left (h : Con Q a b) : a ∈ Q := by obtain ⟨C, h1, -, h3, -⟩ := h; exact h1 h3
theorem right (h : Con Q a b) : b ∈ Q := h.symm.left

theorem isPreconnected_class (a : X) : IsPreconnected {p | Con Q a p} := by
  refine isPreconnected_of_forall a fun p hp => ?_
  obtain ⟨C, h1, h2, h3, h4⟩ := hp
  exact ⟨C, fun q hq => ⟨C, h1, h2, h3, hq⟩, h3, h4, h2⟩

end Con

/-- repeated multiplication by `n` separates angles -/
theorem expand {n N : ℕ} (hn : 2 ≤ n) (hnN : n + 1 ≤ N) {t : UnitAddCircle} (h : ∀ k : ℕ, ‖n ^ k • t‖ < 1 / N) : t = 0 := by
  by_contra hne
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnN' : (n : ℝ) + 1 ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle : (n : ℝ) / N ≤ 1 - 1 / N := by rw [div_le_iff₀ hNpos]; field_simp; linarith
  have hNi : (0 : ℝ) < 1 / N := by positivity
  have key : ∀ k : ℕ, ‖n ^ k • t‖ = (n : ℝ) ^ k * ‖t‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have c1 := h k
      have c2 := h (k + 1)
      have e : n ^ (k + 1) • t = n • (n ^ k • t) := by rw [← mul_nsmul', ← pow_succ']
      have hlt : (n : ℝ) * ‖n ^ k • t‖ < n / N := by
        calc _ < (n : ℝ) * (1 / N) := mul_lt_mul_of_pos_left c1 hn0
          _ = n / N := by ring
      have hnorm := norm_nsmul_eq (t := n ^ k • t) (n := n) (by linarith)
      rw [e, hnorm] at c2
      rw [e, hnorm]
      rcases min_lt_iff.mp c2 with h' | h'
      · rw [min_eq_left (by linarith), ih]; ring
      · exfalso; linarith
  have hd : 0 < ‖t‖ := norm_pos_iff.2 hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖t‖) (by exact_mod_cast hn : (1 : ℝ) < n)
  have h1 := h k
  rw [key k] at h1
  have h2 : 1 < (n : ℝ) ^ k * ‖t‖ := by rwa [div_lt_iff₀ hd] at hk
  have h3 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; linarith
  linarith

set_option linter.unusedSectionVars false

namespace GasketSystem

variable {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m)

theorem mem_cell_iff {v : List (ZMod N)} {x : J} : x ∈ range (S.G v) ↔ S.G v (S.R^[v.length] x) = x :=
  ⟨fun ⟨y, hy⟩ => by rw [← hy, S.R_iter_G], fun h => ⟨_, h⟩⟩

theorem cell_drop {u v : List (ZMod N)} {x : J} (h : x ∈ range (S.G (u ++ v))) : S.R^[u.length] x ∈ range (S.G v) ∧ x ∈ range (S.G u) := by
  obtain ⟨y, rfl⟩ := h
  rw [S.G_append, S.R_iter_G]; exact ⟨⟨y, rfl⟩, ⟨_, rfl⟩⟩

/-- two cells of the same level with a common point: this is a contact point at the level where the words split -/
theorem cell_split {v v' : List (ZMod N)} (hl : v.length = v'.length) (hne : v ≠ v') {x : J} (h : x ∈ range (S.G v))
    (h' : x ∈ range (S.G v')) : ∃ v₀ j j' u u', v = v₀ ++ j :: u ∧ v' = v₀ ++ j' :: u' ∧ S.R^[v₀.length] x ∈ range S.c := by
  induction v generalizing v' x with
  | nil => cases v' with
    | nil => exact absurd rfl hne
    | cons => simp at hl
  | cons a v ih => cases v' with
    | nil => simp at hl
    | cons a' v' =>
      by_cases haa : a = a'
      · subst haa
        obtain ⟨p, rfl⟩ := h
        obtain ⟨p', hp'⟩ := h'
        have h2 : S.G v' p' = S.G v p := by
          have := congrArg S.R hp'; rwa [G_cons, G_cons, S.R_g, S.R_g] at this
        obtain ⟨v₀, j, j', u, u', e1, e2, e3⟩ := ih (by simpa using hl) (fun h => hne (by rw [h])) ⟨p, rfl⟩ ⟨p', h2⟩
        refine ⟨a :: v₀, j, j', u, u', by rw [e1]; rfl, by rw [e2]; rfl, ?_⟩
        rw [List.length_cons, iterate_succ_apply, G_cons, S.R_g]; exact e3
      · obtain ⟨p, rfl⟩ := h
        obtain ⟨p', hp'⟩ := h'
        exact ⟨[], a, a', v, v', rfl, rfl, S.inter_crit haa ⟨_, rfl⟩ ⟨_, hp'⟩⟩

include S in
theorem finite_level (k : ℕ) : {v : List (ZMod N) | v.length = k}.Finite := by
  have := S.neZero; exact List.finite_length_eq _ k

include S in
theorem finite_dep (k : ℕ) : {F : Comp N | dep F ≤ k}.Finite := by
  have := S.neZero
  refine (((List.finite_length_lt (ZMod N) k).image some).insert none).subset fun F hF => ?_
  cases F with
  | none => exact Or.inl rfl
  | some w => exact Or.inr ⟨w, by have : dep (some w) ≤ k := hF; simpa [dep, Nat.succ_le_iff] using this, rfl⟩

/-- every point with `R^k(p) ∈ β` lies on a curve of depth at most `k` -/
theorem exists_bd {k : ℕ} {p : J} (h : S.R^[k] p ∈ S.β) : ∃ F : Comp N, dep F ≤ k ∧ p ∈ S.bd F := by
  rcases (S.pre_iter_β k p).1 h with h | ⟨i, hi, h⟩
  · exact ⟨none, Nat.zero_le _, h⟩
  · obtain ⟨w, hw, h2⟩ := S.G_cover i p
    exact ⟨some w, by simp only [dep]; omega, ⟨_, h, h2⟩⟩

theorem exists_crit_notMem (P : Set J) (hP : P.Finite) (h2 : P.ncard ≤ 2) (w : List (ZMod N)) : ∃ z ∈ S.K w, z ∉ P := by
  by_contra h; push Not at h
  have h1 := ncard_le_ncard (show S.K w ⊆ P from h) hP
  rw [S.ncard_K] at h1; have := S.N_ge; omega

section Top
variable [TopologicalSpace J] [T2Space J] [CompactSpace J]

/-- **Attaching the curves**: if the rest of every curve lies in one connected subset of the complement of `P` (at most two points), then
the complement of `P` is connected, because every curve has three corners on curves of smaller depth, and the curves are dense. -/
theorem compl_preconnected (hden : ∀ x : J, x ∈ closure (⋃ k, {y | S.R^[k] y ∈ S.β})) {P : Set J} (hP : P.Finite) (h2 : P.ncard ≤ 2)
    (h : ∀ E : Comp N, ∀ a ∈ S.bd E \ P, ∀ b ∈ S.bd E \ P, Con Pᶜ a b) : IsPreconnected Pᶜ := by
  obtain ⟨c₀, hc₀, hcP⟩ := S.exists_crit_notMem P hP h2 []
  have hc₀β : c₀ ∈ S.β := by
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hc₀; exact S.c_mem_β i
  have key : ∀ k, ∀ E : Comp N, dep E ≤ k → ∀ p ∈ S.bd E \ P, Con Pᶜ c₀ p := by
    intro k
    induction k with
    | zero =>
      intro E hE p hp
      cases E with
      | none => exact h none _ ⟨hc₀β, hcP⟩ _ hp
      | some w => simp [dep] at hE
    | succ k ih =>
      intro E hE p hp
      cases E with
      | none => exact h none _ ⟨hc₀β, hcP⟩ _ hp
      | some w =>
        obtain ⟨z, hz, hzP⟩ := S.exists_crit_notMem P hP h2 w
        have hz1 : z ∈ S.bd (some w) := (S.mem_K_iff.1 hz).1
        have hz2 : S.R^[w.length] z ∈ S.β := by
          obtain ⟨i, hi⟩ := (S.mem_K_iff.1 hz).2
          rw [← hi]; exact S.c_mem_β i
        obtain ⟨F, hF, hzF⟩ := S.exists_bd hz2
        have : dep (some w) ≤ k + 1 := hE
        simp only [dep] at this
        exact (ih F (by omega) z ⟨hzF, hzP⟩).trans (h (some w) z ⟨hz1, hzP⟩ p hp)
  refine (Con.isPreconnected_class c₀).subset_closure (fun p hp => hp.right) fun x hx => ?_
  rw [mem_closure_iff]
  intro O hO hxO
  obtain ⟨p, ⟨hpO, hpP⟩, hp⟩ := mem_closure_iff.1 (hden x) (O ∩ Pᶜ) (hO.inter hP.isClosed.isOpen_compl) ⟨hxO, hx⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hp
  obtain ⟨F, hF, hpF⟩ := S.exists_bd hk
  exact ⟨p, hpO, key _ F hF p ⟨hpF, hpP⟩⟩

variable (hg : ∀ j, Continuous (S.g j)) (hR : Continuous S.R)
include hg

theorem G_cont (w : List (ZMod N)) : Continuous (S.G w) := by
  induction w with
  | nil => exact continuous_id
  | cons j w ih => exact (hg j).comp ih

theorem isClosed_cell (w : List (ZMod N)) : IsClosed (range (S.G w)) := (isCompact_range (S.G_cont hg w)).isClosed

/-- near `x` there are only cells which contain `x` -/
theorem near_cell (k : ℕ) (x : J) : ∀ᶠ y in 𝓝 x, ∀ v : List (ZMod N), v.length = k → y ∈ range (S.G v) → x ∈ range (S.G v) := by
  have : ∀ᶠ y in 𝓝 x, ∀ v ∈ {v : List (ZMod N) | v.length = k}, y ∈ range (S.G v) → x ∈ range (S.G v) := by
    rw [eventually_all_finite (S.finite_level k)]
    intro v _
    by_cases h : x ∈ range (S.G v)
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(S.isClosed_cell hg v).isOpen_compl.mem_nhds h] with y hy h' using absurd h' hy
  exact this

theorem nhds_cell {v : List (ZMod N)} {z : J} (hz : ∀ k, S.R^[k] z ∉ range S.c) (h : z ∈ range (S.G v)) : range (S.G v) ∈ 𝓝 z := by
  filter_upwards [S.near_cell hg v.length z] with y hy
  obtain ⟨v', hv', h'⟩ := S.G_cover v.length y
  have h1 := hy v' hv' ⟨_, h'⟩
  by_cases hvv : v = v'
  · subst hvv; exact ⟨_, h'⟩
  · obtain ⟨v₀, -, -, -, -, -, -, h2⟩ := S.cell_split hv'.symm hvv h h1
    exact absurd h2 (hz _)

end Top

end GasketSystem

/-! ### The curves -/

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

theorem c_iter_notMem (i : ZMod N) (k : ℕ) : A.toSystem.R^[k] (A.toSystem.R (A.c i)) ∉ range A.toSystem.c := by
  rw [← iterate_succ_apply]; exact A.toSystem.norel (k + 1) (by omega) i

/-- the sectors at a corner -/
theorem corner_index {i j : ZMod N} (h : A.c i ∈ range (A.g j)) : j = i ∨ i = j + 1 := by
  have h1 : A.c i ∈ range (A.g j) ∩ range A.γ := ⟨h, ⟨_, rfl⟩⟩
  rw [A.arc_β] at h1
  obtain ⟨s, hs, h2⟩ := h1
  have h3 := A.γ_inj h2
  rw [add_assoc, add_right_inj] at h3
  have hN := N_pos (N := N)
  rcases arc_overlap N (i := j) (j := i) (t := 0) hs ⟨le_rfl, by positivity⟩ (by rw [h3, AddCircle.coe_zero, add_zero]) with h | h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
  · exact absurd h.2.1 (by positivity)

section Top
variable [TopologicalSpace J] [T2Space J] [CompactSpace J] (hγ : Continuous A.γ) (hδ : Continuous A.δ)
  (hg : ∀ j, Continuous (A.g j)) (hR : Continuous A.R) (hden : ∀ x : J, x ∈ closure (⋃ k, {y | A.toSystem.R^[k] y ∈ A.toSystem.β}))

include hγ hδ hg in
theorem param (E : Comp N) : ∃ e : UnitAddCircle → J, Continuous e ∧ Injective e ∧ range e = A.toSystem.bd E := by
  cases E with
  | none => exact ⟨A.γ, hγ, A.γ_inj, rfl⟩
  | some w => exact ⟨A.toSystem.G w ∘ A.δ, (A.toSystem.G_cont hg w).comp hδ, (A.toSystem.G_injective w).comp A.δ_inj, range_comp _ _⟩

omit [CompactSpace J] [NeZero N] in
/-- a Jordan curve without one point is connected -/
theorem circle_minus {e : UnitAddCircle → J} (he : Continuous e) (hi : Injective e) (x : J) : IsPreconnected (range e \ {x}) := by
  by_cases hx : x ∈ range e
  · obtain ⟨a, rfl⟩ := hx
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a
    have : range e \ {e (α : UnitAddCircle)} = (fun s : ℝ => e (s : UnitAddCircle)) '' Ioo α (α + 1) := by
      ext p; constructor
      · rintro ⟨⟨t, rfl⟩, ht⟩
        obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico α (α + 1), (s : UnitAddCircle) = t := by
          have := (AddCircle.coe_image_Ico_eq (1 : ℝ) α).symm ▸ mem_univ t; exact this
        refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => ht (by rw [h]; rfl), hs.2⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨⟨_, rfl⟩, fun h => ?_⟩
        have h1 : (s : UnitAddCircle) = (α : UnitAddCircle) := hi h
        have h2 : ((s - α : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h1, sub_self]
        have := coe_small h2 (by linarith [hs.1]) (by linarith [hs.2])
        linarith [hs.1]
    change IsPreconnected (range e \ {e (α : UnitAddCircle)})
    rw [this]
    exact isPreconnected_Ioo.image _ (he.comp (AddCircle.continuous_mk' 1)).continuousOn
  · rw [sdiff_singleton_eq_self hx]; exact isPreconnected_range he

include hγ hδ hg hden

/-- `J` has no cut points -/
theorem no_cut_point (x : J) : IsPreconnected ({x}ᶜ : Set J) := by
  refine A.toSystem.compl_preconnected hden (finite_singleton x) (by rw [ncard_singleton]; omega) fun E a ha b hb => ?_
  obtain ⟨e, he, hi, hr⟩ := A.param hγ hδ hg E
  exact ⟨A.toSystem.bd E \ {x}, fun p hp => hp.2, hr ▸ circle_minus he hi x, ha, hb⟩

theorem cell_minus (v : List (ZMod N)) (x : J) : IsPreconnected (range (A.toSystem.G v) \ {x}) := by
  by_cases hx : x ∈ range (A.toSystem.G v)
  · obtain ⟨p, rfl⟩ := hx
    have : range (A.toSystem.G v) \ {A.toSystem.G v p} = A.toSystem.G v '' {p}ᶜ := by
      ext q; constructor
      · rintro ⟨⟨t, rfl⟩, ht⟩; exact ⟨t, fun h => ht (by rw [show t = p from h]; rfl), rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, rfl⟩, fun h => ht (A.toSystem.G_injective v h)⟩
    rw [this]; exact (A.no_cut_point hγ hδ hg hden p).image _ (A.toSystem.G_cont hg v).continuousOn
  · rw [sdiff_singleton_eq_self hx, ← image_univ]
    have h1 : IsPreconnected (univ : Set J) := by
      have := A.toSystem.compl_preconnected hden (P := ∅) finite_empty (by simp) fun E a ha b hb => by
        obtain ⟨e, he, -, hr⟩ := A.param hγ hδ hg E
        exact ⟨A.toSystem.bd E, by simp, hr ▸ isPreconnected_range he, ha.1, hb.1⟩
      rwa [compl_empty] at this
    exact h1.image _ (A.toSystem.G_cont hg v).continuousOn

omit hden hδ hγ
include hR

/-- near a corner, both curves enter every cell which contains the corner -/
theorem near_corner (hγ : Continuous A.γ) (hδ : Continuous A.δ) {i j : ZMod N} {u : List (ZMod N)} (h : A.c i ∈ range (A.toSystem.G (j :: u)))
    {D : Set J} (hD : D = range A.γ ∨ D = range A.δ) {O : Set J} (hO : O ∈ 𝓝 (A.c i)) :
    ∃ q ∈ D, q ∈ O ∧ q ≠ A.c i ∧ q ∈ range (A.toSystem.G (j :: u)) := by
  have hN := N_pos (N := N)
  have hN1 : (1 : ℝ) / N < 1 := by
    rw [div_lt_one hN]; exact_mod_cast (by have := A.toSystem.N_ge; omega : 1 < N)
  have hsm : ∀ s : ℝ, 0 < s → s ≤ 1 / N → (s : UnitAddCircle) ≠ 0 := fun s h0 h1 h => h0.ne' (coe_small h (by linarith) (by linarith))
  have hc : Continuous fun s : ℝ => (s : UnitAddCircle) := AddCircle.continuous_mk' 1
  have hang : ∀ s : ℝ, ang N j + ((1 / N - s : ℝ) : UnitAddCircle) = ang N (j + 1) - (s : UnitAddCircle) := fun s => by
    rw [ang_add, ang_one', AddCircle.coe_sub]; abel
  obtain ⟨f, hf, hf0, hf1⟩ : ∃ f : ℝ → J, Continuous f ∧ f 0 = A.c i ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / N → f s ∈ D ∧ f s ≠ A.c i ∧ f s ∈ range (A.g j) := by
    rcases A.corner_index (j := j) ⟨_, h.choose_spec⟩ with rfl | rfl
    · rcases hD with rfl | rfl
      · refine ⟨fun s => A.γ (A.θ₀ + ang N j + (s : UnitAddCircle)), hγ.comp (continuous_const.add hc), by simp [c], fun s h0 h1 => ⟨⟨_, rfl⟩, ?_, ?_⟩⟩
        · intro h; have := A.γ_inj h; rw [add_eq_left] at this; exact hsm s h0 h1 this
        · exact ((A.arc_β j).symm ▸ ⟨s, ⟨h0.le, h1⟩, rfl⟩ : A.γ (A.θ₀ + ang N j + (s : UnitAddCircle)) ∈ range (A.g j) ∩ range A.γ).1
      · refine ⟨fun s => A.δ (A.t₀ - ang N j - (s : UnitAddCircle)), hδ.comp (continuous_const.sub hc), by simp [c, A.corner], fun s h0 h1 => ⟨⟨_, rfl⟩, ?_, ?_⟩⟩
        · intro h; have := A.δ_inj (h.trans (A.corner j)); rw [sub_eq_self] at this; exact hsm s h0 h1 this
        · exact ((A.arc_τ j).symm ▸ ⟨s, ⟨h0.le, h1⟩, rfl⟩ : A.δ (A.t₀ - ang N j - (s : UnitAddCircle)) ∈ range (A.g j) ∩ range A.δ).1
    · rcases hD with rfl | rfl
      · refine ⟨fun s => A.γ (A.θ₀ + ang N (j + 1) - (s : UnitAddCircle)), hγ.comp (continuous_const.sub hc), by simp [c], fun s h0 h1 => ⟨⟨_, rfl⟩, ?_, ?_⟩⟩
        · intro h; have := A.γ_inj h; rw [sub_eq_self] at this; exact hsm s h0 h1 this
        · have := ((A.arc_β j).symm ▸ ⟨1 / N - s, ⟨by linarith, by linarith⟩, rfl⟩ : A.γ (A.θ₀ + ang N j + ((1 / N - s : ℝ) : UnitAddCircle)) ∈ range (A.g j) ∩ range A.γ).1
          rwa [add_assoc, hang, ← add_sub_assoc] at this
      · refine ⟨fun s => A.δ (A.t₀ - ang N (j + 1) + (s : UnitAddCircle)), hδ.comp (continuous_const.add hc), by simp [c, A.corner], fun s h0 h1 => ⟨⟨_, rfl⟩, ?_, ?_⟩⟩
        · intro h; have := A.δ_inj (h.trans (A.corner _)); rw [add_eq_left] at this; exact hsm s h0 h1 this
        · have := ((A.arc_τ j).symm ▸ ⟨1 / N - s, ⟨by linarith, by linarith⟩, rfl⟩ : A.δ (A.t₀ - ang N j - ((1 / N - s : ℝ) : UnitAddCircle)) ∈ range (A.g j) ∩ range A.δ).1
          rwa [sub_sub, hang, sub_sub_eq_add_sub, add_sub_right_comm] at this
  have hz : A.toSystem.R (A.c i) ∈ range (A.toSystem.G u) := (A.toSystem.cell_drop (u := [j]) h).1
  have hu := A.toSystem.nhds_cell hg (A.c_iter_notMem i) hz
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, f s ∈ O := hf.continuousAt (by rw [hf0]; exact hO)
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, A.R (f s) ∈ range (A.toSystem.G u) := (hR.comp hf).continuousAt (by rw [comp_apply, hf0]; exact hu)
  have h3 : ∀ᶠ s : ℝ in 𝓝 0, s ≤ 1 / N := Iic_mem_nhds (by positivity)
  obtain ⟨s, ⟨h4, h5, h6⟩, h7⟩ := (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨a1, a2, p, hp⟩ := hf1 s h7 h6
  obtain ⟨q, hq⟩ := h5
  refine ⟨f s, a1, h4, a2, q, ?_⟩
  rw [G_cons, hq, ← hp]
  change A.g j (A.R (A.g j p)) = _
  rw [A.R_g]

/-- every curve through a contact point enters both cells -/
theorem contact_enters (hγ : Continuous A.γ) (hδ : Continuous A.δ) {v₀ u : List (ZMod N)} {j : ZMod N} {x : J}
    (hx : x ∈ range (A.toSystem.G (v₀ ++ j :: u))) (hc : A.toSystem.R^[v₀.length] x ∈ range A.toSystem.c) {E : Comp N}
    (hE : x ∈ A.toSystem.bd E) : ∃ p ∈ A.toSystem.bd E, p ≠ x ∧ p ∈ range (A.toSystem.G (v₀ ++ j :: u)) := by
  obtain ⟨h1, h2⟩ := A.toSystem.cell_drop hx
  obtain ⟨i, hi⟩ := hc
  have hxi : A.toSystem.G v₀ (A.c i) = x := by rw [← A.toSystem.mem_cell_iff.1 h2, ← hi]; rfl
  have hi' : A.c i ∈ range (A.toSystem.G (j :: u)) := by rw [← hi] at h1; exact h1
  have hGc := A.toSystem.G_cont hg v₀
  by_cases hEv : E = some v₀
  · obtain ⟨q, hq1, -, hq3, ⟨p, hp⟩⟩ := A.near_corner hg hR hγ hδ hi' (Or.inr rfl) univ_mem
    refine ⟨A.toSystem.G v₀ q, by rw [hEv]; exact ⟨q, hq1, rfl⟩, fun h => hq3 (A.toSystem.G_injective v₀ (h.trans hxi.symm)), p, ?_⟩
    rw [A.toSystem.G_append, hp]
  · have hxv : x ∈ A.toSystem.bd (some v₀) := ⟨A.c i, A.toSystem.c_mem_τ i, hxi⟩
    obtain ⟨hd, k, hk1, hk2⟩ := A.toSystem.contact_level hEv hE hxv
    have hkv : k = v₀.length := A.toSystem.level_unique hk2 ⟨i, hi⟩
    -- near `x` there are only curves through `x`
    have hnear : ∀ᶠ y in 𝓝 x, ∀ F ∈ {F : Comp N | dep F ≤ v₀.length}, y ∈ A.toSystem.bd F → x ∈ A.toSystem.bd F := by
      rw [eventually_all_finite (A.toSystem.finite_dep _)]
      intro F _
      by_cases h : x ∈ A.toSystem.bd F
      · exact Eventually.of_forall fun _ _ => h
      · obtain ⟨e, he, -, hr⟩ := A.param hγ hδ hg F
        have hcl : IsClosed (A.toSystem.bd F) := hr ▸ (isCompact_range he).isClosed
        filter_upwards [hcl.isOpen_compl.mem_nhds h] with y hy h' using absurd h' hy
    have hO := hGc.continuousAt (x := A.c i) (by rw [hxi]; exact hnear)
    obtain ⟨q, hq1, hq2, hq3, ⟨p, hp⟩⟩ := A.near_corner hg hR hγ hδ hi' (Or.inl rfl) hO
    have hRk : A.toSystem.R^[v₀.length] (A.toSystem.G v₀ q) ∈ A.toSystem.β := by rw [A.toSystem.R_iter_G]; exact hq1
    obtain ⟨F, hF, hpF⟩ := A.toSystem.exists_bd hRk
    have hxF := hq2 F hF hpF
    have hFE : F = E := by
      by_contra hne
      exact A.toSystem.no_three hne (fun h => by rw [h] at hF; simp [dep] at hF) hEv hxF hE hxv
    refine ⟨A.toSystem.G v₀ q, hFE ▸ hpF, fun h => hq3 (A.toSystem.G_injective v₀ (h.trans hxi.symm)), p, ?_⟩
    rw [A.toSystem.G_append, hp]

omit [TopologicalSpace J] [T2Space J] [CompactSpace J] hg hR in
/-- two different points of `β` lie in different cells of some level -/
theorem separate_β {a b : UnitAddCircle} (hab : a ≠ b) : ∃ r, ∀ v : List (ZMod N), v.length = r →
    ¬ (A.γ a ∈ range (A.toSystem.G v) ∧ A.γ b ∈ range (A.toSystem.G v)) := by
  by_contra hcon; push Not at hcon
  have hN := N_pos (N := N)
  have hit : ∀ (k : ℕ) (θ : UnitAddCircle), A.toSystem.R^[k] (A.γ θ) = A.γ (n ^ k • θ) := by
    intro k θ
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih]; change A.R _ = _; rw [A.R_γ, ← mul_nsmul', ← pow_succ']
  have hlev : ∀ k, ‖n ^ k • (a - b)‖ < 1 / N ∨ A.toSystem.R^[k] (A.γ a) ∈ range A.toSystem.c := by
    intro k
    obtain ⟨v, hv, h1, h2⟩ := hcon (k + 1)
    obtain ⟨v₀, j, rfl⟩ : ∃ v₀ j, v = v₀ ++ [j] := by
      have hne : v ≠ [] := by rintro rfl; simp at hv
      exact ⟨v.dropLast, v.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hvk : v₀.length = k := by simpa using hv
    have h3 := (A.toSystem.cell_drop h1).1
    have h4 := (A.toSystem.cell_drop h2).1
    rw [hvk] at h3 h4
    have h5 : A.γ (n ^ k • a) ∈ range (A.g j) ∩ range A.γ := ⟨by obtain ⟨p, hp⟩ := h3; exact ⟨p, hp.trans (hit k a)⟩, ⟨_, rfl⟩⟩
    have h6 : A.γ (n ^ k • b) ∈ range (A.g j) ∩ range A.γ := ⟨by obtain ⟨p, hp⟩ := h4; exact ⟨p, hp.trans (hit k b)⟩, ⟨_, rfl⟩⟩
    rw [A.arc_β] at h5 h6
    obtain ⟨s, hs, h5⟩ := h5
    obtain ⟨t, ht, h6⟩ := h6
    have e : n ^ k • (a - b) = ((s - t : ℝ) : UnitAddCircle) := by
      rw [nsmul_sub, ← A.γ_inj h5, ← A.γ_inj h6, AddCircle.coe_sub]; abel
    have hN1 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hN]; exact_mod_cast (by have := A.toSystem.N_ge; omega : 1 ≤ N)
    have habs : |s - t| ≤ 1 / N := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    rcases habs.lt_or_eq with h | h
    · left; rw [e, norm_coe_of_abs (habs.trans hN1)]; exact (min_le_left _ _).trans_lt h
    · right
      rw [hit, ← h5]
      rcases abs_choice (s - t) with h' | h'
      · have : s = 1 / N := by rw [h'] at h; linarith [hs.2, ht.1]
        exact ⟨j + 1, by change A.γ _ = A.γ _; rw [this, ← ang_one', add_assoc, ← ang_add]⟩
      · have : s = 0 := by rw [h'] at h; linarith [hs.1, ht.2]
        exact ⟨j, by change A.γ _ = A.γ _; rw [this, AddCircle.coe_zero, add_zero]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ k, i₀ ≤ k → ‖n ^ k • (a - b)‖ < 1 / N := by
    by_cases h : ∃ k, A.toSystem.R^[k] (A.γ a) ∈ range A.toSystem.c
    · obtain ⟨k₀, h₀⟩ := h
      refine ⟨k₀ + 1, fun k hk => (hlev k).resolve_right fun h' => ?_⟩
      have := A.toSystem.level_unique h₀ h'; omega
    · push Not at h
      exact ⟨0, fun k _ => (hlev k).resolve_right (h k)⟩
  have h0 : n ^ i₀ • (a - b) = 0 := expand A.hn (by have := A.hN; have := A.hm; omega : n + 1 ≤ N) fun k => by
    rw [← mul_nsmul', ← pow_add]; exact hi₀ _ (Nat.le_add_left _ _)
  obtain ⟨v, hv, h1, h2⟩ := hcon i₀
  refine hab (A.γ_inj ?_)
  rw [← A.toSystem.mem_cell_iff.1 h1, ← A.toSystem.mem_cell_iff.1 h2, hv, hit, hit]
  rw [nsmul_sub, sub_eq_zero] at h0; rw [h0]

omit [TopologicalSpace J] [T2Space J] [CompactSpace J] hg hR in
/-- two different points of one curve lie in different cells of some level -/
theorem separate {E : Comp N} {x y : J} (hx : x ∈ A.toSystem.bd E) (hy : y ∈ A.toSystem.bd E) (hxy : x ≠ y) :
    ∃ r, ∀ v : List (ZMod N), v.length = r → ¬ (x ∈ range (A.toSystem.G v) ∧ y ∈ range (A.toSystem.G v)) := by
  obtain ⟨a, ha⟩ : A.toSystem.R^[dep E] x ∈ range A.γ := A.toSystem.bd_subset le_rfl hx
  obtain ⟨b, hb⟩ : A.toSystem.R^[dep E] y ∈ range A.γ := A.toSystem.bd_subset le_rfl hy
  by_cases hab : a = b
  · refine ⟨dep E, fun v hv ⟨h1, h2⟩ => hxy ?_⟩
    rw [← A.toSystem.mem_cell_iff.1 h1, ← A.toSystem.mem_cell_iff.1 h2, hv, ← ha, ← hb, hab]
  · obtain ⟨r, hr⟩ := A.separate_β hab
    refine ⟨dep E + r, fun v hv ⟨h1, h2⟩ => ?_⟩
    have e : v = v.take (dep E) ++ v.drop (dep E) := (List.take_append_drop _ _).symm
    have hl : (v.take (dep E)).length = dep E := by rw [List.length_take]; omega
    rw [e] at h1 h2
    have h3 := (A.toSystem.cell_drop h1).1
    have h4 := (A.toSystem.cell_drop h2).1
    rw [hl] at h3 h4
    exact hr (v.drop (dep E)) (by rw [List.length_drop]; omega) ⟨ha ▸ h3, hb ▸ h4⟩

/-- **Proposition 6.2(b)** for two points, "only if" -/
theorem cut_only_if (hγ : Continuous A.γ) (hδ : Continuous A.δ)
    (hden : ∀ x : J, x ∈ closure (⋃ k, {y | A.toSystem.R^[k] y ∈ A.toSystem.β})) {x y : J} (hxy : x ≠ y) (hcut : CutPair x y) :
    ∃ E E' : Comp N, E ≠ E' ∧ x ∈ A.toSystem.bd E ∧ y ∈ A.toSystem.bd E ∧ x ∈ A.toSystem.bd E' ∧ y ∈ A.toSystem.bd E' := by
  by_contra hcon
  have hno : ∀ E E' : Comp N, E' ≠ E → x ∈ A.toSystem.bd E → y ∈ A.toSystem.bd E → x ∈ A.toSystem.bd E' → y ∉ A.toSystem.bd E' :=
    fun E E' h h1 h2 h3 h4 => hcon ⟨E, E', h.symm, h1, h2, h3, h4⟩
  refine hcut (A.toSystem.compl_preconnected hden (toFinite _) (ncard_pair hxy).le fun E a ha b hb => ?_)
  obtain ⟨e, he, hi, hr⟩ := A.param hγ hδ hg E
  by_cases hyE : y ∈ A.toSystem.bd E
  swap
  · exact ⟨A.toSystem.bd E \ {x}, fun p hp h => h.elim hp.2 fun h => hyE (h ▸ hp.1), hr ▸ circle_minus he hi x,
      ⟨ha.1, fun h => ha.2 (Or.inl h)⟩, ⟨hb.1, fun h => hb.2 (Or.inl h)⟩⟩
  by_cases hxE : x ∈ A.toSystem.bd E
  swap
  · exact ⟨A.toSystem.bd E \ {y}, fun p hp h => h.elim (fun h => hxE (h ▸ hp.1)) hp.2, hr ▸ circle_minus he hi y,
      ⟨ha.1, fun h => ha.2 (Or.inr h)⟩, ⟨hb.1, fun h => hb.2 (Or.inr h)⟩⟩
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
    have hyE' := hno E E' hE' hxE hyE hxE'
    obtain ⟨p₁, h1, h2, h3⟩ := A.contact_enters hg hR hγ hδ hx hc hxE'
    obtain ⟨p₂, h1', h2', h3'⟩ := A.contact_enters hg hR hγ hδ hx' hc hxE'
    obtain ⟨e', he', hi', hr'⟩ := A.param hγ hδ hg E'
    have hmid : Con ({x, y}ᶜ : Set J) p₁ p₂ := ⟨A.toSystem.bd E' \ {x}, fun t ht h => h.elim ht.2 fun h => hyE' (h ▸ ht.1),
      hr' ▸ circle_minus he' hi' x, ⟨h1, h2⟩, ⟨h1', h2'⟩⟩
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

end Top

end AngleData

end Gasket
