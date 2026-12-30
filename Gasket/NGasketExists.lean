import Gasket.Unconditional

/-!
# The `N`-gaskets exist; Proposition 8.12 in full

For `N ≥ 3` and `N₂, N₃, N₂ + N₃ ≠ 0` in `ℤ/N` there is a compact metric space with the properties in `IsNGasket`: the quotient of the space of sequences by
the relation which glues `i (i+N₃)^∞` and `(i+1) (i+1-N₂)^∞`, also after a common beginning. The metric is the largest one for which two points which
lie in the same piece of level `k`, or in two pieces of level `k` with a common point, have distance at most `r^k` (`Cor.T`, `Cor.pre`); the maps `ψ_i`
are contractions for it by construction, and the lemma on chains in Mathlib (`le_two_mul_dist_ofPreNNDist`) shows that it separates points.
-/

namespace Gasket

open Function Set Topology Filter
open scoped NNReal

/-- maps `ψ_i` whose images meet only in images of the corners `Y`: `ψ_i(F)` and `ψ_j(F)` have a common point exactly if `i`, `j` are adjacent, and then
it is `ψ_i(Y_{l i j}) = ψ_j(Y_{l j i})` -/
structure Cor {ι F : Type*} (ψ : ι → F → F) (Y : ι → F) (Adj : ι → ι → Prop) (l : ι → ι → ι) : Prop where
  symm : ∀ {i j}, Adj i j → Adj j i
  inj : ∀ i, Injective (ψ i)
  meet : ∀ {i j u v}, i ≠ j → ψ i u = ψ j v → Adj i j ∧ u = Y (l i j) ∧ v = Y (l j i)
  touch : ∀ {i j}, Adj i j → ψ i (Y (l i j)) = ψ j (Y (l j i))
  ne : ∀ {i j}, Adj i j → l i j ≠ i
  l_inj : ∀ {i j j'}, Adj i j → Adj i j' → l i j = l i j' → j = j'
  fixed : ∀ i, ψ i (Y i) = Y i
  own : ∀ {i j u}, ψ j u = Y i → j = i
  cover : ∀ x, ∃ i u, ψ i u = x

namespace Cor

variable {ι F : Type*} {ψ : ι → F → F} {Y : ι → F} {Adj : ι → ι → Prop} {l : ι → ι → ι}

/-- the piece of level `k` at the corner `Y_a` -/
def P (ψ : ι → F → F) (k : ℕ) (a : ι) : Set F := range (ψ a)^[k]

/-- `x`, `y` lie in one piece of level `k` or in two pieces of level `k` with a common point -/
def T (ψ : ι → F → F) (Adj : ι → ι → Prop) (l : ι → ι → ι) : ℕ → F → F → Prop
  | 0, _, _ => True
  | k + 1, x, y => (∃ i u v, x = ψ i u ∧ y = ψ i v ∧ T ψ Adj l k u v) ∨
      ∃ i j u v, Adj i j ∧ x = ψ i u ∧ y = ψ j v ∧ u ∈ P ψ k (l i j) ∧ v ∈ P ψ k (l j i)

theorem mem_P_succ {k : ℕ} {a : ι} {x : F} : x ∈ P ψ (k + 1) a ↔ ∃ u ∈ P ψ k a, ψ a u = x := by
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, (iterate_succ_apply' _ _ _).symm⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, iterate_succ_apply' _ _ _⟩

theorem P_succ_sub (k : ℕ) (a : ι) : P ψ (k + 1) a ⊆ P ψ k a := by
  rintro _ ⟨u, rfl⟩; exact ⟨ψ a u, (iterate_succ_apply _ _ _).symm⟩

theorem P_anti {j k : ℕ} (h : j ≤ k) (a : ι) : P ψ k a ⊆ P ψ j a := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact (P_succ_sub _ _).trans ih

variable (C : Cor ψ Y Adj l)
include C

theorem Y_mem (k : ℕ) (a : ι) : Y a ∈ P ψ k a := ⟨Y a, iterate_fixed (C.fixed a) k⟩

theorem T_symm {k : ℕ} : ∀ {x y : F}, T ψ Adj l k x y → T ψ Adj l k y x := by
  induction k with
  | zero => exact fun _ => trivial
  | succ k ih =>
    rintro x y (⟨i, u, v, hx, hy, h⟩ | ⟨i, j, u, v, ha, hx, hy, hu, hv⟩)
    · exact Or.inl ⟨i, v, u, hy, hx, ih h⟩
    · exact Or.inr ⟨j, i, v, u, C.symm ha, hy, hx, hv, hu⟩

theorem T_refl (k : ℕ) : ∀ x : F, T ψ Adj l k x x := by
  induction k with
  | zero => exact fun _ => trivial
  | succ k ih => intro x; obtain ⟨i, u, rfl⟩ := C.cover x; exact Or.inl ⟨i, u, u, rfl, rfl, ih u⟩

omit C in
theorem T_P {k : ℕ} {a : ι} : ∀ {u v : F}, u ∈ P ψ k a → v ∈ P ψ k a → T ψ Adj l k u v := by
  induction k with
  | zero => exact fun _ _ => trivial
  | succ k ih =>
    intro u v hu hv
    obtain ⟨u', hu', rfl⟩ := mem_P_succ.1 hu
    obtain ⟨v', hv', rfl⟩ := mem_P_succ.1 hv
    exact Or.inl ⟨a, u', v', rfl, rfl, ih hu' hv'⟩

omit C in
theorem T_succ {k : ℕ} : ∀ {x y : F}, T ψ Adj l (k + 1) x y → T ψ Adj l k x y := by
  induction k with
  | zero => exact fun _ => trivial
  | succ k ih =>
    rintro x y (⟨i, u, v, hx, hy, h⟩ | ⟨i, j, u, v, ha, hx, hy, hu, hv⟩)
    · exact Or.inl ⟨i, u, v, hx, hy, ih h⟩
    · exact Or.inr ⟨i, j, u, v, ha, hx, hy, P_succ_sub _ _ hu, P_succ_sub _ _ hv⟩

omit C in
theorem T_anti {j k : ℕ} (h : j ≤ k) {x y : F} (hT : T ψ Adj l k x y) : T ψ Adj l j x y := by
  induction h with
  | refl => exact hT
  | step _ ih => exact ih (T_succ hT)

/-- a corner lies in no piece at another corner -/
theorem Y_P {k : ℕ} {a c : ι} (h : Y c ∈ P ψ (k + 1) a) : c = a := by
  obtain ⟨u, -, hu⟩ := mem_P_succ.1 h
  exact (C.own hu).symm

/-- the pieces of level 2 at two corners are disjoint -/
theorem P_P {k : ℕ} {a b : ι} {x : F} (ha : x ∈ P ψ (k + 2) a) (hb : x ∈ P ψ (k + 2) b) : a = b := by
  by_contra hab
  obtain ⟨u, hu, rfl⟩ := mem_P_succ.1 ha
  obtain ⟨v, -, hv⟩ := mem_P_succ.1 hb
  obtain ⟨h1, h2, -⟩ := C.meet hab hv.symm
  exact C.ne h1 (C.Y_P (h2 ▸ hu))

/-- a point near a piece at the corner `Y_a` lies in a larger piece there -/
theorem near_corner {k : ℕ} {a : ι} : ∀ {u v : F}, T ψ Adj l (k + 2) u v → v ∈ P ψ (k + 2) a → u ∈ P ψ k a := by
  induction k with
  | zero => exact fun {u v} _ _ => ⟨u, rfl⟩
  | succ k ih =>
    intro u v hT hv
    obtain ⟨v₁, hv₁, rfl⟩ := mem_P_succ.1 hv
    rcases hT with ⟨i, u₂, v₂, rfl, hy, h⟩ | ⟨i, j, u₂, v₂, had, rfl, hy, hu, hv₂⟩
    · by_cases hi : a = i
      · subst hi
        rw [C.inj _ hy] at hv₁
        exact mem_P_succ.2 ⟨u₂, ih h hv₁, rfl⟩
      · obtain ⟨h1, h2, -⟩ := C.meet hi hy
        exact absurd (C.Y_P (h2 ▸ hv₁)) (C.ne h1)
    · by_cases hj : a = j
      · subst hj
        rw [C.inj _ hy] at hv₁
        exact absurd (C.P_P hv₂ hv₁) (C.ne (C.symm had))
      · obtain ⟨h1, h2, -⟩ := C.meet hj hy
        exact absurd (C.Y_P (h2 ▸ hv₁)) (C.ne h1)

/-- the triangle-like inequality for the relations `T` -/
theorem T_comp {k : ℕ} : ∀ {x y z : F}, T ψ Adj l (k + 2) x y → T ψ Adj l (k + 2) y z → T ψ Adj l k x z := by
  induction k with
  | zero => exact fun _ _ => trivial
  | succ k ih =>
    -- `x`, `y` in one piece, `y`, `z` in two pieces
    have mixed : ∀ {x y z : F}, (∃ i u v, x = ψ i u ∧ y = ψ i v ∧ T ψ Adj l (k + 2) u v) →
        (∃ i j u v, Adj i j ∧ y = ψ i u ∧ z = ψ j v ∧ u ∈ P ψ (k + 2) (l i j) ∧ v ∈ P ψ (k + 2) (l j i)) → T ψ Adj l (k + 1) x z := by
      rintro x y z ⟨i, u, v, rfl, rfl, h⟩ ⟨i', j, v', w, had, hy, rfl, hv', hw⟩
      by_cases hi : i = i'
      · subst hi
        rw [← C.inj _ hy] at hv'
        exact Or.inr ⟨i, j, u, w, had, rfl, rfl, C.near_corner h hv', P_anti (by omega) _ hw⟩
      · obtain ⟨h1, h2, h3⟩ := C.meet hi hy
        have hj : i = j := C.l_inj (C.symm h1) had (C.Y_P (h3 ▸ hv'))
        subst hj
        exact Or.inl ⟨i, u, w, rfl, rfl, T_P (C.near_corner h (h2 ▸ C.Y_mem _ _)) (P_anti (by omega) _ hw)⟩
    intro x y z h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · obtain ⟨i, u, v, rfl, rfl, h⟩ := h1
        obtain ⟨i', v', w, hy, rfl, h'⟩ := h2
        by_cases hi : i = i'
        · subst hi
          rw [← C.inj _ hy] at h'
          exact Or.inl ⟨i, u, w, rfl, rfl, ih h h'⟩
        · obtain ⟨h1, h2, h3⟩ := C.meet hi hy
          exact Or.inr ⟨i, i', u, w, h1, rfl, rfl, C.near_corner h (h2 ▸ C.Y_mem _ _), C.near_corner (C.T_symm h') (h3 ▸ C.Y_mem _ _)⟩
      · exact mixed h1 h2
    · rcases h2 with h2 | h2
      · refine C.T_symm (mixed (y := y) ?_ ?_)
        · obtain ⟨i, u, v, hx, hy, h⟩ := h2; exact ⟨i, v, u, hy, hx, C.T_symm h⟩
        · obtain ⟨i, j, u, v, ha, hx, hy, hu, hv⟩ := h1; exact ⟨j, i, v, u, C.symm ha, hy, hx, hv, hu⟩
      · obtain ⟨i, j, u, v, had, rfl, rfl, hu, hv⟩ := h1
        obtain ⟨j', i', v', w, had', hy, rfl, hv', hw⟩ := h2
        by_cases hj : j = j'
        · subst hj
          rw [← C.inj _ hy] at hv'
          have hi : i = i' := C.l_inj (C.symm had) had' (C.P_P hv hv')
          subst hi
          exact Or.inl ⟨i, u, w, rfl, rfl, T_P (P_anti (by omega) _ hu) (P_anti (by omega) _ hw)⟩
        · obtain ⟨h1, h2, h3⟩ := C.meet hj hy
          have hi : j' = i := C.l_inj h1 (C.symm had) (C.Y_P (h2 ▸ hv))
          subst hi
          have hi' : j = i' := C.l_inj (C.symm h1) had' (C.Y_P (h3 ▸ hv'))
          subst hi'
          exact Or.inr ⟨j', j, u, w, had, rfl, rfl, P_anti (by omega) _ hu, P_anti (by omega) _ hw⟩

theorem T_comp₃ {k : ℕ} {x y z w : F} (h1 : T ψ Adj l (k + 4) x y) (h2 : T ψ Adj l (k + 4) y z) (h3 : T ψ Adj l (k + 4) z w) : T ψ Adj l k x w :=
  C.T_comp (C.T_comp h1 h2) (T_anti (by omega) h3)

omit C in
/-- the ratio of the contractions -/
noncomputable def rr : ℝ≥0 := 9 / 10

omit C in
theorem rr_pos : 0 < rr := by unfold rr; positivity

omit C in
theorem rr_lt : rr < 1 := by
  rw [← NNReal.coe_lt_coe]; unfold rr; push_cast; norm_num

omit C in
/-- the function on pairs from which the metric is made -/
noncomputable def pre (ψ : ι → F → F) (Adj : ι → ι → Prop) (l : ι → ι → ι) (x y : F) : ℝ≥0 := ⨅ k : {k // T ψ Adj l k x y}, rr ^ (k : ℕ)

omit C in
theorem pre_le {k : ℕ} {x y : F} (h : T ψ Adj l k x y) : pre ψ Adj l x y ≤ rr ^ k := ciInf_le (OrderBot.bddBelow _) (⟨k, h⟩ : {k // T ψ Adj l k x y})

omit C in
theorem T_of_pre_le {k : ℕ} {x y : F} (h : pre ψ Adj l x y ≤ rr ^ k) : T ψ Adj l k x y := by
  by_contra hk
  cases k with
  | zero => exact hk trivial
  | succ k =>
    have : Nonempty {k // T ψ Adj l k x y} := ⟨⟨0, trivial⟩⟩
    have h1 : rr ^ k ≤ pre ψ Adj l x y := le_ciInf fun j =>
      pow_le_pow_of_le_one zero_le rr_lt.le (by by_contra hj; exact hk (T_anti (by omega) j.2))
    exact absurd (h1.trans h) (not_le.2 (pow_lt_pow_right_of_lt_one₀ rr_pos rr_lt (Nat.lt_succ_self k)))

omit C in
theorem eq_zero_of_pow {d : ℝ≥0} (h : ∀ k : ℕ, d ≤ rr ^ k) : d = 0 :=
  le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le rr_lt) h) zero_le

theorem pre_self (x : F) : pre ψ Adj l x x = 0 := eq_zero_of_pow fun k => pre_le (C.T_refl k x)

theorem pre_comm (x y : F) : pre ψ Adj l x y = pre ψ Adj l y x := by
  have : ∀ x y : F, pre ψ Adj l x y ≤ pre ψ Adj l y x := fun x y => by
    have : Nonempty {k // T ψ Adj l k y x} := ⟨⟨0, trivial⟩⟩
    exact le_ciInf fun k => pre_le (C.T_symm k.2)
  exact le_antisymm (this _ _) (this _ _)

theorem pre_quad (x₁ x₂ x₃ x₄ : F) :
    pre ψ Adj l x₁ x₄ ≤ 2 * max (pre ψ Adj l x₁ x₂) (max (pre ψ Adj l x₂ x₃) (pre ψ Adj l x₃ x₄)) := by
  set M := max (pre ψ Adj l x₁ x₂) (max (pre ψ Adj l x₂ x₃) (pre ψ Adj l x₃ x₄)) with hM
  have a1 : pre ψ Adj l x₁ x₂ ≤ M := le_max_left _ _
  have a2 : pre ψ Adj l x₂ x₃ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : pre ψ Adj l x₃ x₄ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have key : ∀ k : ℕ, M ≤ rr ^ k → pre ψ Adj l x₁ x₄ ≤ rr ^ (k - 4) := by
    intro k hk
    rcases le_or_gt 4 k with h4 | h4
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h4
      rw [Nat.add_sub_cancel]
      exact pre_le (C.T_comp₃ (T_of_pre_le (a1.trans hk)) (T_of_pre_le (a2.trans hk)) (T_of_pre_le (a3.trans hk)))
    · rw [Nat.sub_eq_zero_of_le h4.le]; exact pre_le trivial
  rcases eq_or_ne M 0 with h0 | h0
  · have h1 : pre ψ Adj l x₁ x₄ = 0 := eq_zero_of_pow fun k => by simpa using key (k + 4) (h0.le.trans zero_le)
    rw [h1]; exact zero_le
  · have hM1 : M ≤ 1 := by
      have h1 : ∀ x y : F, pre ψ Adj l x y ≤ 1 := fun x y => (pre_le (k := 0) trivial).trans_eq (pow_zero _)
      exact max_le (h1 _ _) (max_le (h1 _ _) (h1 _ _))
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (pos_iff_ne_zero.2 h0) hM1 rr_pos rr_lt
    have h5 : (1 : ℝ≥0) ≤ 2 * rr ^ 5 := by rw [← NNReal.coe_le_coe]; unfold rr; push_cast; norm_num
    calc pre ψ Adj l x₁ x₄ ≤ rr ^ (k - 4) := key k hk2
      _ ≤ 2 * rr ^ 5 * rr ^ (k - 4) := le_mul_of_one_le_left zero_le h5
      _ = 2 * rr ^ (k - 4 + 5) := by rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ 2 * rr ^ (k + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le rr_lt.le (by omega)) zero_le
      _ ≤ 2 * M := by gcongr

omit C in
theorem pre_map (i : ι) (x y : F) : pre ψ Adj l (ψ i x) (ψ i y) ≤ rr * pre ψ Adj l x y := by
  have : Nonempty {k // T ψ Adj l k x y} := ⟨⟨0, trivial⟩⟩
  unfold pre
  rw [NNReal.mul_iInf]
  refine le_ciInf fun k => ?_
  rw [← pow_succ']
  exact pre_le (k := (k : ℕ) + 1) (Or.inl ⟨i, x, y, rfl, rfl, k.2⟩)

/-- **the metric** -/
theorem exists_metric (hsep : ∀ x y : F, (∀ k, T ψ Adj l k x y) → x = y) :
    ∃ _ : MetricSpace F, (∀ i u v, dist (ψ i u) (ψ i v) ≤ (rr : ℝ) * dist u v) ∧ ∀ k x y, T ψ Adj l k x y → dist x y ≤ (rr : ℝ) ^ k := by
  let I := PseudoMetricSpace.ofPreNNDist (pre ψ Adj l) C.pre_self C.pre_comm
  have hI : ∀ x y : F, dist x y = ((⨅ L : List F, ((x :: L).zipWith (pre ψ Adj l) (L ++ [y])).sum : ℝ≥0) : ℝ) := fun x y => rfl
  let M : MetricSpace F := { I with
    eq_of_dist_eq_zero := by
      intro x y h
      refine hsep x y fun k => T_of_pre_le ?_
      have h1 := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist (pre ψ Adj l) C.pre_self C.pre_comm C.pre_quad x y
      have h2 : ((pre ψ Adj l x y : ℝ≥0) : ℝ) ≤ 0 := h1.trans_eq (by rw [show _ = _ from h, mul_zero])
      have h3 : pre ψ Adj l x y ≤ 0 := by exact_mod_cast h2
      exact h3.trans zero_le }
  refine ⟨M, fun i u v => ?_, fun k x y h => ?_⟩
  · change (I.dist _ _ : ℝ) ≤ _ * I.dist _ _
    change (((⨅ L : List F, ((ψ i u :: L).zipWith (pre ψ Adj l) (L ++ [ψ i v])).sum : ℝ≥0)) : ℝ) ≤
      (rr : ℝ) * ((⨅ L : List F, ((u :: L).zipWith (pre ψ Adj l) (L ++ [v])).sum : ℝ≥0) : ℝ)
    rw [← NNReal.coe_mul, NNReal.coe_le_coe, NNReal.mul_iInf]
    refine le_ciInf fun L => (ciInf_le (OrderBot.bddBelow _) (L.map (ψ i))).trans ?_
    have : ∀ (L : List F) (u : F), ((ψ i u :: L.map (ψ i)).zipWith (pre ψ Adj l) (L.map (ψ i) ++ [ψ i v])).sum ≤
        rr * ((u :: L).zipWith (pre ψ Adj l) (L ++ [v])).sum := by
      intro L
      induction L with
      | nil => intro u; simpa using pre_map i u v
      | cons w L ih =>
        intro u
        simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, List.sum_cons, mul_add]
        exact add_le_add (pre_map i u w) (ih w)
    exact this L u
  · refine (PseudoMetricSpace.dist_ofPreNNDist_le (pre ψ Adj l) C.pre_self C.pre_comm x y).trans ?_
    exact_mod_cast pre_le h

end Cor

/-! ### The space of sequences modulo gluing -/

namespace NG

variable {N : ℕ} (N₂ N₃ : ZMod N)

/-- `i` and `j` are neighbours -/
def Adj (i j : ZMod N) : Prop := j = i + 1 ∨ i = j + 1

open Classical in
/-- the corner of the piece `i` at its neighbour `j` -/
noncomputable def lt (i j : ZMod N) : ZMod N := if j = i + 1 then i + N₃ else i - N₂

/-- `s`, `t` agree before the place `k`, have there neighbouring letters `i`, `j` and then the constant tails of the common point of the pieces `i`, `j` -/
def Br (k : ℕ) (s t : ℕ → ZMod N) : Prop :=
  (∀ i < k, s i = t i) ∧ Adj (s k) (t k) ∧ (∀ i, k < i → s i = lt N₂ N₃ (s k) (t k)) ∧ ∀ i, k < i → t i = lt N₂ N₃ (t k) (s k)

/-- the gluing -/
def E (s t : ℕ → ZMod N) : Prop := s = t ∨ ∃ k, Br N₂ N₃ k s t

/-- the conditions on `N₂`, `N₃` -/
structure Ok : Prop where
  three : (2 : ZMod N) ≠ 0
  one : (1 : ZMod N) ≠ 0
  h2 : N₂ ≠ 0
  h3 : N₃ ≠ 0
  h23 : N₂ + N₃ ≠ 0

variable {N₂ N₃}

theorem Adj.symm {i j : ZMod N} (h : Adj i j) : Adj j i := Or.symm h

theorem Br.symm {k : ℕ} {s t : ℕ → ZMod N} (h : Br N₂ N₃ k s t) : Br N₂ N₃ k t s := ⟨fun i hi => (h.1 i hi).symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩

variable (H : Ok N₂ N₃)
include H

theorem lt_ne {i j : ZMod N} : lt N₂ N₃ i j ≠ i := by
  unfold lt
  split_ifs
  · exact fun e => H.h3 (by linear_combination e)
  · exact fun e => H.h2 (by linear_combination -e)

theorem lt_inj {i j j' : ZMod N} (h : Adj i j) (h' : Adj i j') (e : lt N₂ N₃ i j = lt N₂ N₃ i j') : j = j' := by
  unfold lt at e
  split_ifs at e with a b b
  · rw [a, b]
  · exact absurd (by linear_combination e) H.h23
  · exact absurd (by linear_combination -e) H.h23
  · have h1 := h.resolve_left a
    have h2 := h'.resolve_left b
    exact add_right_cancel (h1.symm.trans h2)

theorem Adj.ne {i j : ZMod N} (h : Adj i j) : i ≠ j := by
  rintro rfl
  rcases h with h | h <;> exact H.one (by linear_combination -h)

theorem Br.trans {k k' : ℕ} {s t u : ℕ → ZMod N} (h : Br N₂ N₃ k s t) (h' : Br N₂ N₃ k' t u) : s = u := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  have hk : k = k' := by
    rcases Nat.lt_trichotomy k k' with h | h | h
    · exact absurd ((b3 (k' + 1) (by omega)).symm.trans ((a4 (k' + 1) (by omega)).trans (a4 k' h).symm)) (lt_ne H)
    · exact h
    · exact absurd ((a4 (k + 1) (by omega)).symm.trans ((b3 (k + 1) (by omega)).trans (b3 k h).symm)) (lt_ne H)
  subst hk
  have e : s k = u k := lt_inj H a2.symm b2 ((a4 (k + 1) (by omega)).symm.trans (b3 (k + 1) (by omega)))
  funext i
  rcases Nat.lt_trichotomy i k with h | rfl | h
  · exact (a1 i h).trans (b1 i h)
  · exact e
  · rw [a3 i h, b4 i h, e]

/-- the gluing as an equivalence relation -/
def setoid : Setoid (ℕ → ZMod N) where
  r := E N₂ N₃
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro s t (h | ⟨k, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨k, h.symm⟩
    trans := by
      rintro s t u (rfl | ⟨k, h⟩) h'
      · exact h'
      · rcases h' with rfl | ⟨k', h'⟩
        · exact Or.inr ⟨k, h⟩
        · exact Or.inl (h.trans H h') }

omit H in
theorem E_scons {i : ZMod N} {s t : ℕ → ZMod N} : E N₂ N₃ (scons i s) (scons i t) ↔ E N₂ N₃ s t := by
  constructor
  · rintro (h | ⟨k, h1, h2, h3, h4⟩)
    · exact Or.inl (congrArg sh h)
    · cases k with
      | zero =>
        rcases h2 with h2 | h2 <;>
        · refine Or.inl (funext fun j => ?_)
          have e1 := h3 (j + 1) (by omega)
          have e2 := h4 (j + 1) (by omega)
          exact e1.trans e2.symm
      | succ k =>
        exact Or.inr ⟨k, fun j hj => h1 (j + 1) (by omega), h2, fun j hj => h3 (j + 1) (by omega), fun j hj => h4 (j + 1) (by omega)⟩
  · rintro (rfl | ⟨k, h1, h2, h3, h4⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨k + 1, fun j hj => ?_, h2, fun j hj => ?_, fun j hj => ?_⟩
      · cases j with
        | zero => rfl
        | succ j => exact h1 j (by omega)
      · cases j with
        | zero => omega
        | succ j => exact h3 j (by omega)
      · cases j with
        | zero => omega
        | succ j => exact h4 j (by omega)

omit H in
theorem E_ne {s t : ℕ → ZMod N} (h : E N₂ N₃ s t) (h0 : s 0 ≠ t 0) : Br N₂ N₃ 0 s t := by
  rcases h with rfl | ⟨k, h⟩
  · exact absurd rfl h0
  · cases k with
    | zero => exact h
    | succ k => exact absurd (h.1 0 (by omega)) h0

/-- the space -/
def Q : Type := Quotient (setoid H)

/-- the point with the address `s` -/
def mk (s : ℕ → ZMod N) : Q H := Quotient.mk (setoid H) s

theorem mk_eq {s t : ℕ → ZMod N} : mk H s = mk H t ↔ E N₂ N₃ s t := Quotient.eq (r := setoid H)

theorem mk_surj : Surjective (mk H) := Quotient.exists_rep

/-- the maps `ψ_i` -/
def psi (i : ZMod N) : Q H → Q H := Quotient.map (sa := setoid H) (sb := setoid H) (scons i) fun _ _ h => E_scons.2 h

theorem psi_mk (i : ZMod N) (s : ℕ → ZMod N) : psi H i (mk H s) = mk H (scons i s) := rfl

theorem mk_sh (s : ℕ → ZMod N) : mk H s = psi H (s 0) (mk H (sh s)) := by
  rw [psi_mk, ← eq_scons.2 ⟨rfl, rfl⟩]

/-- the corners -/
def Yc (i : ZMod N) : Q H := mk H fun _ => i

theorem cor : Cor (psi H) (Yc H) Adj (lt N₂ N₃) where
  symm := Adj.symm
  inj := by
    intro i x y h
    obtain ⟨s, rfl⟩ := mk_surj H x
    obtain ⟨t, rfl⟩ := mk_surj H y
    rw [psi_mk, psi_mk, mk_eq, E_scons] at h
    exact (mk_eq H).2 h
  meet := by
    intro i j x y hij h
    obtain ⟨s, rfl⟩ := mk_surj H x
    obtain ⟨t, rfl⟩ := mk_surj H y
    rw [psi_mk, psi_mk, mk_eq] at h
    obtain ⟨-, h2, h3, h4⟩ := E_ne h hij
    exact ⟨h2, congrArg (mk H) (funext fun k => h3 (k + 1) (by omega)), congrArg (mk H) (funext fun k => h4 (k + 1) (by omega))⟩
  touch := by
    intro i j h
    refine (mk_eq H).2 (Or.inr ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _), h, fun k hk => ?_, fun k hk => ?_⟩)
    · cases k with
      | zero => omega
      | succ k => rfl
    · cases k with
      | zero => omega
      | succ k => rfl
  ne := fun _ => lt_ne H
  l_inj := lt_inj H
  fixed := fun i => congrArg (mk H) (by funext k; cases k <;> rfl)
  own := by
    intro i j x h
    obtain ⟨s, rfl⟩ := mk_surj H x
    by_contra hji
    obtain ⟨-, -, -, h4⟩ := E_ne ((mk_eq H).1 h) hji
    exact lt_ne H (h4 1 one_pos).symm
  cover := fun x => by
    obtain ⟨s, rfl⟩ := mk_surj H x
    exact ⟨s 0, mk H (sh s), (mk_sh H s).symm⟩

theorem T_agree {k : ℕ} : ∀ {s t : ℕ → ZMod N}, (∀ i < k, s i = t i) → Cor.T (psi H) Adj (lt N₂ N₃) k (mk H s) (mk H t) := by
  induction k with
  | zero => exact fun _ => trivial
  | succ k ih =>
    intro s t h
    refine Or.inl ⟨s 0, mk H (sh s), mk H (sh t), mk_sh H s, ?_, ih fun i hi => h (i + 1) (by omega)⟩
    rw [h 0 (by omega)]; exact mk_sh H t

theorem mem_P {k : ℕ} {a : ZMod N} : ∀ {x : Q H}, x ∈ Cor.P (psi H) k a → ∃ s, mk H s = x ∧ ∀ i < k, s i = a := by
  induction k with
  | zero => intro x _; obtain ⟨s, hs⟩ := mk_surj H x; exact ⟨s, hs, fun i hi => by omega⟩
  | succ k ih =>
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Cor.mem_P_succ.1 hx
    obtain ⟨s, rfl, hs⟩ := ih hu
    refine ⟨scons a s, rfl, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact hs i (by omega)

/-- points which are near of order `k` have addresses which agree up to the place `k` with two addresses of one point -/
theorem T_addr {k : ℕ} : ∀ {x y : Q H}, Cor.T (psi H) Adj (lt N₂ N₃) k x y → ∃ s t s' t' : ℕ → ZMod N, mk H s = x ∧ mk H t = y ∧
    (∀ i < k, s i = s' i) ∧ (∀ i < k, t i = t' i) ∧ E N₂ N₃ s' t' := by
  induction k with
  | zero =>
    intro x y _
    obtain ⟨s, hs⟩ := mk_surj H x
    obtain ⟨t, ht⟩ := mk_surj H y
    exact ⟨s, t, s, s, hs, ht, fun _ _ => rfl, fun i hi => by omega, Or.inl rfl⟩
  | succ k ih =>
    rintro x y (⟨i, u, v, rfl, rfl, h⟩ | ⟨i, j, u, v, had, rfl, rfl, hu, hv⟩)
    · obtain ⟨s, t, s', t', rfl, rfl, h1, h2, h3⟩ := ih h
      refine ⟨scons i s, scons i t, scons i s', scons i t', rfl, rfl, fun a ha => ?_, fun a ha => ?_, E_scons.2 h3⟩
      · cases a with
        | zero => rfl
        | succ a => exact h1 a (by omega)
      · cases a with
        | zero => rfl
        | succ a => exact h2 a (by omega)
    · obtain ⟨s, rfl, h1⟩ := mem_P H hu
      obtain ⟨t, rfl, h2⟩ := mem_P H hv
      refine ⟨scons i s, scons j t, scons i fun _ => lt N₂ N₃ i j, scons j fun _ => lt N₂ N₃ j i, rfl, rfl, fun a ha => ?_, fun a ha => ?_,
        (mk_eq H).1 ((cor H).touch had)⟩
      · cases a with
        | zero => rfl
        | succ a => exact h1 a (by omega)
      · cases a with
        | zero => rfl
        | succ a => exact h2 a (by omega)

omit H in
/-- the gluing relation is closed -/
theorem isClosed_E [NeZero N] [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)] : IsClosed {p : (ℕ → ZMod N) × (ℕ → ZMod N) | E N₂ N₃ p.1 p.2} := by
  have c1 : ∀ i, Continuous fun p : (ℕ → ZMod N) × (ℕ → ZMod N) => p.1 i := fun i => (continuous_apply i).comp continuous_fst
  have c2 : ∀ i, Continuous fun p : (ℕ → ZMod N) × (ℕ → ZMod N) => p.2 i := fun i => (continuous_apply i).comp continuous_snd
  have hag : ∀ k, IsClosed {p : (ℕ → ZMod N) × (ℕ → ZMod N) | ∀ i < k, p.1 i = p.2 i} := fun k => by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (c1 i) (c2 i)
  have hl : ∀ k, Continuous fun p : (ℕ → ZMod N) × (ℕ → ZMod N) => lt N₂ N₃ (p.1 k) (p.2 k) := fun k =>
    (continuous_of_discreteTopology (f := fun q : ZMod N × ZMod N => lt N₂ N₃ q.1 q.2)).comp ((c1 k).prodMk (c2 k))
  have hl' : ∀ k, Continuous fun p : (ℕ → ZMod N) × (ℕ → ZMod N) => lt N₂ N₃ (p.2 k) (p.1 k) := fun k =>
    (continuous_of_discreteTopology (f := fun q : ZMod N × ZMod N => lt N₂ N₃ q.1 q.2)).comp ((c2 k).prodMk (c1 k))
  have hBr : ∀ k, IsClosed {p : (ℕ → ZMod N) × (ℕ → ZMod N) | Br N₂ N₃ k p.1 p.2} := fun k => by
    refine (hag k).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact (isClosed_discrete {q : ZMod N × ZMod N | Adj q.1 q.2}).preimage ((c1 k).prodMk (c2 k))
    · change IsClosed {p : (ℕ → ZMod N) × (ℕ → ZMod N) | ∀ i, k < i → p.1 i = lt N₂ N₃ (p.1 k) (p.2 k)}
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (c1 i) (hl k)
    · change IsClosed {p : (ℕ → ZMod N) × (ℕ → ZMod N) | ∀ i, k < i → p.2 i = lt N₂ N₃ (p.2 k) (p.1 k)}
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (c2 i) (hl' k)
  have : {p : (ℕ → ZMod N) × (ℕ → ZMod N) | E N₂ N₃ p.1 p.2} =
      ⋂ k : ℕ, ({p | ∀ i < k, p.1 i = p.2 i} ∪ ⋃ j ∈ Finset.range k, {p | Br N₂ N₃ j p.1 p.2}) := by
    ext ⟨s, t⟩
    simp only [mem_iInter, mem_union, mem_iUnion, Finset.mem_range, mem_ofPred_eq]
    constructor
    · rintro (h | ⟨j, h⟩) k
      · exact Or.inl fun i _ => congrFun h i
      · rcases lt_or_ge j k with hj | hj
        · exact Or.inr ⟨j, hj, h⟩
        · exact Or.inl fun i hi => h.1 i (by omega)
    · intro h
      by_cases hb : ∃ j, Br N₂ N₃ j s t
      · exact Or.inr hb
      · refine Or.inl (funext fun i => ?_)
        rcases h (i + 1) with h | ⟨j, -, h⟩
        · exact h i (by omega)
        · exact absurd ⟨j, h⟩ hb
  rw [this]
  exact isClosed_iInter fun k => (hag k).union (isClosed_biUnion_finset fun j _ => hBr j)

theorem separated [NeZero N] (x y : Q H) (h : ∀ k, Cor.T (psi H) Adj (lt N₂ N₃) k x y) : x = y := by
  let _ : TopologicalSpace (ZMod N) := ⊥
  have : DiscreteTopology (ZMod N) := ⟨rfl⟩
  obtain ⟨s₀, rfl⟩ := mk_surj H x
  obtain ⟨t₀, rfl⟩ := mk_surj H y
  let W := ℕ → ZMod N
  have p1 : Continuous fun p : (W × W) × (W × W) => p.1.1 := continuous_fst.comp continuous_fst
  have p2 : Continuous fun p : (W × W) × (W × W) => p.1.2 := continuous_snd.comp continuous_fst
  have p3 : Continuous fun p : (W × W) × (W × W) => p.2.1 := continuous_fst.comp continuous_snd
  have p4 : Continuous fun p : (W × W) × (W × W) => p.2.2 := continuous_snd.comp continuous_snd
  have hE := isClosed_E (N₂ := N₂) (N₃ := N₃)
  have hag : ∀ (k : ℕ) (f g : (W × W) × (W × W) → W), Continuous f → Continuous g → IsClosed {p | ∀ i < k, f p i = g p i} := fun k f g hf hg => by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ((continuous_apply i).comp hf) ((continuous_apply i).comp hg)
  let K : ℕ → Set ((W × W) × (W × W)) := fun k => {p | E N₂ N₃ p.1.1 s₀} ∩ ({p | E N₂ N₃ p.1.2 t₀} ∩ ({p | ∀ i < k, p.1.1 i = p.2.1 i} ∩
    ({p | ∀ i < k, p.1.2 i = p.2.2 i} ∩ {p | E N₂ N₃ p.2.1 p.2.2})))
  have hK : ∀ k, IsClosed (K k) := fun k =>
    (hE.preimage (p1.prodMk continuous_const)).inter ((hE.preimage (p2.prodMk continuous_const)).inter
      ((hag k _ _ p1 p3).inter ((hag k _ _ p2 p4).inter (hE.preimage (p3.prodMk p4)))))
  obtain ⟨⟨⟨s, t⟩, ⟨s', t'⟩⟩, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun k p hp => ⟨hp.1, hp.2.1, fun i hi => hp.2.2.1 i (by omega), fun i hi => hp.2.2.2.1 i (by omega), hp.2.2.2.2⟩)
    (fun k => by
      obtain ⟨s, t, s', t', h1, h2, h3, h4, h5⟩ := T_addr H (h k)
      exact ⟨((s, t), (s', t')), (mk_eq H).1 h1, (mk_eq H).1 h2, h3, h4, h5⟩) (hK 0).isCompact hK
  have hp' := mem_iInter.1 hp
  have e1 : s = s' := funext fun i => (hp' (i + 1)).2.2.1 i (by omega)
  have e2 : t = t' := funext fun i => (hp' (i + 1)).2.2.2.1 i (by omega)
  rw [← (mk_eq H).2 (hp' 0).1, ← (mk_eq H).2 (hp' 0).2.1]
  change mk H s = mk H t
  rw [e1, e2]
  exact (mk_eq H).2 (hp' 0).2.2.2.2

end NG

/-- **The `N`-gaskets exist**: for `N ≥ 3` and `N₂, N₃, N₂ + N₃ ≠ 0` in `ℤ/N` there is a compact metric space with contractions `ψ_i` as in `IsNGasket`. -/
theorem exists_isNGasket {N : ℕ} (hN : 3 ≤ N) {N₂ N₃ : ZMod N} (h2 : N₂ ≠ 0) (h3 : N₃ ≠ 0) (h23 : N₂ + N₃ ≠ 0) :
    ∃ (F : Type) (_ : MetricSpace F) (_ : CompactSpace F) (ψ : ZMod N → F → F) (y : ZMod N → F), IsNGasket N₂ N₃ ψ y := by
  have : NeZero N := ⟨by omega⟩
  have hc : ∀ a : ℕ, 0 < a → a < N → ((a : ℕ) : ZMod N) ≠ 0 := fun a h0 h1 e =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff a N).1 e)) (by omega)
  have H : NG.Ok N₂ N₃ := ⟨by exact_mod_cast hc 2 (by omega) (by omega), by exact_mod_cast hc 1 (by omega) (by omega), h2, h3, h23⟩
  have C := NG.cor H
  obtain ⟨M, hM1, hM2⟩ := C.exists_metric (NG.separated H)
  have hcomp : CompactSpace (NG.Q H) := by
    let _ : TopologicalSpace (ZMod N) := ⊥
    have : DiscreteTopology (ZMod N) := ⟨rfl⟩
    have hcont : Continuous (NG.mk H) := by
      rw [continuous_iff_continuousAt]
      intro s
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show ((Cor.rr : ℝ≥0) : ℝ) < 1 by exact_mod_cast Cor.rr_lt)
      have hopen : IsOpen {t : ℕ → ZMod N | ∀ i ∈ Finset.range k, t i = s i} := by
        have e : {t : ℕ → ZMod N | ∀ i ∈ Finset.range k, t i = s i} = ⋂ i ∈ Finset.range k, (fun t : ℕ → ZMod N => t i) ⁻¹' {s i} := by ext t; simp
        rw [e]; exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
      filter_upwards [hopen.mem_nhds fun i _ => rfl] with t ht
      exact (hM2 k _ _ (NG.T_agree H fun i hi => ht i (Finset.mem_range.2 hi))).trans_lt hk
    exact (NG.mk_surj H).compactSpace hcont
  have hl : ∀ i : ZMod N, NG.lt N₂ N₃ i (i + 1) = i + N₃ := fun i => if_pos rfl
  have hl' : ∀ i : ZMod N, NG.lt N₂ N₃ (i + 1) i = i + 1 - N₂ := fun i => if_neg fun e => H.three (by linear_combination -e)
  refine ⟨NG.Q H, M, hcomp, NG.psi H, NG.Yc H, ⟨⟨_, NNReal.coe_nonneg _, by exact_mod_cast Cor.rr_lt, hM1⟩, C.inj, fun x => ?_, C.fixed, fun i => ?_, fun i => ?_, ?_, ?_⟩⟩
  · obtain ⟨i, u, h⟩ := C.cover x; exact ⟨i, u, h⟩
  · have hne : i ≠ i + 1 := fun e => H.one (by linear_combination -e)
    ext x
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      obtain ⟨-, h, -⟩ := C.meet hne hv.symm
      rw [mem_singleton_iff, h, hl]
    · rintro rfl
      refine ⟨⟨_, rfl⟩, ⟨NG.Yc H (NG.lt N₂ N₃ (i + 1) i), ?_⟩⟩
      rw [← C.touch (Or.inl rfl : NG.Adj i (i + 1)), hl]
  · rw [← hl, ← hl']; exact C.touch (Or.inl rfl)
  · intro i j hij h1 h2'
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact (C.meet hij hv.symm).1.elim h1 h2'
  · rintro i j ⟨u, hu⟩
    exact C.own hu

variable {lam : ℂ} {n m : ℕ}

/-- **Proposition 8.12** with the existence of the gasket: if all free critical values of an MS map have the form `ω^l γ(0)`, then `n θ₀ = a/N` with `0 < a < n`,
the `(m, n-a, a)`-gasket exists, and `J(R)` is homeomorphic to it, whichever space with these properties is taken. -/
theorem prop_8_12_full [NeZero (n + m)] (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) (hv : ∀ c ∈ Crit lam n m, ∃ l : ℕ, R lam n m c = omega (n + m) ^ l * gam Φ 0) :
    ∃ (θ₀ : ℝ) (a : ℕ), θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ)) ∧ gam Φ θ₀ ∈ Crit lam n m ∧ (n : ℝ) * θ₀ = a / (n + m : ℕ) ∧ 0 < a ∧ a < n ∧
      (∃ (F : Type) (_ : MetricSpace F) (_ : CompactSpace F) (ψ : ZMod (n + m) → F → F) (y : ZMod (n + m) → F),
        IsNGasket ((n : ZMod (n + m)) - (a : ZMod (n + m))) (a : ZMod (n + m)) ψ y ∧ Nonempty (Julia lam n m ≃ₜ F)) ∧
      ∀ (F : Type) [MetricSpace F] [CompactSpace F] (ψ : ZMod (n + m) → F → F) (y : ZMod (n + m) → F),
        IsNGasket ((n : ZMod (n + m)) - (a : ZMod (n + m))) (a : ZMod (n + m)) ψ y → Nonempty (Julia lam n m ≃ₜ F) := by
  obtain ⟨θ₀, a, h1, h2, h3, h4, h5, h6⟩ := Full.prop_8_12_values hlam hn hm h D hv
  refine ⟨θ₀, a, h1, h2, h3, h4, h5, ?_, h6⟩
  have hc : ∀ b : ℕ, 0 < b → b < n + m → ((b : ℕ) : ZMod (n + m)) ≠ 0 := fun b h0 h1 e =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff b (n + m)).1 e)) (by omega)
  obtain ⟨F, i1, i2, ψ, y, hF⟩ := exists_isNGasket (N := n + m) (by omega) (N₂ := (n : ZMod (n + m)) - a) (N₃ := a)
    (by rw [← Nat.cast_sub h5.le]; exact hc _ (by omega) (by omega)) (hc _ h4 (by omega)) (by rw [sub_add_cancel]; exact hc _ (by omega) (by omega))
  exact ⟨F, i1, i2, ψ, y, hF, h6 F ψ y hF⟩

/-- **Proposition 8.12**, last sentence, with the existence of the gasket: for `n = 2q` the Julia set of the real MS map is homeomorphic to the `(m, q, q)`-gasket. -/
theorem prop_8_12_real_full {q m : ℕ} [NeZero (2 * q + m)] (hq : 1 ≤ q) (hm : 1 ≤ m) :
    ∃ (F : Type) (_ : MetricSpace F) (_ : CompactSpace F) (ψ : ZMod (2 * q + m) → F → F) (y : ZMod (2 * q + m) → F),
      IsNGasket (q : ZMod (2 * q + m)) (q : ZMod (2 * q + m)) ψ y ∧ Nonempty (Julia (lamstar (2 * q) m (by omega) hm : ℂ) (2 * q) m ≃ₜ F) := by
  have hc : ∀ b : ℕ, 0 < b → b < 2 * q + m → ((b : ℕ) : ZMod (2 * q + m)) ≠ 0 := fun b h0 h1 e =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff b _).1 e)) (by omega)
  obtain ⟨F, i1, i2, ψ, y, hF⟩ := exists_isNGasket (N := 2 * q + m) (by omega) (N₂ := (q : ZMod (2 * q + m))) (N₃ := q)
    (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega)) (by rw [← Nat.cast_add]; exact hc _ (by omega) (by omega))
  exact ⟨F, i1, i2, ψ, y, hF, Full.prop_8_12_real hq hm hF⟩

end Gasket
