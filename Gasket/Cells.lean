import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-!
# Sections 4 to 6: from the sectors to Theorems B, C and D(c)

Everything takes place on the Julia set `J`. Closures of different Fatou components meet only in boundary points, so the
contacts of components are the intersections of their boundary curves, and these lie in `J`.
-/

namespace Gasket

open Function Set

/-- What the article knows after Proposition 4.2, Lemma 4.3 and Lemma 2.8, restricted to the Julia set.
`g j` is the inverse branch of `R` with values in the piece `J_j = range (g j)`; `c j` are the free critical points;
`β = ∂B`, `τ = ∂T`. -/
structure GasketSystem (J : Type*) (N n m : ℕ) where
  hn : 2 ≤ n
  hm : 1 ≤ m
  hN : N = n + m
  R : J → J
  g : ZMod N → J → J
  c : ZMod N → J
  β : Set J
  τ : Set J
  /-- `g j` is a branch of `R⁻¹` (Prop. 4.2(b)) -/
  R_g : ∀ j x, R (g j x) = x
  /-- the pieces cover `J` (Prop. 4.2(d)) -/
  cover : ∀ x, ∃ j, g j (R x) = x
  /-- two pieces meet at most in common corners (Prop. 4.2(d)) -/
  inter : ∀ i j, i ≠ j → range (g i) ∩ range (g j) = {c i, c (i + 1)} ∩ {c j, c (j + 1)}
  c_inj : Injective c
  /-- `β ∩ τ = Crit` (Cor. 3.4) -/
  contact : β ∩ τ = range c
  /-- `R⁻¹(β) = β ∪ τ` (Prop. 4.2(a)) -/
  pre_β : ∀ x, R x ∈ β ↔ x ∈ β ∨ x ∈ τ
  /-- `n` corners of `U_j` lie on `β` (Lemma 4.3) -/
  count_β : ∀ j, {y ∈ range c | g j y ∈ β}.ncard = n
  /-- `m` corners of `U_j` lie on `τ` (Lemma 4.3) -/
  count_τ : ∀ j, {y ∈ range c | g j y ∈ τ}.ncard = m
  /-- no critical relations (Lemma 2.8) -/
  norel : ∀ k, 1 ≤ k → ∀ i, R^[k] (c i) ∉ range c

namespace GasketSystem

variable {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m)

/-- `G_w = g_{j₀} ∘ ⋯ ∘ g_{j_{k-1}}` -/
def G : List (ZMod N) → J → J
  | [], x => x
  | j :: w, x => S.g j (G w x)

@[simp] theorem G_nil (x : J) : S.G [] x = x := rfl
@[simp] theorem G_cons (j) (w) (x : J) : S.G (j :: w) x = S.g j (S.G w x) := rfl

theorem G_append (u v : List (ZMod N)) (x : J) : S.G (u ++ v) x = S.G u (S.G v x) := by
  induction u with
  | nil => rfl
  | cons j u ih => simp [ih]

theorem R_iter_G (w : List (ZMod N)) (x : J) : S.R^[w.length] (S.G w x) = x := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.length_cons, iterate_succ_apply, G_cons, S.R_g, ih]

theorem G_injective (w) : Injective (S.G w) := by
  intro x y h
  rw [← S.R_iter_G w x, h, S.R_iter_G]

theorem G_cover (k : ℕ) (x : J) : ∃ w : List (ZMod N), w.length = k ∧ S.G w (S.R^[k] x) = x := by
  induction k generalizing x with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := S.cover x
    obtain ⟨w, hw, h⟩ := ih (S.R x)
    exact ⟨j :: w, by simp [hw], by rw [G_cons, iterate_succ_apply, h, hj]⟩

theorem c_mem_β (i) : S.c i ∈ S.β := (S.contact.symm ▸ mem_range_self i : S.c i ∈ S.β ∩ S.τ).1
theorem c_mem_τ (i) : S.c i ∈ S.τ := (S.contact.symm ▸ mem_range_self i : S.c i ∈ S.β ∩ S.τ).2

theorem R_β {x} (h : x ∈ S.β) : S.R x ∈ S.β := (S.pre_β x).2 (Or.inl h)
theorem R_τ {x} (h : x ∈ S.τ) : S.R x ∈ S.β := (S.pre_β x).2 (Or.inr h)

theorem R_iter_β {x} (h : x ∈ S.β) (k : ℕ) : S.R^[k] x ∈ S.β := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply']; exact S.R_β ih

/-- Lemma 4.5(e): `R^{-k}(β) = β ∪ τ⁰ ∪ ⋯ ∪ τ^{k-1}`. -/
theorem pre_iter_β (k : ℕ) (x : J) : S.R^[k] x ∈ S.β ↔ x ∈ S.β ∨ ∃ i < k, S.R^[i] x ∈ S.τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', S.pre_β, ih]
    constructor
    · rintro ((h | ⟨i, hi, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
      · exact Or.inr ⟨k, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
        · exact Or.inl (Or.inr ⟨i, h', h⟩)
        · exact Or.inr h

/-- The level at which a point hits `Crit` is unique (Lemma 2.8). -/
theorem level_unique {x : J} {i j : ℕ} (hi : S.R^[i] x ∈ range S.c) (hj : S.R^[j] x ∈ range S.c) : i = j := by
  wlog h : i < j generalizing i j
  · rcases Nat.lt_trichotomy i j with h' | h' | h'
    · exact absurd h' h
    · exact h'
    · exact (this hj hi h').symm
  exfalso
  obtain ⟨a, ha⟩ := hi
  apply S.norel (j - i) (by omega) a
  rw [ha, ← iterate_add_apply, Nat.sub_add_cancel h.le]; exact hj

theorem inter_crit {i j} (h : i ≠ j) {x} (h1 : x ∈ range (S.g i)) (h2 : x ∈ range (S.g j)) : x ∈ range S.c := by
  have : x ∈ range (S.g i) ∩ range (S.g j) := ⟨h1, h2⟩
  rw [S.inter i j h] at this
  rcases this.1 with h | h
  · exact ⟨i, h.symm⟩
  · exact ⟨i + 1, h.symm⟩

/-- **Lemma 4.6** (same level): boundary curves of different components of the same level are disjoint. -/
theorem same_level {w w' : List (ZMod N)} (hl : w.length = w'.length) {y y' : J} (hy : y ∈ S.τ)
    (h : S.G w y = S.G w' y') : w = w' := by
  have hyy : y = y' := by
    rw [← S.R_iter_G w y, h, hl, S.R_iter_G]
  subst hyy
  induction w generalizing w' with
  | nil => cases w' with
    | nil => rfl
    | cons => simp at hl
  | cons i u ih =>
    cases w' with
    | nil => simp at hl
    | cons j u' =>
      by_cases hij : i = j
      · subst hij
        simp only [G_cons] at h
        have h2 : S.G u y = S.G u' y := by rw [← S.R_g i (S.G u y), h, S.R_g]
        rw [ih (by simpa using hl) h2]
      · exfalso
        obtain ⟨a, ha⟩ : S.G (i :: u) y ∈ range S.c :=
          S.inter_crit hij ⟨_, rfl⟩ (by rw [h]; exact ⟨_, rfl⟩)
        have h1 := S.R_iter_G (i :: u) y
        rw [← ha] at h1
        have hβ : y ∈ S.β := h1 ▸ S.R_iter_β (S.c_mem_β a) _
        apply S.norel (i :: u).length (by simp) a
        rw [h1, ← S.contact]; exact ⟨hβ, hy⟩

/-! ### Corners and Theorem B -/

/-- The corner set `K_w` of `U_w`. -/
def K (w : List (ZMod N)) : Set J := S.G w '' range S.c

include S in
theorem N_ge : 3 ≤ N := by have := S.hn; have := S.hm; have := S.hN; omega

include S in
theorem neZero : NeZero N := ⟨by have := S.N_ge; omega⟩

theorem ncard_crit : (range S.c).ncard = N := by
  have := S.neZero
  rw [← image_univ, ncard_image_of_injective _ S.c_inj, ncard_univ, Nat.card_eq_fintype_card, ZMod.card]

theorem crit_finite : (range S.c).Finite := by
  have := S.neZero; exact finite_range _

theorem K_finite (w) : (S.K w).Finite := S.crit_finite.image _

/-- **Theorem B(a)**: every component has exactly `N = n + m` corners. -/
theorem ncard_K (w) : (S.K w).ncard = N := by
  rw [K, ncard_image_of_injective _ (S.G_injective w), S.ncard_crit]

theorem mem_K_iff {w} {x : J} : x ∈ S.K w ↔ x ∈ S.G w '' S.τ ∧ S.R^[w.length] x ∈ range S.c := by
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨_, S.c_mem_τ i, rfl⟩, by rw [S.R_iter_G]; exact ⟨i, rfl⟩⟩
  · rintro ⟨⟨y, _, rfl⟩, h⟩
    rw [S.R_iter_G] at h; exact ⟨y, h, rfl⟩

/-- **Theorem B(d)**: `∂U_w` meets `β ∪ τ⁰ ∪ ⋯ ∪ τ^{k-1}`, `k = |w|`, exactly in its corners. -/
theorem theoremB_d (w : List (ZMod N)) :
    S.G w '' S.τ ∩ {x | x ∈ S.β ∨ ∃ i < w.length, S.R^[i] x ∈ S.τ} = S.K w := by
  ext x
  rw [S.mem_K_iff]
  simp only [mem_inter_iff, mem_ofPred_eq, ← S.pre_iter_β]
  refine and_congr_right ?_
  rintro ⟨y, hy, rfl⟩
  rw [S.R_iter_G, ← S.contact]
  exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩

/-- **Theorem B(b)**: exactly `m` corners of `∂U_{wl}` lie in `τ^{k-1}`, `k-1 = |w|`, and they all lie on the boundary of
the parent `U_w`, in the edge `G_w(e_l)`, where `e_l = τ ∩ J_l`. -/
theorem theoremB_b (w : List (ZMod N)) (l : ZMod N) :
    (S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ}).ncard = m ∧
    S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ} ⊆ S.G w '' (S.τ ∩ range (S.g l)) := by
  have e : S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ}
      = S.G (w ++ [l]) '' {y ∈ range S.c | S.g l y ∈ S.τ} := by
    ext x; constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      have h' : S.R^[w.length] (S.G (w ++ [l]) y) ∈ S.τ := h
      rwa [S.G_append, S.R_iter_G] at h'
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      change S.R^[w.length] (S.G (w ++ [l]) y) ∈ S.τ
      rw [S.G_append, S.R_iter_G]; exact h
  refine ⟨by rw [e, ncard_image_of_injective _ (S.G_injective _), S.count_τ], ?_⟩
  rw [e]
  rintro _ ⟨y, ⟨_, h⟩, rfl⟩
  exact ⟨S.g l y, ⟨h, ⟨y, rfl⟩⟩, by rw [S.G_append]; rfl⟩

/-- **Theorem B(c)**: the other `n` corners of `∂U_{wl}` lie in `β ∪ τ⁰ ∪ ⋯ ∪ τ^{k-2}`, and in the arc `G_w(a_l)`,
where `a_l = β ∩ J_l`. -/
theorem theoremB_c (w : List (ZMod N)) (l : ZMod N) :
    (S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ}).ncard = n ∧
    S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ} ⊆ S.G w '' (S.β ∩ range (S.g l)) ∧
    S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ} ⊆ {x | x ∈ S.β ∨ ∃ i < w.length, S.R^[i] x ∈ S.τ} := by
  have h1 := (S.theoremB_b w l).1
  have h2 := ncard_inter_add_ncard_sdiff_eq_ncard (S.K (w ++ [l])) {x | S.R^[w.length] x ∈ S.τ} (S.K_finite _)
  rw [h1, S.ncard_K] at h2
  have h3 : S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ} ⊆ S.G w '' (S.β ∩ range (S.g l)) := by
    rintro _ ⟨⟨y, ⟨i, rfl⟩, rfl⟩, h⟩
    have h' : S.R^[w.length] (S.G (w ++ [l]) (S.c i)) ∉ S.τ := h
    rw [S.G_append, S.R_iter_G] at h'
    refine ⟨S.g l (S.c i), ⟨?_, ⟨_, rfl⟩⟩, by rw [S.G_append]; rfl⟩
    have : S.R (S.g l (S.c i)) ∈ S.β := by rw [S.R_g]; exact S.c_mem_β i
    exact ((S.pre_β _).1 this).resolve_right h'
  refine ⟨by have := S.hN; omega, h3, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h3 hx
  change S.G w y ∈ S.β ∨ _
  rw [← S.pre_iter_β, S.R_iter_G]; exact hy.1

include S in
/-- The corners in Theorem B(b),(c) lie in the *interior* of the arcs `G_w(e_l)`, `G_w(a_l)`: the end points of `a_l` and `e_l` are
critical points, and `g_l(Crit)` contains no critical point. -/
theorem corners_interior (w : List (ZMod N)) (l : ZMod N) {A : Set J} {x : J} (hx : x ∈ S.K (w ++ [l]))
    (h : x ∈ S.G w '' A) : x ∈ S.G w '' (A \ range S.c) := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨_, ⟨i, rfl⟩, h2⟩ := hx
  refine ⟨y, ⟨hy, fun hc => ?_⟩, rfl⟩
  rw [S.G_append] at h2
  have h3 : S.g l (S.c i) = y := S.G_injective w h2
  obtain ⟨k, hk⟩ := hc
  apply S.norel 1 le_rfl k
  rw [iterate_one, hk, ← h3, S.R_g]; exact ⟨i, rfl⟩

/-! ### Theorem C -/

/-- Names of the Fatou components: `none` is the basin `B`, `some w` is `U_w`; `some []` is the trap door `T`. -/
abbrev Comp (N : ℕ) := Option (List (ZMod N))

/-- Boundary of a component. -/
def bd : Comp N → Set J
  | none => S.β
  | some w => S.G w '' S.τ

/-- depth + 1: `0` for `B`, `|w| + 1` for `U_w`. -/
def dep : Comp N → ℕ
  | none => 0
  | some w => w.length + 1

/-- The contact number. -/
noncomputable def cn (E E' : Comp N) : ℕ := (S.bd E ∩ S.bd E').ncard

theorem bd_subset {E : Comp N} {k : ℕ} (h : dep E ≤ k) {x} (hx : x ∈ S.bd E) : S.R^[k] x ∈ S.β := by
  cases E with
  | none => exact S.R_iter_β hx k
  | some w =>
    rw [S.pre_iter_β]
    obtain ⟨y, hy, rfl⟩ := hx
    exact Or.inr ⟨w.length, h, by rw [S.R_iter_G]; exact hy⟩

/-- **Theorem C(b)**, first part: contacts with a component of smaller depth are corners. -/
theorem contacts_corners {E : Comp N} {w} (h : dep E ≤ w.length) : S.bd E ∩ S.bd (some w) ⊆ S.K w := by
  rintro x ⟨h1, h2⟩
  rw [← S.theoremB_d]
  exact ⟨h2, (S.pre_iter_β _ _).1 (S.bd_subset h h1)⟩

/-- **Theorem C(b)**, second part: components of equal depth do not touch. -/
theorem contacts_equal {E E' : Comp N} (hne : E ≠ E') (h : dep E = dep E') : S.bd E ∩ S.bd E' = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨h1, h2⟩
  cases E with
  | none => cases E' with
    | none => exact hne rfl
    | some w => simp [dep] at h
  | some w => cases E' with
    | none => simp [dep] at h
    | some w' =>
      obtain ⟨y, hy, rfl⟩ := h1
      obtain ⟨y', hy', h'⟩ := h2
      exact hne (congrArg some (S.same_level (by simpa [dep] using h) hy h'.symm))

theorem contact_level {E E' : Comp N} (hne : E ≠ E') {x} (h1 : x ∈ S.bd E) (h2 : x ∈ S.bd E') :
    dep E ≠ dep E' ∧ ∃ k, k + 1 = max (dep E) (dep E') ∧ S.R^[k] x ∈ range S.c := by
  have hd : dep E ≠ dep E' := by
    intro h
    have := S.contacts_equal hne h
    exact (this ▸ (⟨h1, h2⟩ : x ∈ S.bd E ∩ S.bd E') : x ∈ (∅ : Set J))
  refine ⟨hd, ?_⟩
  wlog hlt : dep E < dep E' generalizing E E'
  · obtain ⟨k, hk, h⟩ := this hne.symm h2 h1 hd.symm (by omega)
    exact ⟨k, by rw [hk, max_comm], h⟩
  cases E' with
  | none => simp [dep] at hlt
  | some w =>
    refine ⟨w.length, ?_, ?_⟩
    · rw [max_eq_right hlt.le]; rfl
    · exact (S.mem_K_iff.1 (S.contacts_corners (Nat.lt_succ_iff.mp hlt) ⟨h1, h2⟩)).2

/-- **Theorem C(c)**, first part: no point lies on the boundary of three components. -/
theorem no_three {E₁ E₂ E₃ : Comp N} (h12 : E₁ ≠ E₂) (h13 : E₁ ≠ E₃) (h23 : E₂ ≠ E₃) {x}
    (h1 : x ∈ S.bd E₁) (h2 : x ∈ S.bd E₂) (h3 : x ∈ S.bd E₃) : False := by
  obtain ⟨d12, a, ha, ha'⟩ := S.contact_level h12 h1 h2
  obtain ⟨d13, b, hb, hb'⟩ := S.contact_level h13 h1 h3
  obtain ⟨d23, e, he, he'⟩ := S.contact_level h23 h2 h3
  have := S.level_unique ha' hb'
  have := S.level_unique ha' he'
  omega

/-- **Theorem C(c)**, second part: a point lies on two boundaries iff it belongs to `⋃ R^{-k}(Crit)`. -/
theorem double_point_iff (x : J) :
    (∃ E E' : Comp N, E ≠ E' ∧ x ∈ S.bd E ∧ x ∈ S.bd E') ↔ ∃ k, S.R^[k] x ∈ range S.c := by
  constructor
  · rintro ⟨E, E', hne, h1, h2⟩
    obtain ⟨_, k, _, hk⟩ := S.contact_level hne h1 h2
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨w, hw, hG⟩ := S.G_cover k x
    have hx : x ∈ S.K w := ⟨_, hk, hG⟩
    have hbd : x ∈ S.bd (some w) := (S.mem_K_iff.1 hx).1
    have hβ : S.R^[w.length] x ∈ S.β := by
      rw [hw]; exact (S.contact.symm ▸ hk : S.R^[k] x ∈ S.β ∩ S.τ).1
    rcases (S.pre_iter_β _ _).1 hβ with h | ⟨i, hi, h⟩
    · exact ⟨none, some w, by simp, h, hbd⟩
    · obtain ⟨u, hu, hG'⟩ := S.G_cover i x
      refine ⟨some u, some w, ?_, ⟨_, h, hG'⟩, hbd⟩
      intro h'; rw [Option.some.injEq] at h'; subst h'; omega

theorem cn_comm (E E' : Comp N) : S.cn E E' = S.cn E' E := by unfold cn; rw [inter_comm]

/-- **Theorem C(d)**: `c(B,T) = N`. -/
theorem cn_B_T : S.cn none (some []) = N := by
  have : S.bd none ∩ S.bd (some []) = range S.c := by
    rw [← S.contact]; change S.β ∩ (S.G [] '' S.τ) = _
    congr 1; ext x; simp
  rw [cn, this, S.ncard_crit]

theorem parent_contacts (w : List (ZMod N)) (l : ZMod N) :
    S.bd (some w) ∩ S.bd (some (w ++ [l])) = S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ} := by
  ext x; constructor
  · intro hx
    refine ⟨S.contacts_corners (by simp [dep]) hx, ?_⟩
    obtain ⟨⟨y, hy, rfl⟩, _⟩ := hx
    change S.R^[w.length] (S.G w y) ∈ S.τ
    rw [S.R_iter_G]; exact hy
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (S.theoremB_b w l).2 hx
    exact ⟨⟨y, hy.1, rfl⟩, (S.mem_K_iff.1 hx.1).1⟩

/-- **Theorem C(d)**: a component has contact number `m` with its parent. -/
theorem cn_parent (w : List (ZMod N)) (l : ZMod N) : S.cn (some w) (some (w ++ [l])) = m := by
  rw [cn, S.parent_contacts, (S.theoremB_b w l).1]

/-- Contacts of `U_{wl}` with a component of smaller depth which is not the parent are among the other `n` corners. -/
theorem other_contacts {E : Comp N} {w : List (ZMod N)} {l : ZMod N} (hE : E ≠ some w) (hd : dep E ≤ w.length + 1) :
    S.bd E ∩ S.bd (some (w ++ [l])) ⊆ S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ} := by
  intro x hx
  have hK := S.contacts_corners (by simpa using hd) hx
  refine ⟨hK, fun h => ?_⟩
  have h3 : x ∈ S.bd (some w) ∩ S.bd (some (w ++ [l])) := by rw [S.parent_contacts]; exact ⟨hK, h⟩
  refine S.no_three hE ?_ ?_ hx.1 h3.1 hx.2
  · rintro rfl; simp [dep] at hd
  · intro h; rw [Option.some.injEq] at h; have := congrArg List.length h; simp at this

/-- **Theorem C(d)**: each of the other `n` corners lies on exactly one further component, of depth `≤ |wl| - 2`
(in terms of `dep = depth + 1`: `dep E ≤ |w|`). -/
theorem other_corner_component {w : List (ZMod N)} {l : ZMod N} {x : J}
    (hx : x ∈ S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ}) :
    ∃! E : Comp N, E ≠ some (w ++ [l]) ∧ x ∈ S.bd E ∧ dep E ≤ w.length := by
  have hbd : x ∈ S.bd (some (w ++ [l])) := (S.mem_K_iff.1 hx.1).1
  have ex : ∃ E : Comp N, E ≠ some (w ++ [l]) ∧ x ∈ S.bd E ∧ dep E ≤ w.length := by
    rcases (S.theoremB_c w l).2.2 hx with h | ⟨i, hi, h⟩
    · exact ⟨none, by simp, h, by simp [dep]⟩
    · obtain ⟨u, hu, hG⟩ := S.G_cover i x
      refine ⟨some u, ?_, ⟨_, h, hG⟩, by simp only [dep]; omega⟩
      intro h'; rw [Option.some.injEq] at h'; subst h'; simp at hu; omega
  obtain ⟨E, h1, h2, h3⟩ := ex
  refine ⟨E, ⟨h1, h2, h3⟩, ?_⟩
  rintro E' ⟨h1', h2', _⟩
  by_contra hne
  exact S.no_three hne h1' h1 h2' h2 hbd

theorem cn_other {E : Comp N} {w : List (ZMod N)} {l : ZMod N} (hE : E ≠ some w) (hd : dep E ≤ w.length + 1) :
    S.cn E (some (w ++ [l])) ≤ n := by
  exact (ncard_le_ncard (S.other_contacts hE hd) ((S.K_finite _).sdiff)).trans (S.theoremB_c w l).1.le

/-- **Theorem C(d)**: every pair other than `{B,T}` has contact number at most `max n m < N`. -/
theorem cn_le {E E' : Comp N} (hne : E ≠ E') (h1 : ¬(E = none ∧ E' = some [])) (h2 : ¬(E = some [] ∧ E' = none)) :
    S.cn E E' ≤ max n m := by
  wlog hle : dep E ≤ dep E' generalizing E E'
  · rw [S.cn_comm]
    exact this hne.symm (fun h => h2 ⟨h.2, h.1⟩) (fun h => h1 ⟨h.2, h.1⟩) (by omega)
  rcases Nat.eq_or_lt_of_le hle with h | h
  · rw [cn, S.contacts_equal hne h]; simp
  cases E' with
  | none => simp [dep] at h
  | some w =>
    rcases List.eq_nil_or_concat' w with rfl | ⟨w', l, rfl⟩
    · cases E with
      | none => exact absurd ⟨rfl, rfl⟩ h1
      | some u => simp [dep] at h
    · by_cases hp : E = some w'
      · subst hp; rw [S.cn_parent]; exact le_max_right _ _
      · refine (S.cn_other hp ?_).trans (le_max_left _ _)
        simp [dep] at h ⊢; exact h

include S in
theorem max_lt_N : max n m < N := by have := S.hn; have := S.hm; have := S.hN; omega

/-- **Theorem C(e)**: the contact graph is connected: every component is joined to `B` by a chain of touching components. -/
theorem contact_graph_connected (E : Comp N) :
    Relation.ReflTransGen (fun E E' => E ≠ E' ∧ (S.bd E ∩ S.bd E').Nonempty) none E := by
  cases E with
  | none => exact .refl
  | some w =>
    induction w using List.reverseRecOn with
    | nil => exact .single ⟨by simp, ⟨S.c 0, S.c_mem_β 0, S.c 0, S.c_mem_τ 0, rfl⟩⟩
    | append_singleton w l ih =>
      refine ih.tail ⟨?_, ?_⟩
      · intro h; rw [Option.some.injEq] at h; have := congrArg List.length h; simp at this
      · apply nonempty_of_ncard_ne_zero
        have := S.cn_parent w l; rw [cn] at this
        rw [this]; have := S.hm; omega

/-! ### Recognising the depth of a component, and Theorem D(c) -/

/-- A component of depth at least one is recognised by its contact numbers. -/
theorem recognise_parent {w : List (ZMod N)} {l : ZMod N} {E₁ E₂ : Comp N} (hne : E₁ ≠ E₂)
    (h1 : dep E₁ ≤ w.length + 1) (h2 : dep E₂ ≤ w.length + 1)
    (hs : S.cn E₁ (some (w ++ [l])) + S.cn E₂ (some (w ++ [l])) = N) : E₁ = some w ∨ E₂ = some w := by
  by_contra hcon
  push Not at hcon
  have s1 := S.other_contacts (l := l) hcon.1 h1
  have s2 := S.other_contacts (l := l) hcon.2 h2
  have hfin := (S.K_finite (w ++ [l])).sdiff (t := {x | S.R^[w.length] x ∈ S.τ})
  have hdisj : Disjoint (S.bd E₁ ∩ S.bd (some (w ++ [l]))) (S.bd E₂ ∩ S.bd (some (w ++ [l]))) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    refine S.no_three hne ?_ ?_ hx.1 hx'.1 hx.2
    · rintro rfl; simp [dep] at h1
    · rintro rfl; simp [dep] at h2
  have := ncard_le_ncard (union_subset s1 s2) hfin
  rw [ncard_union_eq hdisj (hfin.subset s1) (hfin.subset s2), (S.theoremB_c w l).1] at this
  unfold cn at hs
  have := S.hm; have := S.hN; omega

theorem depth_one_contacts (j : ZMod N) : S.cn none (some [j]) = n ∧ S.cn (some []) (some [j]) = m := by
  refine ⟨?_, S.cn_parent [] j⟩
  have h := (S.theoremB_c [] j).1
  refine Eq.trans (congrArg ncard ?_) h
  apply Subset.antisymm
  · exact S.other_contacts (w := []) (l := j) (by simp) (by simp [dep])
  · intro x hx
    refine ⟨?_, (S.mem_K_iff.1 hx.1).1⟩
    have h' : x ∈ S.β ∨ ∃ i < ([] : List (ZMod N)).length, S.R^[i] x ∈ S.τ := (S.theoremB_c [] j).2.2 hx
    rcases h' with h' | ⟨i, hi, _⟩
    · exact h'
    · exact absurd hi (Nat.not_lt_zero i)

/-- A component with `n` contacts, from the geometric input `harc`: `R(a_j)` contains one of the arcs `a_l`. -/
theorem exists_grandchild {j l : ZMod N} (harc : ∀ y ∈ S.β, y ∈ range (S.g l) → S.g j y ∈ S.β) :
    S.cn none (some [j, l]) = n ∧ S.cn (some [j]) (some [j, l]) = m := by
  refine ⟨?_, S.cn_parent [j] l⟩
  have h := (S.theoremB_c [j] l).1
  refine Eq.trans (congrArg ncard ?_) h
  apply Subset.antisymm
  · exact S.other_contacts (w := [j]) (l := l) (by simp) (by simp [dep])
  · intro x hx
    refine ⟨?_, (S.mem_K_iff.1 hx.1).1⟩
    obtain ⟨y, hy, rfl⟩ := (S.theoremB_c [j] l).2.1 hx
    exact harc y hy.1 hy.2

end GasketSystem

open GasketSystem

/-- **Theorem D(c)**, combinatorial core. A bijection `Φ` between the Fatou components of two maps which preserves contact
numbers (as every homeomorphism of the sphere with `Φ(J) = J'` induces) forces `(n,m) = (n',m')`; and if `n ≠ m` it maps
`B` to `B'` and `T` to `T'`. `harc` is the input of `exists_grandchild`. -/
theorem theoremD_c {J J' : Type*} {N n m N' n' m' : ℕ} (S : GasketSystem J N n m) (S' : GasketSystem J' N' n' m')
    (harc : ∃ j l, ∀ y ∈ S.β, y ∈ range (S.g l) → S.g j y ∈ S.β)
    (Φ : Comp N ≃ Comp N') (hΦ : ∀ E E', S'.cn (Φ E) (Φ E') = S.cn E E') :
    (n = n' ∧ m = m') ∧ (n ≠ m → Φ none = none ∧ Φ (some []) = some []) := by
  have hN1 : N ≤ N' := by
    have h := hΦ none (some [])
    rw [S.cn_B_T] at h
    by_cases hc : (Φ none = none ∧ Φ (some []) = some []) ∨ (Φ none = some [] ∧ Φ (some []) = none)
    · rcases hc with hc | hc
      · rw [hc.1, hc.2, S'.cn_B_T] at h; omega
      · rw [hc.1, hc.2, S'.cn_comm, S'.cn_B_T] at h; omega
    · push Not at hc
      have := S'.cn_le (E := Φ none) (E' := Φ (some [])) (by simp) (fun h => hc.1 h.1 h.2) (fun h => hc.2 h.1 h.2)
      have := S'.max_lt_N; omega
  have hpair : (Φ none = none ∧ Φ (some []) = some []) ∨ (Φ none = some [] ∧ Φ (some []) = none) := by
    by_contra hc
    push Not at hc
    have h := hΦ none (some [])
    rw [S.cn_B_T] at h
    -- the pair which `Φ` maps to `{B',T'}` has contact number `N' ≥ N`, so it is `{B,T}`
    have h' := hΦ (Φ.symm none) (Φ.symm (some []))
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply, S'.cn_B_T] at h'
    by_cases h1 : Φ.symm none = none ∧ Φ.symm (some []) = some []
    · refine hc.1 ?_ ?_
      · exact ((Φ.symm_apply_eq).1 h1.1).symm
      · exact ((Φ.symm_apply_eq).1 h1.2).symm
    by_cases h2 : Φ.symm none = some [] ∧ Φ.symm (some []) = none
    · refine hc.2 ?_ ?_
      · rw [← h2.2, Φ.apply_symm_apply]
      · rw [← h2.1, Φ.apply_symm_apply]
    have := S.cn_le (E := Φ.symm none) (E' := Φ.symm (some [])) (by simp) h1 h2
    have := S.max_lt_N; omega
  have hNN : N = N' := by
    have h := hΦ none (some [])
    rw [S.cn_B_T] at h
    rcases hpair with hc | hc
    · rw [hc.1, hc.2, S'.cn_B_T] at h; omega
    · rw [hc.1, hc.2, S'.cn_comm, S'.cn_B_T] at h; omega
  have e1 := S.hN
  have e2 := S'.hN
  obtain ⟨j, l, harc⟩ := harc
  -- the image of a component of depth one has depth one
  have hone : ∃ i, Φ (some [j]) = some [i] := by
    have hb := S.depth_one_contacts j
    have s : S'.cn none (Φ (some [j])) + S'.cn (some []) (Φ (some [j])) = N' := by
      rcases hpair with hc | hc
      · rw [← hc.1, ← hc.2, hΦ, hΦ, hb.1, hb.2]; omega
      · have h1 := hΦ none (some [j]); have h2 := hΦ (some []) (some [j])
        rw [hc.1, hb.1] at h1; rw [hc.2, hb.2] at h2; omega
    have ne1 : Φ (some [j]) ≠ none := by
      rcases hpair with hc | hc
      · rw [← hc.1]; simp
      · rw [← hc.2]; simp
    have ne2 : Φ (some [j]) ≠ some [] := by
      rcases hpair with hc | hc
      · rw [← hc.2]; simp
      · rw [← hc.1]; simp
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp ne1
    rw [hw] at s ne2 ⊢
    rcases List.eq_nil_or_concat' w with rfl | ⟨u, i, rfl⟩
    · exact absurd rfl ne2
    · rcases S'.recognise_parent (by simp) (by simp [dep]) (by simp [dep]) s with h | h
      · simp at h
      · rw [Option.some.injEq] at h; subst h; exact ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := hone
  have hb := S.depth_one_contacts j
  have hb' := S'.depth_one_contacts i
  rcases hpair with hc | hc
  · have h1 := hΦ none (some [j])
    rw [hc.1, hi, hb.1, hb'.1] at h1
    exact ⟨⟨h1.symm, by omega⟩, fun _ => hc⟩
  · have h1 := hΦ none (some [j])
    rw [hc.1, hi, hb.1, hb'.2] at h1
    -- now `n = m'`, `m = n'`; the grandchild gives `m = m'`
    have hg := S.exists_grandchild harc
    have k1 := hΦ none (some [j, l])
    have k2 := hΦ (some [j]) (some [j, l])
    rw [hc.1, hg.1] at k1
    rw [hi, hg.2] at k2
    have ne1 : Φ (some [j, l]) ≠ none := by rw [← hc.2]; simp
    have ne2 : Φ (some [j, l]) ≠ some [] := by rw [← hc.1]; simp
    have ne3 : Φ (some [j, l]) ≠ some [i] := by rw [← hi]; simp
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp ne1
    rw [hw] at k1 k2 ne2 ne3
    rcases List.eq_nil_or_concat' w with rfl | ⟨u, r, rfl⟩
    · exact absurd rfl ne2
    have hu : 1 ≤ u.length := by
      by_contra h
      have : u = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      have := S'.contacts_equal (E := some [i]) (E' := some ([] ++ [r])) (Ne.symm ne3) (by simp [dep])
      rw [cn, this, ncard_empty] at k2
      have := S.hm; omega
    rcases S'.recognise_parent (E₁ := some []) (E₂ := some [i]) (by simp) (by simp [dep]) (by simpa [dep] using hu)
      (by rw [k1, k2]; omega) with h | h
    · rw [Option.some.injEq] at h; subst h; simp at hu
    · rw [Option.some.injEq] at h; subst h
      rw [S'.cn_parent] at k2
      have : n = m := by omega
      exact ⟨⟨by omega, by omega⟩, fun h => absurd this h⟩

end Gasket
