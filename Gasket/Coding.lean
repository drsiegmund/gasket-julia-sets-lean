import Gasket.Cells
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Compactness.Compact

/-!
# Section 7: addresses and the decision procedure (Theorem E)
-/

namespace Gasket

open Function Set Filter Topology

/-- shift -/
def sh {A : Type*} (s : ℕ → A) : ℕ → A := fun i => s (i + 1)

/-- the first `k` letters of `s` -/
def pre {A : Type*} (s : ℕ → A) : ℕ → List A
  | 0 => []
  | k + 1 => s 0 :: pre (sh s) k

theorem pre_length {A : Type*} (s : ℕ → A) (k : ℕ) : (pre s k).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [pre, ih]

namespace GasketSystem

variable {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m)

theorem g_injective (j) : Injective (S.g j) := fun x y h => by rw [← S.R_g j x, h, S.R_g]

/-- `s` is an address of `x`: `x` lies in `J_{s_0⋯s_{k-1}}` for all `k`. -/
def IsAddr (s : ℕ → ZMod N) (x : J) : Prop := ∀ k, x ∈ range (S.G (pre s k))

variable {S}

/-- `R` acts on addresses as the shift. -/
theorem isAddr_iff {s : ℕ → ZMod N} {x : J} : S.IsAddr s x ↔ x ∈ range (S.g (s 0)) ∧ S.IsAddr (sh s) (S.R x) := by
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · obtain ⟨y, hy⟩ := h 1; exact ⟨y, hy⟩
    · obtain ⟨y, hy⟩ := h (k + 1)
      exact ⟨y, by rw [← hy]; exact (S.R_g _ _).symm⟩
  · rintro ⟨⟨z, rfl⟩, h⟩ k
    rw [S.R_g] at h
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k => obtain ⟨y, hy⟩ := h k; exact ⟨y, by rw [← hy]; rfl⟩

theorem exists_addr (x : J) : ∃ s, S.IsAddr s x := by
  choose f hf using S.cover
  refine ⟨fun i => f (S.R^[i] x), ?_⟩
  intro k
  induction k generalizing x with
  | zero => exact ⟨x, rfl⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih (S.R x)
    refine ⟨y, ?_⟩
    change S.g (f x) (S.G (pre (sh fun i => f (S.R^[i] x)) k) y) = x
    have : (sh fun i => f (S.R^[i] x)) = fun i => f (S.R^[i] (S.R x)) := by
      funext i; simp [sh, iterate_succ_apply]
    rw [this, hy, hf]

/-- Points whose orbit avoids `Crit` have only one address (Lemma 7.1(b)). -/
theorem addr_unique {x : J} (hx : ∀ k, S.R^[k] x ∉ range S.c) {s t : ℕ → ZMod N} (hs : S.IsAddr s x)
    (ht : S.IsAddr t x) : s = t := by
  have key : ∀ k, ∀ x : J, (∀ k, S.R^[k] x ∉ range S.c) → ∀ s t : ℕ → ZMod N, S.IsAddr s x → S.IsAddr t x →
      s k = t k := by
    intro k
    induction k with
    | zero =>
      intro x hx s t hs ht
      by_contra hne
      exact hx 0 (S.inter_crit hne (isAddr_iff.1 hs).1 (isAddr_iff.1 ht).1)
    | succ k ih =>
      intro x hx s t hs ht
      exact ih (S.R x) (fun j => by rw [← iterate_succ_apply]; exact hx _) (sh s) (sh t)
        (isAddr_iff.1 hs).2 (isAddr_iff.1 ht).2
  exact funext fun k => key k x hx s t hs ht

/-- the critical values `v_j` -/
def v (S : GasketSystem J N n m) (j : ZMod N) : J := S.R (S.c j)

theorem v_orbit (j : ZMod N) (k : ℕ) : S.R^[k] (S.v j) ∉ range S.c := by
  rw [v, ← iterate_succ_apply]; exact S.norel _ (by omega) j

theorem c_mem_right (j : ZMod N) : S.c j ∈ range (S.g j) := by
  have := S.neZero
  have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
  have hne : j - 1 ≠ j := by simp
  have : S.c j ∈ range (S.g (j - 1)) ∩ range (S.g j) := by
    rw [S.inter _ _ hne]; simp
  exact this.2

theorem c_mem_left (j : ZMod N) : S.c (j + 1) ∈ range (S.g j) := by
  have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
  have hne : j ≠ j + 1 := by simp
  have : S.c (j + 1) ∈ range (S.g j) ∩ range (S.g (j + 1)) := by
    rw [S.inter _ _ hne]; simp
  exact this.1

theorem g_v {j l : ZMod N} (h : S.c j ∈ range (S.g l)) : S.g l (S.v j) = S.c j := by
  obtain ⟨y, hy⟩ := h; rw [v, ← hy, S.R_g]

include S in
theorem two_ne : (1 : ZMod N) + 1 ≠ 0 := by
  have := S.N_ge
  intro h
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by push_cast; rw [← h]; norm_num
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)

/-- A common point of two different pieces: they are neighbours `j`, `j+1` and the point is `c_{j+1}`. -/
theorem common_point {a b : ZMod N} (hab : a ≠ b) {x : J} (h1 : x ∈ range (S.g a)) (h2 : x ∈ range (S.g b)) :
    (b = a + 1 ∧ x = S.c b) ∨ (a = b + 1 ∧ x = S.c a) := by
  have : x ∈ range (S.g a) ∩ range (S.g b) := ⟨h1, h2⟩
  rw [S.inter a b hab] at this
  obtain ⟨h1, h2⟩ := this
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (S.c_inj (h1.symm.trans h2)) hab
  · exact Or.inr ⟨S.c_inj (h1.symm.trans h2), h1⟩
  · exact Or.inl ⟨(S.c_inj (h1.symm.trans h2)).symm, h2⟩
  · exact absurd (add_right_cancel (S.c_inj ((mem_singleton_iff.1 h1).symm.trans h2))) hab

/-! ### The combinatorics of the procedure -/

/-- An automorphism `σ(l) = εl + r` of the cyclic graph on `ℤ/N`: `(true, r)` is `l ↦ l + r`, `(false, r)` is
`l ↦ -l + r`. -/
abbrev Aut (N : ℕ) := Bool × ZMod N

/-- action on letters -/
def act (σ : Aut N) (l : ZMod N) : ZMod N := if σ.1 then l + σ.2 else -l + σ.2

/-- induced action on the indices of the critical points (`c_l` lies between `J_{l-1}` and `J_l`) -/
def cor (σ : Aut N) (j : ZMod N) : ZMod N := if σ.1 then act σ j else act σ j + 1

/-- inverse -/
def ainv (σ : Aut N) (l : ZMod N) : ZMod N := if σ.1 then l - σ.2 else -l + σ.2

@[simp] theorem act_ainv (σ : Aut N) (l) : act σ (ainv σ l) = l := by
  rcases σ with ⟨_ | _, r⟩ <;> simp [act, ainv]

@[simp] theorem ainv_act (σ : Aut N) (l) : ainv σ (act σ l) = l := by
  rcases σ with ⟨_ | _, r⟩ <;> simp [act, ainv]

theorem act_injective (σ : Aut N) : Injective (act σ) := fun a b h => by
  rw [← ainv_act σ a, h, ainv_act]

/-- The set of postcritical points `P = {R^k(v_j)}`. -/
def PC (S : GasketSystem J N n m) : Set J := {x | ∃ k j, x = S.R^[k] (S.v j)}

theorem PC_orbit {x : J} (hx : x ∈ S.PC) (k : ℕ) : S.R^[k] x ∉ range S.c := by
  obtain ⟨i, j, rfl⟩ := hx; rw [← iterate_add_apply]; exact v_orbit j _

theorem PC_R {x : J} (hx : x ∈ S.PC) : S.R x ∈ S.PC := by
  obtain ⟨i, j, rfl⟩ := hx; exact ⟨i + 1, j, by rw [iterate_succ_apply']⟩

theorem v_mem_PC (j) : S.v j ∈ S.PC := ⟨0, j, rfl⟩

/-- `X_l = J_l ∖ {c_l, c_{l+1}}` -/
def X (S : GasketSystem J N n m) (l : ZMod N) : Set J := range (S.g l) \ {S.c l, S.c (l + 1)}

theorem PC_mem_X {x : J} (hx : x ∈ S.PC) {l} : x ∈ S.X l ↔ x ∈ range (S.g l) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have := PC_orbit hx 0
  rintro (h' | h')
  · exact this ⟨_, h'.symm⟩
  · exact this ⟨_, h'.symm⟩

end GasketSystem

open GasketSystem

section Procedure

variable {J J' : Type*} {N n m n' m' : ℕ} (S : GasketSystem J N n m) (S' : GasketSystem J' N n' m')

/-- `σ` is compatible with the constraint set `F`. -/
def Compatible (F : Set (J × J')) (σ : Aut N) : Prop :=
  ∀ p ∈ F, ∀ l, p.1 ∈ S.X l → p.2 ∈ S'.X (act σ l)

/-- The child `F^{σ,l}` (literally as in the article). -/
def child (F : Set (J × J')) (σ : Aut N) (l : ZMod N) : Set (J × J') :=
  {q | ∃ p ∈ F, p.1 ∈ S.X l ∧ q = (S.R p.1, S'.R p.2)} ∪
    (if σ.1 then {(S.v l, S'.v (act σ l)), (S.v (l + 1), S'.v (act σ l + 1))}
     else {(S.v l, S'.v (act σ l + 1)), (S.v (l + 1), S'.v (act σ l))})

/-- A consistent family of constraint sets. -/
def Consistent (𝒢 : Set (Set (J × J'))) : Prop :=
  (∀ F ∈ 𝒢, F ⊆ S.PC ×ˢ S'.PC) ∧
  ∀ F ∈ 𝒢, ∃ σ : Aut N, Compatible S S' F σ ∧ ∀ l, child S S' F σ l ∈ 𝒢

variable {S S'}

theorem child_left (F : Set (J × J')) (σ : Aut N) (l) : (S.v l, S'.v (cor σ l)) ∈ child S S' F σ l := by
  right
  rcases σ with ⟨_ | _, r⟩
  · simp [cor]
  · simp [cor]

theorem child_right (F : Set (J × J')) (σ : Aut N) (l) :
    (S.v (l + 1), S'.v (cor σ (l + 1))) ∈ child S S' F σ l := by
  right
  rcases σ with ⟨_ | _, r⟩
  · have : cor (false, r) (l + 1) = act (false, r) l := by simp [cor, act]; ring
    rw [this]; simp
  · have : cor (true, r) (l + 1) = act (true, r) l + 1 := by simp [cor, act]; ring
    rw [this]; simp

/-- the corner `c'_{cor σ (j+1)}` lies in both image pieces -/
theorem cor_mem (σ : Aut N) (j) :
    S'.c (cor σ (j + 1)) ∈ range (S'.g (act σ j)) ∧ S'.c (cor σ (j + 1)) ∈ range (S'.g (act σ (j + 1))) := by
  rcases σ with ⟨_ | _, r⟩
  · have : cor (false, r) (j + 1) = act (false, r) j := by simp [cor, act]; ring
    refine ⟨by rw [this]; exact c_mem_right _, ?_⟩
    change S'.c (act (false, r) (j + 1) + 1) ∈ _
    exact c_mem_left _
  · have : cor (true, r) (j + 1) = act (true, r) j + 1 := by simp [cor, act]; ring
    refine ⟨by rw [this]; exact c_mem_left _, ?_⟩
    change S'.c (act (true, r) (j + 1)) ∈ _
    exact c_mem_right _

section Tree
variable (S S') (ch : Set (J × J') → Aut N)

/-- the constraint sets along the word `s` -/
def st (F : Set (J × J')) (s : ℕ → ZMod N) : ℕ → Set (J × J')
  | 0 => F
  | k + 1 => child S S' (st F s k) (ch (st F s k)) (s k)

/-- the map `Φ` on addresses -/
def Phi (F : Set (J × J')) (s : ℕ → ZMod N) (k : ℕ) : ZMod N := act (ch (st S S' ch F s k)) (s k)

variable {S S' ch}

theorem st_succ (F) (s : ℕ → ZMod N) (k) :
    st S S' ch F s (k + 1) = st S S' ch (child S S' F (ch F) (s 0)) (sh s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change child S S' (st S S' ch F s (k + 1)) (ch (st S S' ch F s (k + 1))) (s (k + 1)) = _
    rw [ih]; rfl

theorem sh_Phi (F) (s : ℕ → ZMod N) :
    sh (Phi S S' ch F s) = Phi S S' ch (child S S' F (ch F) (s 0)) (sh s) := by
  funext k; change act (ch (st S S' ch F s (k + 1))) (s (k + 1)) = _
  rw [st_succ]; rfl

theorem st_congr (F) {s t : ℕ → ZMod N} {k} (h : ∀ i < k, s i = t i) : st S S' ch F s k = st S S' ch F t k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [st]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem Phi_injective (F) : Injective (Phi S S' ch F) := by
  intro s t h
  have : ∀ k, ∀ i < k, s i = t i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact ih i h'
      · have h1 := congrFun h i
        simp only [Phi] at h1
        rw [st_congr F ih] at h1
        exact act_injective _ h1
  exact funext fun k => this (k + 1) k (by omega)

/-- states for the inverse map -/
def st' (S : GasketSystem J N n m) (S' : GasketSystem J' N n' m') (ch : Set (J × J') → Aut N)
    (F : Set (J × J')) (t : ℕ → ZMod N) : ℕ → Set (J × J')
  | 0 => F
  | k + 1 => child S S' (st' S S' ch F t k) (ch (st' S S' ch F t k)) (ainv (ch (st' S S' ch F t k)) (t k))

theorem Phi_surjective (F) : Surjective (Phi S S' ch F) := by
  intro t
  let s : ℕ → ZMod N := fun k => ainv (ch (st' S S' ch F t k)) (t k)
  have h : ∀ k, st S S' ch F s k = st' S S' ch F t k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [st, st']; rw [ih]
  refine ⟨s, funext fun k => ?_⟩
  change act (ch (st S S' ch F s k)) (s k) = t k
  rw [h]; exact act_ainv _ _

theorem Phi_continuous [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)] (F) :
    Continuous (Phi S S' ch F) := by
  refine continuous_pi fun k => ?_
  rw [continuous_iff_continuousAt]
  intro s
  have hopen : {t : ℕ → ZMod N | ∀ i ∈ Finset.range (k + 1), t i = s i} ∈ 𝓝 s := by
    have : IsOpen {t : ℕ → ZMod N | ∀ i ∈ Finset.range (k + 1), t i = s i} := by
      have e : {t : ℕ → ZMod N | ∀ i ∈ Finset.range (k + 1), t i = s i}
          = ⋂ i ∈ Finset.range (k + 1), (fun t : ℕ → ZMod N => t i) ⁻¹' {s i} := by
        ext t; simp
      rw [e]
      exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
    exact this.mem_nhds (fun i _ => rfl)
  apply ContinuousAt.congr (f := fun _ => Phi S S' ch F s k) continuousAt_const
  filter_upwards [hopen] with t ht
  have h : ∀ i < k + 1, t i = s i := fun i hi => ht i (Finset.mem_range.2 hi)
  simp only [Phi]
  rw [st_congr F (fun i hi => h i (by omega)), h k (by omega)]

variable {𝒢 : Set (Set (J × J'))} (h𝒢 : ∀ F ∈ 𝒢, F ⊆ S.PC ×ˢ S'.PC)
  (hch : ∀ F ∈ 𝒢, Compatible S S' F (ch F) ∧ ∀ l, child S S' F (ch F) l ∈ 𝒢)
include h𝒢 hch

/-- **`Φ_F` respects the constraints** (Theorem E, Block 4). -/
theorem Phi_respects {F} (hF : F ∈ 𝒢) {x : J} {y : J'} (hxy : (x, y) ∈ F) {s} (hs : S.IsAddr s x) :
    S'.IsAddr (Phi S S' ch F s) y := by
  intro k
  induction k generalizing F x y s with
  | zero => exact ⟨y, rfl⟩
  | succ k ih =>
    have hP := h𝒢 F hF hxy
    obtain ⟨h1, h2⟩ := isAddr_iff.1 hs
    have hX : x ∈ S.X (s 0) := (PC_mem_X hP.1).2 h1
    have hy := (hch F hF).1 _ hxy _ hX
    have hc : (S.R x, S'.R y) ∈ child S S' F (ch F) (s 0) := Or.inl ⟨_, hxy, hX, rfl⟩
    obtain ⟨z, hz⟩ := ih ((hch F hF).2 (s 0)) hc h2
    obtain ⟨u, hu⟩ := hy.1
    refine ⟨z, ?_⟩
    change S'.g (act (ch F) (s 0)) (S'.G (pre (sh (Phi S S' ch F s)) k) z) = y
    rw [sh_Phi, hz]
    have hu' : S'.g (act (ch F) (s 0)) u = y := hu
    rw [← hu', S'.R_g]

/-- the case of neighbouring first letters -/
theorem Phi_pairs_base {F} (hF : F ∈ 𝒢) {s t : ℕ → ZMod N} {x : J} (hst : t 0 = s 0 + 1) (hx : x = S.c (t 0))
    (hs : S.IsAddr s x) (ht : S.IsAddr t x) :
    S'.IsAddr (Phi S S' ch F s) (S'.c (cor (ch F) (t 0))) ∧ S'.IsAddr (Phi S S' ch F t) (S'.c (cor (ch F) (t 0))) := by
  subst hx
  have hm := cor_mem (S' := S') (ch F) (s 0)
  rw [← hst] at hm
  constructor
  · refine isAddr_iff.2 ⟨hm.1, ?_⟩
    rw [sh_Phi]
    refine Phi_respects h𝒢 hch ((hch F hF).2 _) ?_ (isAddr_iff.1 hs).2
    have := child_right (S := S) (S' := S') F (ch F) (s 0)
    rwa [← hst] at this
  · refine isAddr_iff.2 ⟨hm.2, ?_⟩
    rw [sh_Phi]
    exact Phi_respects h𝒢 hch ((hch F hF).2 _) (child_left F (ch F) (t 0)) (isAddr_iff.1 ht).2

/-- **`Φ_F` preserves pairs of addresses** (Theorem E, Block 6), first half: two addresses of one point are mapped to two addresses of one point. -/
theorem Phi_pairs_forward {F} (hF : F ∈ 𝒢) {s t : ℕ → ZMod N} {x : J} (hs : S.IsAddr s x) (ht : S.IsAddr t x) :
    ∃ y, S'.IsAddr (Phi S S' ch F s) y ∧ S'.IsAddr (Phi S S' ch F t) y ∨ s = t := by
  by_cases hst : s = t
  · obtain ⟨y⟩ : Nonempty J' := ⟨S'.c 0⟩
    exact ⟨y, Or.inr hst⟩
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by by_contra h; push Not at h; exact hst (funext h)
  induction k using Nat.strong_induction_on generalizing F s t x with
  | _ k ih =>
  by_cases h0 : s 0 = t 0
  · cases k with
    | zero => exact absurd h0 hk
    | succ k =>
      have hs' := isAddr_iff.1 hs
      have ht' := isAddr_iff.1 ht
      obtain ⟨y, hy⟩ := ih k (by omega) ((hch F hF).2 (s 0)) hs'.2 ht'.2
        (fun h => hk (congrFun h k)) hk
      rcases hy with ⟨h1, h2⟩ | h
      · refine ⟨S'.g (act (ch F) (s 0)) y, Or.inl ⟨isAddr_iff.2 ⟨⟨y, rfl⟩, ?_⟩, isAddr_iff.2 ⟨?_, ?_⟩⟩⟩
        · rw [sh_Phi, S'.R_g]; exact h1
        · change _ ∈ range (S'.g (act (ch F) (t 0))); rw [← h0]; exact ⟨y, rfl⟩
        · rw [sh_Phi, S'.R_g, ← h0]; exact h2
      · exact absurd (congrFun h k) hk
  · rcases common_point h0 (isAddr_iff.1 hs).1 (isAddr_iff.1 ht).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, Or.inl (Phi_pairs_base h𝒢 hch hF h1 h2 hs ht)⟩
    · exact ⟨_, Or.inl (Phi_pairs_base h𝒢 hch hF h1 h2 ht hs).symm⟩

/-- the neighbouring case of the converse -/
theorem Phi_pairs_back_base {F} (hF : F ∈ 𝒢) {s : ℕ → ZMod N} {j : ZMod N} (hj : S.c j ∈ range (S.g (s 0)))
    (hmem : (S.v j, S'.v (cor (ch F) j)) ∈ child S S' F (ch F) (s 0))
    (hs : S'.IsAddr (Phi S S' ch F s) (S'.c (cor (ch F) j))) : S.IsAddr s (S.c j) := by
  refine isAddr_iff.2 ⟨hj, ?_⟩
  obtain ⟨xi, hxi⟩ := exists_addr (S := S) (S.v j)
  have h1 := Phi_respects h𝒢 hch ((hch F hF).2 (s 0)) hmem hxi
  have h2 := (isAddr_iff.1 hs).2
  rw [sh_Phi] at h2
  have := Phi_injective _ (addr_unique (v_orbit (S := S') _) h2 h1)
  rw [this]; exact hxi

/-- **`Φ_F` preserves pairs of addresses** (Theorem E, Block 6), second half. -/
theorem Phi_pairs_backward {F} (hF : F ∈ 𝒢) {s t : ℕ → ZMod N} {y : J'} (hs : S'.IsAddr (Phi S S' ch F s) y)
    (ht : S'.IsAddr (Phi S S' ch F t) y) (hst : s ≠ t) : ∃ x, S.IsAddr s x ∧ S.IsAddr t x := by
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by by_contra h; push Not at h; exact hst (funext h)
  induction k using Nat.strong_induction_on generalizing F s t y with
  | _ k ih =>
  by_cases h0 : s 0 = t 0
  · cases k with
    | zero => exact absurd h0 hk
    | succ k =>
      have hs' := (isAddr_iff.1 hs).2
      have ht' := (isAddr_iff.1 ht).2
      rw [sh_Phi] at hs' ht'
      rw [← h0] at ht'
      obtain ⟨x, h1, h2⟩ := ih k (by omega) ((hch F hF).2 (s 0)) hs' ht' (fun h => hk (congrFun h k)) hk
      refine ⟨S.g (s 0) x, isAddr_iff.2 ⟨⟨x, rfl⟩, by rw [S.R_g]; exact h1⟩,
        isAddr_iff.2 ⟨by rw [← h0]; exact ⟨x, rfl⟩, by rw [S.R_g]; exact h2⟩⟩
  · have hne : act (ch F) (s 0) ≠ act (ch F) (t 0) := fun h => h0 (act_injective _ h)
    have hc := common_point hne (isAddr_iff.1 hs).1 (isAddr_iff.1 ht).1
    -- `s 0` and `t 0` are neighbours
    have hnb : t 0 = s 0 + 1 ∨ s 0 = t 0 + 1 := by
      generalize ch F = σ at hc
      rcases σ with ⟨_ | _, r⟩ <;> simp only [act, if_true, if_false, Bool.false_eq_true] at hc
      · rcases hc with ⟨h, _⟩ | ⟨h, _⟩
        · right; linear_combination h
        · left; linear_combination h
      · rcases hc with ⟨h, _⟩ | ⟨h, _⟩
        · left; linear_combination h
        · right; linear_combination h
    have hpt : ∀ a b : ZMod N, b = a + 1 → y ∈ range (S'.g (act (ch F) a)) → y ∈ range (S'.g (act (ch F) b)) →
        y = S'.c (cor (ch F) b) := by
      rintro a b rfl h1 h2
      have hm := cor_mem (S' := S') (ch F) a
      have hne' : act (ch F) a ≠ act (ch F) (a + 1) := by
        have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
        intro h; have := act_injective _ h; simp at this
      rcases common_point hne' h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases common_point hne' hm.1 hm.2 with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · rw [e2, e4]
      · exfalso
        rw [e3, add_assoc] at e1
        exact two_ne (S := S) (left_eq_add.1 e1)
      · exfalso
        rw [e3, add_assoc] at e1
        exact two_ne (S := S) (left_eq_add.1 e1)
      · rw [e2, e4]
    rcases hnb with h | h
    · have hy := hpt _ _ h (isAddr_iff.1 hs).1 (isAddr_iff.1 ht).1
      subst hy
      refine ⟨S.c (t 0), Phi_pairs_back_base h𝒢 hch hF (by rw [h]; exact c_mem_left _) ?_ hs,
        Phi_pairs_back_base h𝒢 hch hF (c_mem_right _) (child_left _ _ _) ht⟩
      rw [h]; exact child_right _ _ _
    · have hy := hpt _ _ h (isAddr_iff.1 ht).1 (isAddr_iff.1 hs).1
      subst hy
      refine ⟨S.c (s 0), Phi_pairs_back_base h𝒢 hch hF (c_mem_right _) (child_left _ _ _) hs,
        Phi_pairs_back_base h𝒢 hch hF (by rw [h]; exact c_mem_left _) ?_ ht⟩
      rw [h]; exact child_right _ _ _

end Tree

/-! ### Topology -/

/-- The pieces shrink (Proposition 5.6), and the branches `g_l` are continuous. The shrinking is stated without a metric: every
neighbourhood of `x` contains all pieces of some level `k` which contain `x`. For a metric this follows from
`max diam → 0`, see `Shrinks.of_diam`. -/
structure Shrinks {J : Type*} [TopologicalSpace J] (S : GasketSystem J N n m) : Prop where
  hg : ∀ j, Continuous (S.g j)
  hR : Continuous S.R
  shrink : ∀ x, ∀ U ∈ 𝓝 x, ∃ k, ∀ w : List (ZMod N), w.length = k → x ∈ range (S.G w) → range (S.G w) ⊆ U

/-- Proposition 5.6 in its metric form implies `Shrinks`. -/
theorem Shrinks.of_diam {J : Type*} [MetricSpace J] [CompactSpace J] {S : GasketSystem J N n m} (hg : ∀ j, Continuous (S.g j))
    (hR : Continuous S.R)
    (h : ∀ ε > 0, ∃ k, ∀ w : List (ZMod N), w.length = k → Metric.diam (range (S.G w)) < ε) : Shrinks S where
  hg := hg
  hR := hR
  shrink := fun x U hU => by
    obtain ⟨ε, hε, hU'⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨k, hk⟩ := h ε hε
    refine ⟨k, fun w hw hx y hy => hU' ?_⟩
    have hb : Bornology.IsBounded (range (S.G w)) := isCompact_univ.isBounded.subset (subset_univ _)
    exact (Metric.dist_le_diam_of_mem hb hy hx).trans_lt (hk w hw)

section Top
variable [TopologicalSpace J] [T2Space J] [CompactSpace J] (hS : Shrinks S)
include hS

omit [CompactSpace J] [T2Space J] in
theorem G_continuous (w : List (ZMod N)) : Continuous (S.G w) := by
  induction w with
  | nil => exact continuous_id
  | cons j w ih => exact (hS.hg j).comp ih

theorem addr_point_unique {s} {x y : J} (hx : S.IsAddr s x) (hy : S.IsAddr s y) : x = y := by
  by_contra hne
  obtain ⟨k, hk⟩ := hS.shrink x {y}ᶜ (isOpen_compl_singleton.mem_nhds hne)
  exact hk _ (pre_length s k) (hx k) (hy k) rfl

omit hS [TopologicalSpace J] [T2Space J] [CompactSpace J] in
theorem range_G_anti (s : ℕ → ZMod N) (k) : range (S.G (pre s (k + 1))) ⊆ range (S.G (pre s k)) := by
  induction k generalizing s with
  | zero => intro x _; exact ⟨x, rfl⟩
  | succ k ih =>
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := ih (sh s) ⟨y, rfl⟩
    exact ⟨z, congrArg (S.g (s 0)) hz⟩

theorem exists_point (s : ℕ → ZMod N) : ∃ x, S.IsAddr s x := by
  have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => range (S.G (pre s k)))
    (range_G_anti s) (fun k => ⟨_, ⟨S.c 0, rfl⟩⟩) (isCompact_range (G_continuous hS _))
    (fun k => (isCompact_range (G_continuous hS _)).isClosed)
  obtain ⟨x, hx⟩ := this
  exact ⟨x, fun k => mem_iInter.1 hx k⟩

/-- the coding map `π` of Section 7 -/
noncomputable def pi (s : ℕ → ZMod N) : J := (exists_point hS s).choose

theorem pi_spec (s) : S.IsAddr s (pi hS s) := (exists_point hS s).choose_spec

theorem pi_eq_iff {s x} : pi hS s = x ↔ S.IsAddr s x :=
  ⟨fun h => h ▸ pi_spec hS s, fun h => addr_point_unique hS (pi_spec hS s) h⟩

/-- **Lemma 7.1(a)**: `π` is a continuous surjection. -/
theorem pi_surjective : Surjective (pi hS) := fun x => by
  obtain ⟨s, hs⟩ := exists_addr (S := S) x; exact ⟨s, (pi_eq_iff hS).2 hs⟩

theorem pi_continuous [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)] : Continuous (pi hS) := by
  rw [continuous_iff_continuousAt]
  intro s U hU
  obtain ⟨k, hk⟩ := hS.shrink _ U hU
  have hopen : {t : ℕ → ZMod N | ∀ i ∈ Finset.range k, t i = s i} ∈ 𝓝 s := by
    have : IsOpen {t : ℕ → ZMod N | ∀ i ∈ Finset.range k, t i = s i} := by
      have e : {t : ℕ → ZMod N | ∀ i ∈ Finset.range k, t i = s i}
          = ⋂ i ∈ Finset.range k, (fun t : ℕ → ZMod N => t i) ⁻¹' {s i} := by
        ext t; simp
      rw [e]
      exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
    exact this.mem_nhds (fun i _ => rfl)
  have hpre : ∀ k (s t : ℕ → ZMod N), (∀ i < k, t i = s i) → pre t k = pre s k := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih => intro s t h; simp only [pre]; rw [h 0 (by omega), ih (sh s) (sh t) fun i hi => h _ (by omega)]
  refine mem_map.2 (mem_of_superset hopen fun t ht => ?_)
  have h1 := pi_spec hS t k
  rw [hpre k s t fun i hi => ht i (Finset.mem_range.2 hi)] at h1
  exact hk _ (pre_length s k) (pi_spec hS s k) h1

/-- **Lemma 7.1(a)**: `R(π(s)) = π(sh s)`, that is, `R(π(ls)) = π(s)`. -/
theorem R_pi (s : ℕ → ZMod N) : S.R (pi hS s) = pi hS (sh s) :=
  ((pi_eq_iff hS).2 (isAddr_iff.1 (pi_spec hS s)).2).symm

/-- **Lemma 7.1(a)**: `π(ls) = g_l(π(s))`, where `l` is the first letter. -/
theorem pi_scons (s : ℕ → ZMod N) : pi hS s = S.g (s 0) (pi hS (sh s)) := by
  obtain ⟨y, hy⟩ := (isAddr_iff.1 (pi_spec hS s)).1
  rw [← R_pi hS, ← hy, S.R_g]

end Top

section Main
variable [TopologicalSpace J] [T2Space J] [CompactSpace J] [TopologicalSpace J'] [T2Space J'] [CompactSpace J'] (hS : Shrinks S) (hS' : Shrinks S')
include hS hS'

/-- **Theorem E, (ii) ⇒ (i)**: if `F` belongs to a consistent family, there is a homeomorphism `h : J → J'` which
satisfies `F`. -/
theorem theoremE_backward {𝒢 : Set (Set (J × J'))} (h𝒢 : Consistent S S' 𝒢) {F} (hF : F ∈ 𝒢) :
    ∃ h : J ≃ₜ J', ∀ p ∈ F, h p.1 = p.2 := by
  classical
  let : TopologicalSpace (ZMod N) := ⊥
  have : DiscreteTopology (ZMod N) := ⟨rfl⟩
  have := S.neZero
  have : CompactSpace (ℕ → ZMod N) := Pi.compactSpace
  obtain ⟨hP, hc⟩ := h𝒢
  have hc' : ∀ F : Set (J × J'), ∃ σ : Aut N, F ∈ 𝒢 → Compatible S S' F σ ∧ ∀ l, child S S' F σ l ∈ 𝒢 := by
    intro F
    by_cases h : F ∈ 𝒢
    · obtain ⟨σ, h'⟩ := hc F h; exact ⟨σ, fun _ => h'⟩
    · exact ⟨(true, 0), fun h' => absurd h' h⟩
  choose ch hch using hc'
  set Φ := Phi S S' ch F with hΦ
  -- `π(s) = π(t) ↔ π'(Φ s) = π'(Φ t)`
  have hiff : ∀ s t, pi hS s = pi hS t ↔ pi hS' (Φ s) = pi hS' (Φ t) := by
    intro s t
    by_cases hst : s = t
    · subst hst; simp
    constructor
    · intro h
      obtain ⟨y, hy⟩ := Phi_pairs_forward hP hch hF ((pi_eq_iff hS).1 h) (pi_spec hS t)
      rcases hy with ⟨h1, h2⟩ | h'
      · rw [(pi_eq_iff hS').2 h1, (pi_eq_iff hS').2 h2]
      · exact absurd h' hst
    · intro h
      obtain ⟨x, h1, h2⟩ := Phi_pairs_backward hP hch hF ((pi_eq_iff hS').1 h) (pi_spec hS' _) hst
      rw [(pi_eq_iff hS).2 h1, (pi_eq_iff hS).2 h2]
  let f : J → J' := fun x => pi hS' (Φ (surjInv (pi_surjective hS) x))
  have hf : ∀ s, f (pi hS s) = pi hS' (Φ s) := fun s => (hiff _ _).1 (surjInv_eq (pi_surjective hS) _)
  have hq : IsQuotientMap (pi hS) :=
    (pi_continuous hS).isClosedMap.isQuotientMap (pi_continuous hS) (pi_surjective hS)
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have : f ∘ pi hS = pi hS' ∘ Φ := funext hf
    rw [this]; exact (pi_continuous hS').comp (Phi_continuous F)
  have hfi : Injective f := by
    intro x y h
    obtain ⟨s, rfl⟩ := pi_surjective hS x
    obtain ⟨t, rfl⟩ := pi_surjective hS y
    rw [hf, hf] at h; exact (hiff s t).2 h
  have hfs : Surjective f := by
    intro y
    obtain ⟨t, rfl⟩ := pi_surjective hS' y
    obtain ⟨s, rfl⟩ := Phi_surjective (S := S) (S' := S') (ch := ch) F t
    exact ⟨pi hS s, hf s⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc, ?_⟩
  rintro ⟨x, y⟩ hxy
  obtain ⟨s, rfl⟩ := pi_surjective hS x
  change f (pi hS s) = y
  rw [hf]
  exact (pi_eq_iff hS').2 (Phi_respects hP hch hF hxy (pi_spec hS s))

end Main

section Restrict
variable [TopologicalSpace J] [TopologicalSpace J']

omit [TopologicalSpace J] [TopologicalSpace J'] in
theorem g_R {l : ZMod N} {y : J} (h : y ∈ range (S.g l)) : S.g l (S.R y) = y := by
  obtain ⟨z, rfl⟩ := h; rw [S.R_g]

/-- A homeomorphism which permutes the pieces maps the critical point `c_j` to `c'_{cor σ j}`. -/
theorem crit_image (h : J ≃ₜ J') {σ : Aut N} (hσ : ∀ l, h '' range (S.g l) = range (S'.g (act σ l))) (j) :
    h (S.c j) = S'.c (cor σ j) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  have h1 : h (S.c (j + 1)) ∈ range (S'.g (act σ j)) := by rw [← hσ]; exact ⟨_, c_mem_left j, rfl⟩
  have h2 : h (S.c (j + 1)) ∈ range (S'.g (act σ (j + 1))) := by rw [← hσ]; exact ⟨_, c_mem_right _, rfl⟩
  have hm := cor_mem (S' := S') σ j
  have hne' : act σ j ≠ act σ (j + 1) := by
    have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
    intro h; have := act_injective _ h; simp at this
  rcases common_point hne' h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
  rcases common_point hne' hm.1 hm.2 with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e2, e4]
  · exfalso; rw [e3, add_assoc] at e1; exact two_ne (S := S) (left_eq_add.1 e1)
  · exfalso; rw [e3, add_assoc] at e1; exact two_ne (S := S) (left_eq_add.1 e1)
  · rw [e2, e4]

/-- The homeomorphism `h_l = R' ∘ h ∘ g_l` of Lemma 6.5, with the images of the two critical values `v_l`, `v_{l+1}`. -/
theorem restrict_homeo (hg : ∀ j, Continuous (S.g j)) (hR : Continuous S.R)
    (hg' : ∀ j, Continuous (S'.g j)) (hR' : Continuous S'.R) (h : J ≃ₜ J') {σ : Aut N}
    (hσ : ∀ l, h '' range (S.g l) = range (S'.g (act σ l))) (l : ZMod N) :
    ∃ hl : J ≃ₜ J', (∀ x, hl x = S'.R (h (S.g l x))) ∧ hl (S.v l) = S'.v (cor σ l) ∧
      hl (S.v (l + 1)) = S'.v (cor σ (l + 1)) := by
  have hmem : ∀ x, h (S.g l x) ∈ range (S'.g (act σ l)) := fun x => by
    rw [← hσ]; exact ⟨_, ⟨x, rfl⟩, rfl⟩
  have hmem' : ∀ y, h.symm (S'.g (act σ l) y) ∈ range (S.g l) := fun y => by
    have : S'.g (act σ l) y ∈ h '' range (S.g l) := by rw [hσ]; exact ⟨y, rfl⟩
    obtain ⟨x, hx, hxy⟩ := this
    rw [← hxy, h.symm_apply_apply]; exact hx
  let hl : J ≃ₜ J' :=
    { toFun := fun x => S'.R (h (S.g l x))
      invFun := fun y => S.R (h.symm (S'.g (act σ l) y))
      left_inv := fun x => by
        change S.R (h.symm (S'.g (act σ l) (S'.R (h (S.g l x))))) = x
        rw [g_R (hmem x), h.symm_apply_apply, S.R_g]
      right_inv := fun y => by
        change S'.R (h (S.g l (S.R (h.symm (S'.g (act σ l) y))))) = y
        rw [g_R (hmem' y), h.apply_symm_apply, S'.R_g]
      continuous_toFun := hR'.comp (h.continuous.comp (hg l))
      continuous_invFun := hR.comp (h.symm.continuous.comp (hg' _)) }
  have hv : ∀ j, S.c j ∈ range (S.g l) → hl (S.v j) = S'.v (cor σ j) := by
    intro j hj
    change S'.R (h (S.g l (S.v j))) = _
    rw [g_v hj, crit_image h hσ]; rfl
  exact ⟨hl, fun _ => rfl, hv l (c_mem_right l), hv (l + 1) (c_mem_left l)⟩

/-- **Theorem E, (i) ⇒ (ii)**, from the case `w = ∅` of Lemma 6.5 (`hcan`): every homeomorphism `J → J'` permutes the
pieces of level one by an automorphism of the cyclic graph. -/
theorem theoremE_forward (hg : ∀ j, Continuous (S.g j)) (hR : Continuous S.R)
    (hg' : ∀ j, Continuous (S'.g j)) (hR' : Continuous S'.R)
    (hcan : ∀ h : J ≃ₜ J', ∃ σ : Aut N, ∀ l, h '' range (S.g l) = range (S'.g (act σ l)))
    {F : Set (J × J')} (hFP : F ⊆ S.PC ×ˢ S'.PC) (h : J ≃ₜ J') (hF : ∀ p ∈ F, h p.1 = p.2) :
    ∃ 𝒢, Consistent S S' 𝒢 ∧ F ∈ 𝒢 := by
  refine ⟨{F | F ⊆ S.PC ×ˢ S'.PC ∧ ∃ h : J ≃ₜ J', ∀ p ∈ F, h p.1 = p.2}, ⟨fun F hF => hF.1, ?_⟩, hFP, h, hF⟩
  rintro F ⟨hFP, h, hF⟩
  obtain ⟨σ, hσ⟩ := hcan h
  refine ⟨σ, ?_, fun l => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y⟩ hxy l hx
    have hxy' : h x = y := hF _ hxy
    refine (PC_mem_X (hFP hxy).2).2 ?_
    change y ∈ _
    rw [← hxy', ← hσ]; exact ⟨x, hx.1, rfl⟩
  · -- children consist of postcritical points
    rintro q (⟨p, hp, _, rfl⟩ | hq)
    · exact ⟨PC_R (hFP hp).1, PC_R (hFP hp).2⟩
    · split_ifs at hq
      · rcases hq with rfl | rfl <;> exact ⟨v_mem_PC _, v_mem_PC _⟩
      · rcases hq with rfl | rfl <;> exact ⟨v_mem_PC _, v_mem_PC _⟩
  · obtain ⟨hl, h0, h1, h2⟩ := restrict_homeo hg hR hg' hR' h hσ l
    refine ⟨hl, ?_⟩
    rintro q (⟨p, hp, hX, rfl⟩ | hq)
    · change hl (S.R p.1) = S'.R p.2
      rw [h0, g_R hX.1, hF p hp]
    · rcases σ with ⟨_ | _, r⟩
      · have e2 : cor (false, r) (l + 1) = act (false, r) l := by simp [cor, act]; ring
        rw [e2] at h2
        rcases hq with rfl | rfl
        · exact h1
        · exact h2
      · have e2 : cor (true, r) (l + 1) = act (true, r) l + 1 := by simp [cor, act]; ring
        rw [e2] at h2
        rcases hq with rfl | rfl
        · exact h1
        · exact h2

end Restrict

end Procedure

end Gasket
