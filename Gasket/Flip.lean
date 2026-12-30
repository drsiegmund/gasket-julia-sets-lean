import Gasket.Cells
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Homeomorph.Defs

/-!
# Example 6.6: homeomorphisms of `J` which do not extend to the sphere
-/

namespace Gasket

open Function Set Filter Topology

namespace GasketSystem

variable {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m)

open Classical in
/-- `g_l ∘ f ∘ R` on the piece `J_l`, the identity elsewhere. -/
noncomputable def lift (l : ZMod N) (f : J → J) (x : J) : J :=
  if x ∈ range (S.g l) then S.g l (f (S.R x)) else x

theorem G_rep_add (a b : ℕ) (l : ZMod N) (x : J) :
    S.G (List.replicate (a + b) l) x = S.G (List.replicate a l) (S.G (List.replicate b l) x) := by
  rw [List.replicate_add, S.G_append]

theorem lift_g (l) (f : J → J) (y : J) : S.lift l f (S.g l y) = S.g l (f y) := by
  rw [lift, if_pos ⟨y, rfl⟩, S.R_g]

theorem lift_of_notMem {l} {f : J → J} {x : J} (h : x ∉ range (S.g l)) : S.lift l f x = x := if_neg h

theorem lift_involutive {l} {f : J → J} (hf : Involutive f) : Involutive (S.lift l f) := by
  intro x
  by_cases h : x ∈ range (S.g l)
  · obtain ⟨y, rfl⟩ := h; rw [lift_g, lift_g, hf]
  · rw [S.lift_of_notMem h, S.lift_of_notMem h]

/-- On points of other pieces the lift is the identity, provided `f` fixes the critical values. -/
theorem lift_of_mem_other {l i} (hil : i ≠ l) {f : J → J} (hf : ∀ a, f (S.R (S.c a)) = S.R (S.c a)) {x : J}
    (h : x ∈ range (S.g i)) : S.lift l f x = x := by
  by_cases h' : x ∈ range (S.g l)
  · obtain ⟨a, rfl⟩ := S.inter_crit hil h h'
    obtain ⟨y, hy⟩ := h'
    have : S.R (S.c a) = y := by rw [← hy, S.R_g]
    rw [← hy, lift_g, ← this, hf]
  · exact S.lift_of_notMem h'

/-- The piece `J_l` contains no critical value. -/
def NoCV (l : ZMod N) : Prop := ∀ a, S.R (S.c a) ∉ range (S.g l)

theorem lift_fixes {l} (hl : S.NoCV l) (f : J → J) (a) : S.lift l f (S.R (S.c a)) = S.R (S.c a) :=
  S.lift_of_notMem (hl a)

theorem lift_continuous [TopologicalSpace J] [CompactSpace J] [T2Space J] (hg : ∀ j, Continuous (S.g j))
    (hR : Continuous S.R) {l} {f : J → J} (hfc : Continuous f) (hf : ∀ a, f (S.R (S.c a)) = S.R (S.c a)) :
    Continuous (S.lift l f) := by
  have := S.neZero
  have hcl : ∀ i, IsClosed (range (S.g i)) := fun i => (isCompact_range (hg i)).isClosed
  have hA : ContinuousOn (S.lift l f) (range (S.g l)) := by
    refine (((hg l).comp (hfc.comp hR)).continuousOn).congr ?_
    rintro _ ⟨y, rfl⟩
    rw [lift_g]; simp [S.R_g]
  have hBc : IsClosed (⋃ i ∈ {i : ZMod N | i ≠ l}, range (S.g i)) :=
    (Set.toFinite _).isClosed_biUnion fun i _ => hcl i
  have hB : ContinuousOn (S.lift l f) (⋃ i ∈ {i : ZMod N | i ≠ l}, range (S.g i)) := by
    refine continuousOn_id.congr ?_
    intro x hx
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hx
    obtain ⟨i, hi, hx⟩ := hx
    exact S.lift_of_mem_other hi hf hx
  have hun : range (S.g l) ∪ (⋃ i ∈ {i : ZMod N | i ≠ l}, range (S.g i)) = univ := by
    rw [eq_univ_iff_forall]; intro x
    obtain ⟨j, hj⟩ := S.cover x
    by_cases h : j = l
    · subst h; exact Or.inl ⟨_, hj⟩
    · exact Or.inr (by simp only [mem_iUnion, mem_ofPred_eq, exists_prop]; exact ⟨j, h, _, hj⟩)
  rw [← continuousOn_univ, ← hun]
  exact hA.union_of_isClosed hB (hcl l) hBc

/-- The maps `f_k` of the example: `f_0` flips the piece `J_{l'}`, and `f_{k+1} = g_l ∘ f_k ∘ R` on `J_l`. -/
noncomputable def fk (l l' : ZMod N) (σ : J → J) : ℕ → J → J
  | 0 => S.lift l' σ
  | k + 1 => S.lift l (fk l l' σ k)

/-- The piece `J_{l^k l'}`. -/
def P (l l' : ZMod N) (k : ℕ) : Set J := range fun y => S.G (List.replicate k l) (S.g l' y)

/-- The data of the example: `σ` is the reflection `z ↦ -z̄` on `J`. -/
structure FlipData [TopologicalSpace J] (l l' : ZMod N) (σ : J → J) : Prop where
  hg : ∀ j, Continuous (S.g j)
  hR : Continuous S.R
  hσc : Continuous σ
  hσ : Involutive σ
  /-- `σ` fixes the critical values -/
  hσv : ∀ a, σ (S.R (S.c a)) = S.R (S.c a)
  hll : l ≠ l'
  hl : S.NoCV l
  hl' : S.NoCV l'
  /-- the pieces `J_{l^k l'}` shrink to the point with the address `l l l ⋯` (a case of Prop. 5.6) -/
  hshr : ∃ x₀, (∀ k, x₀ ∈ range (S.G (List.replicate k l))) ∧ ∀ U ∈ 𝓝 x₀, ∀ᶠ k in atTop, S.P l l' k ⊆ U
  /-- `σ` maps `R(e_{l'})` into `R(a_{l'})` -/
  hswap : ∀ y, S.g l' y ∈ S.τ → S.g l' (σ y) ∈ S.β
  /-- the edges `e_i = τ ∩ J_i` are infinite sets -/
  hinf : ∀ i, {y | S.g i y ∈ S.τ}.Infinite

variable {S}
variable {l l' : ZMod N} {σ : J → J}

theorem fk_apply (k : ℕ) (y : J) :
    S.fk l l' σ k (S.G (List.replicate k l) (S.g l' y)) = S.G (List.replicate k l) (S.g l' (σ y)) := by
  induction k with
  | zero => exact S.lift_g _ _ _
  | succ k ih =>
    change S.lift l (S.fk l l' σ k) (S.g l _) = _
    rw [lift_g, ih]; rfl

theorem fk_of_notMem {k : ℕ} {x : J} (h : x ∉ S.P l l' k) : S.fk l l' σ k x = x := by
  induction k generalizing x with
  | zero => exact S.lift_of_notMem h
  | succ k ih =>
    change S.lift l (S.fk l l' σ k) x = x
    by_cases h' : x ∈ range (S.g l)
    · obtain ⟨y, rfl⟩ := h'
      rw [lift_g, ih]
      rintro ⟨z, rfl⟩; exact h ⟨z, rfl⟩
    · exact S.lift_of_notMem h'

theorem fk_mem {k : ℕ} {x : J} (h : x ∈ S.P l l' k) : S.fk l l' σ k x ∈ S.P l l' k := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨σ y, (fk_apply k y).symm⟩

section
variable [TopologicalSpace J] [T2Space J] [CompactSpace J] (D : S.FlipData l l' σ)
include D

theorem fk_props (k : ℕ) : Continuous (S.fk l l' σ k) ∧ Involutive (S.fk l l' σ k) ∧
    ∀ a, S.fk l l' σ k (S.R (S.c a)) = S.R (S.c a) := by
  induction k with
  | zero => exact ⟨S.lift_continuous D.hg D.hR D.hσc D.hσv, S.lift_involutive D.hσ, S.lift_fixes D.hl' _⟩
  | succ k ih => exact ⟨S.lift_continuous D.hg D.hR ih.1 ih.2.2, S.lift_involutive ih.2.1, S.lift_fixes D.hl _⟩

omit [T2Space J] [CompactSpace J] in
/-- The pieces `J_{l^k l'}` are pairwise disjoint. -/
theorem P_disjoint {i k : ℕ} {x : J} (hi : x ∈ S.P l l' i) (hk : x ∈ S.P l l' k) : i = k := by
  wlog hlt : i < k generalizing i k
  · rcases Nat.lt_trichotomy i k with h | h | h
    · exact absurd h hlt
    · exact h
    · exact (this hk hi h).symm
  exfalso
  obtain ⟨y, rfl⟩ := hi
  obtain ⟨z, hz⟩ := hk
  obtain ⟨d, rfl⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
  beta_reduce at hz
  rw [S.G_rep_add] at hz
  have h := S.G_injective _ hz
  rw [List.replicate_succ, G_cons] at h
  obtain ⟨a, ha⟩ := S.inter_crit D.hll ⟨_, h⟩ ⟨y, rfl⟩
  have h2 : S.R (S.c a) = S.G (List.replicate d l) (S.g l' z) := by rw [ha, ← h, S.R_g]
  cases d with
  | zero => exact D.hl' a ⟨z, h2.symm⟩
  | succ d => exact D.hl a ⟨S.G (List.replicate d l) (S.g l' z), h2.symm⟩

end

open Classical in
/-- `f_A`: equal to `f_k` on `J_{l^k l'}` for `k ∈ A`, the identity elsewhere. -/
noncomputable def fA (S : GasketSystem J N n m) (l l' : ZMod N) (σ : J → J) (A : Set ℕ) (x : J) : J :=
  if h : ∃ k ∈ A, x ∈ S.P l l' k then S.fk l l' σ h.choose x else x

theorem fA_of_notMem {A : Set ℕ} {x : J} (h : ∀ k ∈ A, x ∉ S.P l l' k) : fA S l l' σ A x = x := by
  rw [fA, dif_neg]; rintro ⟨k, hk, hx⟩; exact h k hk hx

section
variable [TopologicalSpace J] [T2Space J] [CompactSpace J] (D : S.FlipData l l' σ)
include D

omit [T2Space J] [CompactSpace J] in
theorem fA_of_mem {A : Set ℕ} {k : ℕ} (hk : k ∈ A) {x : J} (hx : x ∈ S.P l l' k) :
    fA S l l' σ A x = S.fk l l' σ k x := by
  have h : ∃ k ∈ A, x ∈ S.P l l' k := ⟨k, hk, hx⟩
  rw [fA, dif_pos h, P_disjoint D h.choose_spec.2 hx]

theorem fA_involutive (A : Set ℕ) : Involutive (fA S l l' σ A) := by
  intro x
  by_cases h : ∃ k ∈ A, x ∈ S.P l l' k
  · obtain ⟨k, hk, hx⟩ := h
    rw [fA_of_mem D hk hx, fA_of_mem D hk (fk_mem hx), (fk_props D k).2.1]
  · push Not at h
    rw [fA_of_notMem h, fA_of_notMem h]

theorem fA_continuous_fin (A : Set ℕ) (K : ℕ) : Continuous (fA S l l' σ (A ∩ Iio K)) := by
  induction K with
  | zero =>
    have : fA S l l' σ (A ∩ Iio 0) = id := by
      funext x; exact fA_of_notMem (by rintro k ⟨_, hk⟩; exact absurd hk (Nat.not_lt_zero k))
    rw [this]; exact continuous_id
  | succ K ih =>
    by_cases hK : K ∈ A
    · have : fA S l l' σ (A ∩ Iio (K + 1)) = S.fk l l' σ K ∘ fA S l l' σ (A ∩ Iio K) := by
        funext x
        rw [comp_apply]
        by_cases hx : x ∈ S.P l l' K
        · rw [fA_of_mem D (A := A ∩ Iio (K + 1)) (k := K) ⟨hK, Nat.lt_succ_self K⟩ hx, fA_of_notMem (A := A ∩ Iio K)]
          rintro k ⟨_, hk⟩ hx'
          exact absurd (P_disjoint D hx' hx) (Nat.ne_of_lt hk)
        · by_cases h : ∃ k ∈ A ∩ Iio K, x ∈ S.P l l' k
          · obtain ⟨k, hk, hxk⟩ := h
            rw [fA_of_mem D (A := A ∩ Iio (K + 1)) (k := k) ⟨hk.1, Nat.lt_succ_of_lt hk.2⟩ hxk, fA_of_mem D hk hxk]
            exact (fk_of_notMem fun h' => absurd (P_disjoint D (fk_mem hxk) h') (Nat.ne_of_lt hk.2)).symm
          · push Not at h
            rw [fA_of_notMem (A := A ∩ Iio K) h, fk_of_notMem hx, fA_of_notMem (A := A ∩ Iio (K + 1))]
            rintro k ⟨hkA, hk⟩ hx'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
            · exact h k ⟨hkA, h'⟩ hx'
            · exact hx hx'
      rw [this]; exact (fk_props D K).1.comp ih
    · have : A ∩ Iio (K + 1) = A ∩ Iio K := by
        ext k; constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h' | rfl
          · exact h'
          · exact absurd h1 hK
        · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      rw [this]; exact ih

omit [T2Space J] [CompactSpace J] in
/-- The point with the address `l l l ⋯` lies in none of the pieces `J_{l^k l'}`. -/
theorem notMem_P {x₀ : J} (h0 : ∀ k, x₀ ∈ range (S.G (List.replicate k l))) (k : ℕ) : x₀ ∉ S.P l l' k := by
  rintro ⟨z, hz⟩
  obtain ⟨y, hy⟩ := h0 (k + 2)
  beta_reduce at hz
  rw [← hy, S.G_rep_add k 2] at hz
  have h := S.G_injective _ hz
  change S.g l' z = S.g l (S.g l y) at h
  obtain ⟨a, ha⟩ := S.inter_crit D.hll ⟨_, h.symm⟩ ⟨z, rfl⟩
  exact D.hl a ⟨y, by rw [ha, h, S.R_g]⟩

/-- `f_A` is continuous for every `A ⊆ ℕ`: away from the limit point of the pieces it is locally one of the maps for finite
sets, and at the limit point it is continuous because `f_A` maps every piece onto itself. -/
theorem fA_continuous (A : Set ℕ) : Continuous (fA S l l' σ A) := by
  obtain ⟨x₀, h0, hsh⟩ := D.hshr
  have hnot := notMem_P D h0
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = x₀
  · subst hx
    have e : fA S l l' σ A x = x := fA_of_notMem fun k _ => hnot k
    rw [ContinuousAt, e]
    intro U hU
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hsh U hU)
    have hfin : fA S l l' σ (A ∩ Iio K) x = x := fA_of_notMem fun k _ => hnot k
    have hc := (fA_continuous_fin D A K).continuousAt (x := x)
    rw [ContinuousAt, hfin] at hc
    refine mem_map.2 (mem_of_superset (inter_mem (hc hU) hU) ?_)
    rintro y ⟨h1, h2⟩
    change fA S l l' σ A y ∈ U
    by_cases h : ∃ k ∈ A, y ∈ S.P l l' k
    · obtain ⟨k, hk, hy⟩ := h
      by_cases hkK : k < K
      · rw [fA_of_mem D hk hy]
        have h3 : fA S l l' σ (A ∩ Iio K) y ∈ U := h1
        rwa [fA_of_mem D (A := A ∩ Iio K) ⟨hk, hkK⟩ hy] at h3
      · rw [fA_of_mem D hk hy]; exact hK k (by omega) (fk_mem hy)
    · push Not at h
      rw [fA_of_notMem h]; exact h2
  · obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hx
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hsh V (hV.mem_nhds hxV))
    refine (fA_continuous_fin D A K).continuousAt.congr ?_
    filter_upwards [hU.mem_nhds hxU] with y hy
    by_cases h : ∃ k ∈ A, y ∈ S.P l l' k
    · obtain ⟨k, hk, hyk⟩ := h
      have hkK : k < K := by
        by_contra hkK
        exact Set.disjoint_left.1 hUV hy (hK k (by omega) hyk)
      rw [fA_of_mem D hk hyk, fA_of_mem D (A := A ∩ Iio K) ⟨hk, hkK⟩ hyk]
    · push Not at h
      rw [fA_of_notMem h, fA_of_notMem (fun k hk => h k hk.1)]

/-- **Example 6.6**: `f_A` as a homeomorphism of `J` onto itself. -/
noncomputable def homeoA (A : Set ℕ) : J ≃ₜ J where
  toEquiv := (fA_involutive D A).toPerm
  continuous_toFun := fA_continuous D A
  continuous_invFun := fA_continuous D A

omit [TopologicalSpace J] [T2Space J] [CompactSpace J] D in
theorem contacts_finite (S : GasketSystem J N n m) {E E' : Comp N} (hne : E ≠ E') : (S.bd E ∩ S.bd E').Finite := by
  by_contra hinf
  wlog hle : dep E ≤ dep E' generalizing E E'
  · exact this hne.symm (by rwa [inter_comm]) (by omega)
  rcases Nat.eq_or_lt_of_le hle with h | h
  · rw [S.contacts_equal hne h] at hinf; exact hinf finite_empty
  · cases E' with
    | none => simp [dep] at h
    | some w => exact hinf ((S.K_finite w).subset (S.contacts_corners (Nat.lt_succ_iff.mp h)))

/-- **Example 6.6**: for `A ≠ ∅` the map `f_A` does not map every Fatou boundary onto a Fatou boundary. A homeomorphism of
the sphere which preserves `J` permutes the Fatou components, hence their boundaries; so `f_A` does not extend. -/
theorem fA_not_boundary_preserving (hN : 4 ≤ N) {A : Set ℕ} (hA : A.Nonempty) :
    ¬ ∀ E : Comp N, ∃ E' : Comp N, fA S l l' σ A '' S.bd E = S.bd E' := by
  intro hcon
  have := S.neZero
  obtain ⟨k, hk⟩ := hA
  obtain ⟨E', hE'⟩ := hcon (some (List.replicate k l))
  obtain ⟨i, hil, hil'⟩ : ∃ i : ZMod N, i ≠ l ∧ i ≠ l' := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod N)) ⊆ {l, l'} := by
      intro i _
      by_cases hi : i = l
      · simp [hi]
      · simp [h i hi]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ, ZMod.card] at this; omega
  -- `f_A` is the identity on the edge `G_{l^k}(e_i)` up to finitely many points
  set Bad : Set J := range S.c ∪ range (fun a => S.R (S.c a)) with hBad
  have hBadfin : Bad.Finite := S.crit_finite.union (finite_range _)
  have hginj : ∀ j, Injective (S.g j) := fun j x y h => by rw [← S.R_g j x, h, S.R_g]
  have hfix : ∀ y, S.g i y ∉ Bad → fA S l l' σ A (S.G (List.replicate k l) (S.g i y))
      = S.G (List.replicate k l) (S.g i y) := by
    intro y hy
    apply fA_of_notMem
    rintro k' _ ⟨z, hz⟩
    rcases Nat.lt_trichotomy k' k with h | h | h
    · obtain ⟨d, rfl⟩ : ∃ d, k = k' + (d + 1) := ⟨k - k' - 1, by omega⟩
      beta_reduce at hz
      rw [S.G_rep_add] at hz
      have h1 := S.G_injective _ hz
      rw [List.replicate_succ, G_cons] at h1
      obtain ⟨a, ha⟩ := S.inter_crit D.hll.symm ⟨z, h1⟩ ⟨_, rfl⟩
      have h2 : S.R (S.c a) = S.G (List.replicate d l) (S.g i y) := by rw [ha, S.R_g]
      cases d with
      | zero => exact hy (Or.inr ⟨a, h2⟩)
      | succ d => exact D.hl a ⟨_, h2.symm⟩
    · subst h
      have h1 := S.G_injective _ hz
      exact hy (Or.inl (S.inter_crit hil' ⟨y, rfl⟩ ⟨z, h1⟩))
    · obtain ⟨d, rfl⟩ : ∃ d, k' = k + (d + 1) := ⟨k' - k - 1, by omega⟩
      beta_reduce at hz
      rw [S.G_rep_add] at hz
      have h1 := S.G_injective _ hz
      rw [List.replicate_succ, G_cons] at h1
      exact hy (Or.inl (S.inter_crit hil ⟨y, rfl⟩ ⟨_, h1⟩))
  have hEE : some (List.replicate k l) = E' := by
    by_contra hne
    apply (contacts_finite S hne).not_infinite
    have h1 : ({y | S.g i y ∈ S.τ} \ (S.g i ⁻¹' Bad)).Infinite :=
      (D.hinf i).sdiff (hBadfin.preimage (hginj i).injOn)
    refine (h1.image (f := fun y => S.G (List.replicate k l) (S.g i y))
      ((S.G_injective _).comp (hginj i)).injOn).mono ?_
    rintro _ ⟨y, ⟨hy, hyB⟩, rfl⟩
    refine ⟨⟨_, hy, rfl⟩, ?_⟩
    rw [← hE']
    exact ⟨_, ⟨_, hy, rfl⟩, hfix y hyB⟩
  -- but the edge `G_{l^k}(e_{l'})` is moved to `β`-type points
  subst hEE
  apply (D.hinf l')
  apply Finite.of_finite_image (f := fun y => S.g l' (σ y)) _ ((hginj l').comp D.hσ.injective).injOn
  refine S.crit_finite.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← S.contact]
  refine ⟨D.hswap y hy, ?_⟩
  have h1 : S.G (List.replicate k l) (S.g l' (σ y)) ∈ S.bd (some (List.replicate k l)) := by
    rw [← hE']
    refine ⟨_, ⟨_, hy, rfl⟩, ?_⟩
    rw [fA_of_mem D hk ⟨y, rfl⟩, fk_apply]
  obtain ⟨z, hz, hz'⟩ := h1
  have := S.G_injective _ hz'
  subst this; exact hz

omit [T2Space J] [CompactSpace J] in
/-- Different sets `A` give different maps. -/
theorem fA_injective : Injective (fA S l l' σ) := by
  -- a point moved by `σ`
  obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
    by_contra h
    push Not at h
    apply (D.hinf l')
    apply Finite.of_finite_image (f := S.g l') _ (fun x _ y _ h => by rw [← S.R_g l' x, h, S.R_g])
    refine S.crit_finite.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← S.contact]
    exact ⟨by have := D.hswap y hy; rwa [h] at this, hy⟩
  have key : ∀ A B : Set ℕ, fA S l l' σ A = fA S l l' σ B → A ⊆ B := by
    intro A B h k hk
    by_contra hkB
    have h1 := congrFun h (S.G (List.replicate k l) (S.g l' y))
    rw [fA_of_mem D hk ⟨y, rfl⟩, fk_apply, fA_of_notMem] at h1
    · have h2 := congrArg S.R (S.G_injective _ h1)
      rw [S.R_g, S.R_g] at h2; exact hy h2
    · intro j hj hx
      have := P_disjoint D hx ⟨y, rfl⟩
      subst this; exact hkB hj
  exact fun A B h => (key A B h).antisymm (key B A h.symm)

/-- **Example 6.6**, conclusion: uncountably many homeomorphisms of `J` onto itself do not respect the Fatou boundaries. -/
theorem uncountably_many (hN : 4 ≤ N) :
    ¬ {h : J ≃ₜ J | ¬ ∀ E : Comp N, ∃ E' : Comp N, h '' S.bd E = S.bd E'}.Countable := by
  intro hc
  have hinj : Injective (homeoA D) := by
    intro A B h
    apply fA_injective D
    exact congrArg (fun h : J ≃ₜ J => (h : J → J)) h
  have h1 : ({A : Set ℕ | A.Nonempty}).Countable :=
    (hc.preimage hinj).mono fun A hA hcon => fA_not_boundary_preserving D hN hA hcon
  have h2 : (univ : Set (Set ℕ)).Countable := by
    have : (univ : Set (Set ℕ)) = insert ∅ {A : Set ℕ | A.Nonempty} := by
      ext A; simp [Set.eq_empty_or_nonempty]
    rw [this]; exact h1.insert _
  have h3 : Countable (Set ℕ) := countable_univ_iff.1 h2
  obtain ⟨f, hf⟩ := h3.exists_injective_nat
  exact Function.cantor_injective f hf

end

end GasketSystem

end Gasket
