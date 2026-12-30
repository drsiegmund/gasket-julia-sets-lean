import Gasket.Glue
import Gasket.Itinerary
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Theorem 8.7(b) and Proposition 8.12 for a system with angles

The `(N₁, N₂, N₃)`-gaskets of Boyle, Cekala, Ferrone, Rifkin and Teplyaev and their addresses; the addresses of the critical values if these are of the
form `ω^l γ(θ_p)` with a fixed angle `θ_p`.
-/

namespace Gasket

open Function Set Topology Filter GasketSystem

/-- An `(N - N₂ - N₃, N₂, N₃)`-gasket: `N` pieces `ψ_i(F)` with contracting injective maps `ψ_i` with the fixed points `y_i`; `ψ_i(F)` and `ψ_{i+1}(F)` have
exactly the point `ψ_i(y_{i+N₃}) = ψ_{i+1}(y_{i+1-N₂})` in common, no other two pieces meet, and `y_i` lies in no other piece. -/
structure IsNGasket {F : Type*} [MetricSpace F] {N : ℕ} (N₂ N₃ : ZMod N) (ψ : ZMod N → F → F) (y : ZMod N → F) : Prop where
  contr : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i u v, dist (ψ i u) (ψ i v) ≤ r * dist u v
  inj : ∀ i, Injective (ψ i)
  cover : ∀ x, ∃ i, x ∈ range (ψ i)
  fixed : ∀ i, ψ i (y i) = y i
  common : ∀ i, range (ψ i) ∩ range (ψ (i + 1)) = {ψ i (y (i + N₃))}
  common' : ∀ i, ψ i (y (i + N₃)) = ψ (i + 1) (y (i + 1 - N₂))
  disj : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → Disjoint (range (ψ i)) (range (ψ j))
  own : ∀ i j, y i ∈ range (ψ j) → j = i

namespace IsNGasket

variable {F : Type*} [MetricSpace F] {N : ℕ} [NeZero N] {N₂ N₃ : ZMod N} {ψ : ZMod N → F → F} {y : ZMod N → F}

/-- `ψ_{w_0} ∘ ⋯ ∘ ψ_{w_{k-1}}` -/
def comp (ψ : ZMod N → F → F) : List (ZMod N) → F → F
  | [], x => x
  | i :: w, x => ψ i (comp ψ w x)

omit [NeZero N] in
/-- a point has exactly one image under the coding map: existence and uniqueness of the point with a given address -/
theorem exists_coding [CompactSpace F] (h : IsNGasket N₂ N₃ ψ y) : ∃ π : (ℕ → ZMod N) → F, (∀ s, π s = ψ (s 0) (π (sh s))) ∧ Surjective π ∧
    ∀ [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)], Continuous π := by
  obtain ⟨r, h0, h1, hr⟩ := h.contr
  have hb : ∀ u v : F, dist u v ≤ Metric.diam (univ : Set F) := fun u v => Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ u) (mem_univ v)
  set D := Metric.diam (univ : Set F)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : ∀ k, ∀ s : ℕ → ZMod N, ∀ u v, dist (comp ψ (pre s k) u) (comp ψ (pre s k) v) ≤ r ^ k * D := by
    intro k
    induction k with
    | zero => intro s u v; rw [pow_zero, one_mul]; exact hb _ _
    | succ k ih =>
      intro s u v
      refine (hr _ _ _).trans ?_
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih _ _ _) h0
  have hlim : Tendsto (fun k : ℕ => r ^ k * D) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const D; rwa [zero_mul] at this
  have hψ : ∀ i, Continuous (ψ i) := fun i => (LipschitzWith.of_dist_le_mul (K := ⟨r, h0⟩) (hr i)).continuous
  have hcomp : ∀ w : List (ZMod N), Continuous (comp ψ w) := by
    intro w; induction w with
    | nil => exact continuous_id
    | cons i w ih => exact (hψ i).comp ih
  have hanti : ∀ k, ∀ s : ℕ → ZMod N, range (comp ψ (pre s (k + 1))) ⊆ range (comp ψ (pre s k)) := by
    intro k; induction k with
    | zero => intro s x _; exact ⟨x, rfl⟩
    | succ k ih => rintro s _ ⟨u, rfl⟩; obtain ⟨v, hv⟩ := ih (sh s) ⟨u, rfl⟩; exact ⟨v, congrArg (ψ (s 0)) hv⟩
  have hex : ∀ s : ℕ → ZMod N, ∃ x, ∀ k, x ∈ range (comp ψ (pre s k)) := fun s => by
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => range (comp ψ (pre s k))) (fun k => hanti k s)
      (fun k => ⟨_, ⟨y 0, rfl⟩⟩) (isCompact_range (hcomp _)) (fun k => (isCompact_range (hcomp _)).isClosed)
    exact ⟨x, fun k => mem_iInter.1 hx k⟩
  choose π hπ using hex
  have huniq : ∀ s x, (∀ k, x ∈ range (comp ψ (pre s k))) → π s = x := fun s x hx => by
    refine dist_le_zero.1 (ge_of_tendsto' hlim fun k => ?_)
    obtain ⟨u, hu⟩ := hπ s k; obtain ⟨v, hv⟩ := hx k
    rw [← hu, ← hv]; exact hc _ _ _ _
  refine ⟨π, fun s => huniq _ _ fun k => ?_, fun x => ?_, ?_⟩
  · cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k => obtain ⟨u, hu⟩ := hπ (sh s) k; exact ⟨u, congrArg (ψ (s 0)) hu⟩
  · choose f hf using h.cover
    choose g hg using hf
    refine ⟨fun i => f (g^[i] x), huniq _ _ fun k => ?_⟩
    induction k generalizing x with
    | zero => exact ⟨x, rfl⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih (g x)
      refine ⟨u, ?_⟩
      conv_rhs => rw [← hg x]
      exact congrArg (ψ (f x)) hu
  · intro _ _
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    have hopen : IsOpen {t : ℕ → ZMod N | ∀ i ∈ Finset.range k, t i = s i} := by
      have e : {t : ℕ → ZMod N | ∀ i ∈ Finset.range k, t i = s i} = ⋂ i ∈ Finset.range k, (fun t : ℕ → ZMod N => t i) ⁻¹' {s i} := by ext t; simp
      rw [e]; exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
    have hpre : ∀ k (s t : ℕ → ZMod N), (∀ i < k, t i = s i) → pre t k = pre s k := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih => intro s t h; simp only [pre]; rw [h 0 (by omega), ih (sh s) (sh t) fun i hi => h _ (by omega)]
    filter_upwards [hopen.mem_nhds fun i _ => rfl] with t ht
    refine lt_of_le_of_lt ?_ hk
    obtain ⟨u, hu⟩ := hπ t k; obtain ⟨v, hv⟩ := hπ s k
    rw [hpre k s t fun i hi => ht i (Finset.mem_range.2 hi)] at hu
    rw [← hu, ← hv]; exact hc _ _ _ _

omit [NeZero N] in
/-- the addresses of an `N`-gasket -/
theorem glued [CompactSpace F] (h : IsNGasket N₂ N₃ ψ y) : ∃ π : (ℕ → ZMod N) → F, (∀ s, π s = ψ (s 0) (π (sh s))) ∧ Glued (tailA N₃) (tailB N₂) π := by
  obtain ⟨π, h1, h2, h3⟩ := h.exists_coding
  have hy : ∀ i s, π s = y i ↔ s = fun _ => i := by
    have fwd : ∀ k, ∀ i s, π s = y i → s k = i := by
      intro k; induction k with
      | zero => intro i s e; exact h.own i _ ⟨_, (h1 s).symm.trans e⟩
      | succ k ih =>
        intro i s e
        have e0 : s 0 = i := h.own i _ ⟨_, (h1 s).symm.trans e⟩
        refine ih i (sh s) (h.inj i ?_)
        rw [h.fixed, ← e, h1 s, e0]
    intro i s
    refine ⟨fun e => funext fun k => fwd k i s e, ?_⟩
    rintro rfl
    obtain ⟨s, hs⟩ := h2 (y i)
    rw [← hs]; congr 1; funext k; exact (fwd k i s hs).symm
  refine ⟨π, h1, h2, h3, fun s t e => ?_, fun s t e => ?_⟩
  · rw [h1 s, h1 t, e]; exact (h.inj _).eq_iff
  have key : ∀ s t : ℕ → ZMod N, t 0 = s 0 + 1 → (π s = π t ↔ sh s = tailA N₃ (s 0) ∧ sh t = tailB N₂ (s 0)) := by
    intro s t e1
    constructor
    · intro e2
      have h4 : π s ∈ range (ψ (s 0)) ∩ range (ψ (s 0 + 1)) := ⟨⟨_, (h1 s).symm⟩, by rw [e2, ← e1]; exact ⟨_, (h1 t).symm⟩⟩
      rw [h.common] at h4
      have h4 : π s = ψ (s 0) (y (s 0 + N₃)) := h4
      constructor
      · refine (hy (s 0 + N₃) _).1 (h.inj (s 0) ?_); rw [← h1, h4]
      · refine (hy (s 0 + 1 - N₂) _).1 (h.inj (t 0) ?_); rw [← h1, ← e2, h4, h.common', e1]
    · rintro ⟨e2, e3⟩
      rw [h1 s, h1 t, (hy _ _).2 e2, (hy _ _).2 e3, e1]; exact h.common' _
  constructor
  · intro e2
    by_cases e3 : t 0 = s 0 + 1
    · obtain ⟨a, b⟩ := (key s t e3).1 e2; exact ⟨s 0, Or.inl ⟨rfl, a, e3, b⟩⟩
    by_cases e4 : s 0 = t 0 + 1
    · obtain ⟨a, b⟩ := (key t s e4).1 e2.symm; exact ⟨t 0, Or.inr ⟨rfl, a, e4, b⟩⟩
    · exact absurd ⟨_, (h1 t).symm⟩ (Set.disjoint_left.1 (h.disj _ _ e e3 e4) (by rw [← e2]; exact ⟨_, (h1 s).symm⟩))
  · rintro ⟨j, ⟨rfl, a, e3, b⟩ | ⟨rfl, a, e3, b⟩⟩
    · exact (key s t e3).2 ⟨a, b⟩
    · exact ((key t s e3).2 ⟨a, b⟩).symm

end IsNGasket

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

theorem nsmul_ang (l : ZMod N) : n • ang N l = ang N (n * l) := by
  induction n with
  | zero => rw [zero_nsmul, Nat.cast_zero, zero_mul]; have := ang_intCast N 0; simp at this; exact this.symm
  | succ n ih => rw [succ_nsmul, ih, ← ang_add]; congr 1; push_cast; ring

theorem piece_shift {x : UnitAddCircle} {j : ZMod N} (h : A.γ x ∈ range (A.g j)) (l : ZMod N) : A.γ (x + ang N l) ∈ range (A.g (j + l)) := by
  have h1 : A.γ x ∈ range (A.g j) ∩ range A.γ := ⟨h, _, rfl⟩
  rw [A.arc_β] at h1
  obtain ⟨s, hs, e⟩ := h1
  have e' : (A.θ₀ + ang N j + (s : UnitAddCircle)) = x := A.γ_inj e
  have h2 : A.γ (x + ang N l) ∈ range (A.g (j + l)) ∩ range A.γ := by
    rw [A.arc_β]; refine ⟨s, hs, ?_⟩
    change A.γ _ = _
    rw [← e', ang_add]; congr 1; abel
  exact h2.1

/-- The fixed point `γ(θ_p)` lies in the piece `J_α`; then `γ(θ_p + l/N)` has the address `α + n^k l`, `k ≥ 0`. -/
theorem addr_fixed {θp : UnitAddCircle} (hp : n • θp = θp) {α : ZMod N} (hα : A.γ θp ∈ range (A.g α)) (l : ZMod N) :
    A.toSystem.IsAddr (fun k => α + (n : ZMod N) ^ k * l) (A.γ (θp + ang N l)) := by
  intro k
  induction k generalizing l with
  | zero => exact ⟨_, rfl⟩
  | succ k ih =>
    have h1 := A.piece_shift hα l
    have h2 := ih (n * l)
    have e : sh (fun k => α + (n : ZMod N) ^ k * l) = fun k => α + (n : ZMod N) ^ k * (n * l) := by funext k; simp only [sh]; ring
    obtain ⟨u, hu⟩ := h2
    refine ⟨u, ?_⟩
    change A.g (α + (n : ZMod N) ^ 0 * l) (A.toSystem.G (pre (sh fun k => α + (n : ZMod N) ^ k * l) k) u) = _
    rw [e, hu, pow_zero, one_mul]
    have h3 : A.R (A.γ (θp + ang N l)) = A.γ (θp + ang N (n * l)) := by rw [A.R_γ, nsmul_add, hp, nsmul_ang]
    rw [← h3]; exact A.g_R_of_mem h1

/-- **Proposition 8.12, abstract form**: if the critical values are of the form `γ(θ_p + l/N)` with a fixed angle `θ_p`, then `J` is homeomorphic to
every space with the addresses of an `(N-(n-k), n-k, k)`-gasket; here `γ(θ_p) ∈ J_α` and `R(c_{α+1}) = γ(θ_p + k/N)`. -/
theorem vertex_values [TopologicalSpace J] [T2Space J] [CompactSpace J] (hS : Shrinks A.toSystem) {θp : UnitAddCircle} (hp : n • θp = θp)
    {α k : ZMod N} (hα : A.γ θp ∈ range (A.g α)) (hk : A.R (A.c (α + 1)) = A.γ (θp + ang N k)) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {π' : (ℕ → ZMod N) → Y} (h' : Glued (tailA k) (tailB ((n : ZMod N) - k)) π') :
    ∃ h : J ≃ₜ Y, (∀ s, h (pi hS s) = π' (twist (phiN n α) (-α) s)) ∧ (∀ l, h (A.γ (θp + ang N l)) = π' fun _ => l) ∧
      ∀ s x, A.toSystem.IsAddr s x → h x = π' (twist (phiN n α) (-α) s) := by
  have hv : ∀ j, A.toSystem.v (j + 1) = A.γ (θp + ang N (k + n * (j - α))) := by
    intro j
    have e : (A.θ₀ : UnitAddCircle) + ang N (j + 1) = A.θ₀ + ang N (α + 1) + ang N (j - α) := by
      rw [add_assoc, ← ang_add]; congr 2; ring
    change A.R (A.γ (A.θ₀ + ang N (j + 1))) = _
    rw [e, A.R_γ, nsmul_add, nsmul_ang]
    have h2 : n • ((A.θ₀ : UnitAddCircle) + ang N (α + 1)) = θp + ang N k := A.γ_inj (by rw [← A.R_γ]; exact hk)
    rw [h2, ang_add, add_assoc]
  have hg := GasketSystem.glued hS (ξ := fun j i => α + (n : ZMod N) ^ i * (k + n * (j - α))) fun j => by
    rw [hv]; exact A.addr_fixed hp hα _
  obtain ⟨h, hh⟩ := hg.homeo (phiN n α) h' (fun j c => (twist_tails n α k j c).1) (fun j c => (twist_tails n α k j c).2) (-α)
  have h3 : ∀ s x, A.toSystem.IsAddr s x → h x = π' (twist (phiN n α) (-α) s) := fun s x hs => by rw [← hh, (pi_eq_iff hS).2 hs]
  refine ⟨h, hh, fun l => ?_, h3⟩
  rw [h3 _ _ (A.addr_fixed hp hα l)]
  congr 1; funext i; rw [twist_geo]; ring

end AngleData

end Gasket
