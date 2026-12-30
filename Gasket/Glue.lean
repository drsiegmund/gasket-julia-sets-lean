import Gasket.CodingTwo
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Quotients of the space of sequences by gluing pairs

A coding `π : (ℕ → ZMod N) → X` is described by its two *tails* `a j`, `b j`: the only identifications are `p j (a j) ~ p (j+1) (b j)`.
A twist (a homeomorphism of the space of sequences which acts letter by letter, with a state) which maps the tails of one coding to
the tails of another one induces a homeomorphism of the quotients. This is used for Theorem 8.7 and
Proposition 8.12.
-/

namespace Gasket

open Function Set Topology

variable {N : ℕ}

/-- `π` is a continuous surjection, `π(ls)` determines `π(s)`, and two sequences with different first letters have the same image exactly if they
are `j (a j)` and `(j+1) (b j)`. -/
structure Glued {X : Type*} [TopologicalSpace X] (a b : ZMod N → ℕ → ZMod N) (π : (ℕ → ZMod N) → X) : Prop where
  surj : Surjective π
  cont : ∀ [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)], Continuous π
  step : ∀ s t : ℕ → ZMod N, s 0 = t 0 → (π s = π t ↔ π (sh s) = π (sh t))
  glue : ∀ s t : ℕ → ZMod N, s 0 ≠ t 0 → (π s = π t ↔ ∃ j, (s 0 = j ∧ sh s = a j ∧ t 0 = j + 1 ∧ sh t = b j) ∨
    (t 0 = j ∧ sh t = a j ∧ s 0 = j + 1 ∧ sh s = b j))

/-- the twist: the letter `l` is replaced by `l + c`, where the state `c` changes to `c + φ(l)` after the letter `l` -/
def tw (φ : ZMod N → ZMod N) : ℕ → ZMod N → (ℕ → ZMod N) → ZMod N
  | 0, c, s => s 0 + c
  | k + 1, c, s => tw φ k (c + φ (s 0)) (sh s)

/-- the twist with initial state `c` -/
def twist (φ : ZMod N → ZMod N) (c : ZMod N) (s : ℕ → ZMod N) : ℕ → ZMod N := fun k => tw φ k c s

variable (φ : ZMod N → ZMod N)

theorem twist_zero (c) (s : ℕ → ZMod N) : twist φ c s 0 = s 0 + c := rfl

theorem sh_twist (c) (s : ℕ → ZMod N) : sh (twist φ c s) = twist φ (c + φ (s 0)) (sh s) := rfl

theorem twist_injective (c) : Injective (twist φ c) := by
  intro s t h
  funext k
  induction k generalizing c s t with
  | zero => exact add_right_cancel (congrFun h 0)
  | succ k ih =>
    have h0 : s 0 = t 0 := add_right_cancel (congrFun h 0)
    have h1 := congrArg sh h
    rw [sh_twist, sh_twist, h0] at h1
    exact ih _ h1

/-- the inverse of the twist -/
def untw : ℕ → ZMod N → (ℕ → ZMod N) → ZMod N
  | 0, c, t => t 0 - c
  | k + 1, c, t => untw k (c + φ (t 0 - c)) (sh t)

theorem twist_surjective (c) : Surjective (twist φ c) := by
  intro t
  refine ⟨fun k => untw φ k c t, ?_⟩
  funext k
  induction k generalizing c t with
  | zero => change t 0 - c + c = t 0; ring
  | succ k ih => exact ih (c + φ (t 0 - c)) (sh t)

theorem twist_continuous [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)] (c) : Continuous (twist φ c) := by
  refine continuous_pi fun k => ?_
  induction k generalizing c with
  | zero => exact (continuous_of_discreteTopology (f := fun l : ZMod N => l + c)).comp (continuous_apply 0)
  | succ k ih =>
    have h1 : Continuous fun p : ZMod N × (ℕ → ZMod N) => twist φ (c + φ p.1) p.2 k :=
      continuous_prod_of_discrete_left.2 fun l => ih (c + φ l)
    have h2 : Continuous fun s : ℕ → ZMod N => (s 0, sh s) :=
      (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply (i + 1))
    exact h1.comp h2

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b a' b' : ZMod N → ℕ → ZMod N} {π : (ℕ → ZMod N) → X}
  {π' : (ℕ → ZMod N) → Y}

/-- the kernels correspond -/
theorem Glued.ker_iff (h : Glued a b π) (h' : Glued a' b' π') (ha : ∀ j c, twist φ (c + φ j) (a j) = a' (j + c))
    (hb : ∀ j c, twist φ (c + φ (j + 1)) (b j) = b' (j + c)) (c) (s t : ℕ → ZMod N) :
    π s = π t ↔ π' (twist φ c s) = π' (twist φ c t) := by
  by_cases hst : s = t
  · subst hst; simp
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by by_contra h; push Not at h; exact hst (funext h)
  induction k using Nat.strong_induction_on generalizing c s t with
  | _ k ih =>
  by_cases h0 : s 0 = t 0
  · cases k with
    | zero => exact absurd h0 hk
    | succ k =>
      have h1 : twist φ c s 0 = twist φ c t 0 := by rw [twist_zero, twist_zero, h0]
      rw [h.step s t h0, h'.step _ _ h1, sh_twist, sh_twist, h0]
      exact ih k (by omega) _ _ _ (fun e => hk (congrFun e k)) hk
  · have h1 : twist φ c s 0 ≠ twist φ c t 0 := fun e => h0 (add_right_cancel e)
    rw [h.glue s t h0, h'.glue _ _ h1]
    have key : ∀ s t : ℕ → ZMod N, ∀ j, (s 0 = j ∧ sh s = a j ∧ t 0 = j + 1 ∧ sh t = b j) ↔
        (twist φ c s 0 = j + c ∧ sh (twist φ c s) = a' (j + c) ∧ twist φ c t 0 = j + c + 1 ∧ sh (twist φ c t) = b' (j + c)) := by
      intro s t j
      constructor
      · rintro ⟨e1, e2, e3, e4⟩
        refine ⟨by rw [twist_zero, e1], by rw [sh_twist, e1, e2, ha], by rw [twist_zero, e3]; ring, by rw [sh_twist, e3, e4, hb]⟩
      · rintro ⟨e1, e2, e3, e4⟩
        have e1' : s 0 = j := add_right_cancel e1
        have e3' : t 0 = j + 1 := by
          have : t 0 + c = j + c + 1 := e3
          exact add_right_cancel (this.trans (by ring))
        rw [sh_twist, e1', ← ha] at e2
        rw [sh_twist, e3', ← hb] at e4
        exact ⟨e1', twist_injective φ _ e2, e3', twist_injective φ _ e4⟩
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j + c, hj.imp (key s t j).1 (key t s j).1⟩
    · rintro ⟨j, hj⟩
      refine ⟨j - c, ?_⟩
      have h2 := key s t (j - c)
      have h3 := key t s (j - c)
      rw [sub_add_cancel] at h2 h3
      exact hj.imp h2.2 h3.2

/-- **The induced homeomorphism** -/
theorem Glued.homeo [NeZero N] [T2Space X] [T2Space Y] [CompactSpace X] (h : Glued a b π) (h' : Glued a' b' π')
    (ha : ∀ j c, twist φ (c + φ j) (a j) = a' (j + c)) (hb : ∀ j c, twist φ (c + φ (j + 1)) (b j) = b' (j + c)) (c) :
    ∃ f : X ≃ₜ Y, ∀ s, f (π s) = π' (twist φ c s) := by
  let : TopologicalSpace (ZMod N) := ⊥
  have : DiscreteTopology (ZMod N) := ⟨rfl⟩
  have : CompactSpace (ℕ → ZMod N) := Pi.compactSpace
  have hiff := h.ker_iff φ h' ha hb c
  let f : X → Y := fun x => π' (twist φ c (surjInv h.surj x))
  have hf : ∀ s, f (π s) = π' (twist φ c s) := fun s => (hiff _ _).1 (surjInv_eq h.surj _)
  have hq : IsQuotientMap π := h.cont.isClosedMap.isQuotientMap h.cont h.surj
  have hfc : Continuous f := by
    rw [hq.continuous_iff, show f ∘ π = π' ∘ twist φ c from funext hf]
    exact h'.cont.comp (twist_continuous φ c)
  have hfi : Injective f := by
    intro x y e
    obtain ⟨s, rfl⟩ := h.surj x
    obtain ⟨t, rfl⟩ := h.surj y
    rw [hf, hf] at e; exact (hiff s t).2 e
  have hfs : Surjective f := by
    intro y
    obtain ⟨t, rfl⟩ := h'.surj y
    obtain ⟨s, rfl⟩ := twist_surjective φ c t
    exact ⟨π s, hf s⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc, hf⟩

end

namespace GasketSystem

variable {J : Type*} {n m : ℕ} {S : GasketSystem J N n m} [TopologicalSpace J] [T2Space J] [CompactSpace J]

/-- **Lemma 7.1(a)-(c)** in the form used here: both tails at `j` are the address of the critical value `v_{j+1}`. -/
theorem glued (hS : Shrinks S) {ξ : ZMod N → ℕ → ZMod N} (hξ : ∀ j, S.IsAddr (ξ j) (S.v (j + 1))) : Glued ξ ξ (pi hS) where
  surj := pi_surjective hS
  cont := pi_continuous hS
  step := fun s t h => by
    rw [pi_scons hS s, pi_scons hS t, h]; exact (g_injective S _).eq_iff
  glue := fun s t h => by
    have key : ∀ s t : ℕ → ZMod N, pi hS s = pi hS t → t 0 = s 0 + 1 → sh s = ξ (s 0) ∧ sh t = ξ (s 0) := by
      intro s t e h1
      have hs := isAddr_iff.1 (pi_spec hS s)
      have ht := isAddr_iff.1 (pi_spec hS t)
      rw [← e] at ht
      have hne : s 0 ≠ t 0 := by
        have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
        rw [h1]; simp
      have hc : pi hS s = S.c (s 0 + 1) := by
        rcases common_point hne hs.1 ht.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e2, e1]
        · exfalso; rw [h1, add_assoc] at e1; exact two_ne (S := S) (left_eq_add.1 e1)
      have hv : S.R (pi hS s) = S.v (s 0 + 1) := by rw [hc]; rfl
      rw [hv] at hs ht
      exact ⟨addr_unique (fun k => v_orbit _ k) hs.2 (hξ _), addr_unique (fun k => v_orbit _ k) ht.2 (hξ _)⟩
    have back : ∀ s t : ℕ → ZMod N, ∀ j, s 0 = j → sh s = ξ j → t 0 = j + 1 → sh t = ξ j → pi hS s = pi hS t := by
      intro s t j e1 e2 e3 e4
      have h1 : S.IsAddr s (S.c (j + 1)) := isAddr_iff.2 ⟨by rw [e1]; exact c_mem_left j, by rw [e2]; exact hξ j⟩
      have h2 : S.IsAddr t (S.c (j + 1)) := isAddr_iff.2 ⟨by rw [e3]; exact c_mem_right _, by rw [e4]; exact hξ j⟩
      rw [(pi_eq_iff hS).2 h1, (pi_eq_iff hS).2 h2]
    constructor
    · intro e
      have hs := (isAddr_iff.1 (pi_spec hS s)).1
      have ht := (isAddr_iff.1 (pi_spec hS t)).1
      rw [← e] at ht
      rcases common_point h hs ht with ⟨e1, -⟩ | ⟨e1, -⟩
      · obtain ⟨h1, h2⟩ := key s t e e1
        exact ⟨s 0, Or.inl ⟨rfl, h1, e1, h2⟩⟩
      · obtain ⟨h1, h2⟩ := key t s e.symm e1
        exact ⟨t 0, Or.inr ⟨rfl, h1, e1, h2⟩⟩
    · rintro ⟨j, ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩
      · exact back s t j e1 e2 e3 e4
      · exact (back t s j e1 e2 e3 e4).symm

end GasketSystem

/-- the tails of the `(N-N₂-N₃, N₂, N₃)`-gasket: constant sequences -/
def tailA (k : ZMod N) (i : ZMod N) : ℕ → ZMod N := fun _ => i + k
def tailB (k : ZMod N) (i : ZMod N) : ℕ → ZMod N := fun _ => i + 1 - k

/-- the state function which straightens the addresses `α + n^k l` -/
def phiN (n : ℕ) (α : ZMod N) (l : ZMod N) : ZMod N := -((n - 1) * (l - α))

theorem twist_geo (n : ℕ) (α l c : ZMod N) (k : ℕ) : twist (phiN n α) c (fun i => α + n ^ i * l) k = α + l + c := by
  induction k generalizing c l with
  | zero => change α + n ^ 0 * l + c = _; ring
  | succ k ih =>
    have e : sh (fun i => α + (n : ZMod N) ^ i * l) = fun i => α + n ^ i * (n * l) := by funext i; simp only [sh]; ring
    change twist (phiN n α) (c + phiN n α (α + n ^ 0 * l)) (sh fun i => α + (n : ZMod N) ^ i * l) k = _
    rw [e, ih, phiN]; ring

/-- the tails of an MS map whose critical values are the points `ω^l γ(0)` are straightened to constant tails -/
theorem twist_tails (n : ℕ) (α k : ZMod N) (j c : ZMod N) :
    twist (phiN n α) (c + phiN n α j) (fun i => α + (n : ZMod N) ^ i * (k + n * (j - α))) = tailA k (j + c) ∧
    twist (phiN n α) (c + phiN n α (j + 1)) (fun i => α + (n : ZMod N) ^ i * (k + n * (j - α))) = tailB ((n : ZMod N) - k) (j + c) := by
  constructor <;> funext i <;> rw [twist_geo] <;> simp only [phiN, tailA, tailB] <;> ring

end Gasket
