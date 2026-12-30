import Gasket.Coding

/-!
# Lemma 7.1(c): the points of `R^{-k}(Crit)` have exactly two addresses
-/

namespace Gasket

open Function Set

/-- the sequence `l s` -/
def scons {A : Type*} (l : A) (s : ℕ → A) : ℕ → A
  | 0 => l
  | k + 1 => s k

/-- the sequence `p s` for a word `p` -/
def app {A : Type*} : List A → (ℕ → A) → ℕ → A
  | [], s => s
  | l :: p, s => scons l (app p s)

theorem eq_scons {A : Type*} {l : A} {s t : ℕ → A} : t = scons l s ↔ t 0 = l ∧ sh t = s := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, rfl⟩
    funext k
    cases k with
    | zero => exact h1
    | succ k => rfl

namespace GasketSystem

variable {J : Type*} {N n m : ℕ} {S : GasketSystem J N n m}

/-- **Lemma 7.1(c)**: the addresses of `G_p(c_{j+1})` are exactly `p j ξ` and `p (j+1) ξ`, where `ξ` is the address of the
critical value `v_{j+1}`. -/
theorem addr_two (p : List (ZMod N)) (j : ZMod N) {ξ : ℕ → ZMod N} (hξ : S.IsAddr ξ (S.v (j + 1))) (u : ℕ → ZMod N) :
    S.IsAddr u (S.G p (S.c (j + 1))) ↔ u = app p (scons j ξ) ∨ u = app p (scons (j + 1) ξ) := by
  induction p generalizing u with
  | nil =>
    change S.IsAddr u (S.c (j + 1)) ↔ u = scons j ξ ∨ u = scons (j + 1) ξ
    rw [eq_scons, eq_scons, isAddr_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : sh u = ξ := addr_unique (fun k => v_orbit _ k) h2 hξ
      by_cases h : u 0 = j + 1
      · exact Or.inr ⟨h, h3⟩
      · left
        refine ⟨?_, h3⟩
        rcases common_point h h1 (c_mem_right (S := S) (j + 1)) with ⟨e, -⟩ | ⟨e, e2⟩
        · exact (add_right_cancel e).symm
        · exact absurd (S.c_inj e2).symm h
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1, h2]; exact ⟨c_mem_left j, hξ⟩
      · rw [h1, h2]; exact ⟨c_mem_right _, hξ⟩
  | cons l p ih =>
    change S.IsAddr u (S.g l (S.G p (S.c (j + 1)))) ↔ u = scons l (app p (scons j ξ)) ∨ u = scons l (app p (scons (j + 1) ξ))
    rw [eq_scons, eq_scons, isAddr_iff, S.R_g, ih]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : u 0 = l := by
        by_contra hne
        obtain ⟨i, hi⟩ := S.inter_crit hne h1 ⟨_, rfl⟩
        apply S.norel (p.length + 1) (by omega) i
        rw [hi, iterate_succ_apply, S.R_g, S.R_iter_G]
        exact ⟨_, rfl⟩
      exact h2.imp (fun h => ⟨h3, h⟩) (fun h => ⟨h3, h⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1 ▸ ⟨_, rfl⟩, Or.inl h2⟩
      · exact ⟨h1 ▸ ⟨_, rfl⟩, Or.inr h2⟩

/-- the two addresses are different -/
theorem app_ne (p : List (ZMod N)) (j : ZMod N) (ξ : ℕ → ZMod N) (S : GasketSystem J N n m) :
    app p (scons j ξ) ≠ app p (scons (j + 1) ξ) := by
  induction p with
  | nil =>
    intro h
    have h0 : j = j + 1 := congrFun h 0
    have : Fact (1 < N) := ⟨by have := S.N_ge; omega⟩
    simp at h0
  | cons l p ih =>
    intro h
    exact ih (congrArg sh h)

end GasketSystem

end Gasket
