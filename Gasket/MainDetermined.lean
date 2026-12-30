import Gasket.Main
import Gasket.Cliques
import Gasket.Determined

/-!
# Corollary 7.7 for `R_{λ,n,m}`: the Julia set determines the exponents and `λ`
-/

namespace Gasket

open Complex Function Set Filter Topology GasketSystem
open OnePoint hiding some

theorem setCongr_val {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A = B) (x : A) :
    ((Homeomorph.setCongr h x : B) : X) = x := rfl

/-- A homeomorphism `J → J'` which is the identity on the points of the sphere preserves the exponents, if `β = β'` and
`Crit = Crit'`. -/
theorem exponents_main {lam mu : ℂ} {n m n' m' : ℕ} [NeZero (n + m)] [NeZero (n' + m')] (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (I : Input lam n m) (I' : Input mu n' m')
    (P : I.PlaneInput hlam hn hm) (P' : I'.PlaneInput hmu hn' hm') (h : Julia lam n m ≃ₜ Julia mu n' m')
    (hval : ∀ x, ((h x : Julia mu n' m') : Sph) = x) (hB : Bas lam n m = Bas mu n' m')
    (hC : ((↑) '' Crit lam n m : Set Sph) = (↑) '' Crit mu n' m') : n = n' ∧ m = m' := by
  have himg : ∀ (A : Set (Julia lam n m)) (A' : Set (Julia mu n' m')), (∀ x, h x ∈ A' ↔ x ∈ A) → h '' A = A' := by
    intro A A' hA
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact (hA x).2 hx
    · intro hy; exact ⟨h.symm y, (hA _).1 (by rwa [h.apply_symm_apply]), h.apply_symm_apply y⟩
  have e : ∀ {l : ℂ} {a b : ℕ} {x : Sph}, (∃ z ∈ Crit l a b, x = (z : Sph)) ↔ x ∈ ((↑) '' Crit l a b : Set Sph) :=
    ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩
  refine exponents_eq (I.plane hlam hn hm P) (I'.plane hmu hn' hm' P') h (himg _ _ fun x => ?_) (himg _ _ fun x => ?_)
  · rw [I.sys_β, I'.sys_β, hval, hB]
  · rw [I.sys_crit, I'.sys_crit, hval, e, e, hC]

/-- The Julia set determines `B` and `T`. -/
theorem components_eq {lam mu : ℂ} {n m n' m' : ℕ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n')
    (hm' : 1 ≤ m') (hJ : Julia lam n m = Julia mu n' m') : Bas lam n m = Bas mu n' m' ∧ Trap lam n m = Trap mu n' m' := by
  constructor
  · rw [Bas, Bas, component_eq hlam hn hm infty_mem_basin, component_eq hmu hn' hm' infty_mem_basin, hJ]
  · rw [Trap, Trap, component_eq hlam hn hm zero_mem_basin, component_eq hmu hn' hm' zero_mem_basin, hJ]

/-- **Corollary 7.7** (given the inputs): if `R_{λ,n,m}` and `R_{μ,n',m'}` have the same Julia set, then `(n,m) = (n',m')` and
`λ = μ`. -/
theorem corollary_7_7_main {lam mu : ℂ} {n m n' m' : ℕ} [NeZero (n + m)] [NeZero (n' + m')] (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (I : Input lam n m) (I' : Input mu n' m')
    (P : I.PlaneInput hlam hn hm) (P' : I'.PlaneInput hmu hn' hm') (hJ : Julia lam n m = Julia mu n' m') :
    (n = n' ∧ m = m') ∧ lam = mu := by
  obtain ⟨hB, hT⟩ := components_eq hlam hmu hn hm hn' hm' hJ
  have h1 := corollary_3_4 I.rays hlam hn hm I.range_γ I.range_δ I.G
  have h2 := corollary_3_4 I'.rays hmu hn' hm' I'.range_γ I'.range_δ I'.G
  rw [hB, hT, h2] at h1
  have hexp := exponents_main hlam hmu hn hm hn' hm' I I' P P' (Homeomorph.setCongr hJ) (setCongr_val hJ) hB h1.symm
  refine ⟨hexp, ?_⟩
  -- the critical points determine `λ`
  have h3 : Crit mu n' m' = Crit lam n m := coe_injective.image_injective h1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (m * lam / n : ℂ) (show 0 < n + m by omega)
  have hc1 : c ∈ Crit lam n m := hc
  have hc2 : c ^ (n' + m') = m' * mu / n' := by rw [← h3] at hc1; exact hc1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← hexp.1, ← hexp.2, hc, div_left_inj' hn0] at hc2
  exact mul_left_cancel₀ hm0 hc2

end Gasket
