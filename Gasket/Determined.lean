import Gasket.Contact

/-!
# Corollary 7.7, second half: for equal exponents the Julia set determines `λ`
-/

namespace Gasket

open Complex Function Set Filter Topology OnePoint

variable {lam : ℂ} {n m : ℕ}

/-- The component of the basin which contains `a` is the component of the complement of `J` which contains `a`. -/
theorem component_eq (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {a : Sph} (ha : a ∈ basin lam n m) :
    connectedComponentIn (basin lam n m) a = connectedComponentIn (Julia lam n m)ᶜ a := by
  have ho := isOpen_basin hlam hn hm
  have hsub : basin lam n m ⊆ (Julia lam n m)ᶜ := fun x hx hJ => by
    rw [Julia, ho.frontier_eq] at hJ; exact hJ.2 hx
  apply subset_antisymm (connectedComponentIn_mono a hsub)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hsub ha)) ?_
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
    ⟨a, mem_connectedComponentIn (hsub ha), ha⟩ ?_
  rintro x ⟨h1, h2⟩
  by_contra h3
  exact connectedComponentIn_subset _ _ h2 (by rw [Julia, ho.frontier_eq]; exact ⟨h1, h3⟩)

/-- **Corollary 7.7** for equal exponents: if `R_{λ,n,m}` and `R_{μ,n,m}` satisfy (G) and have the same Julia set, then
`λ = μ`. -/
theorem corollary_7_7_equal_exponents {mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {γ δ γ' δ' : UnitAddCircle → ℂ}
    (h : RayData lam n m γ δ) (h' : RayData mu n m γ' δ')
    (hβ : range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m)) (hτ : range (fun t => (δ t : Sph)) = frontier (Trap lam n m))
    (hβ' : range (fun θ => (γ' θ : Sph)) = frontier (Bas mu n m)) (hτ' : range (fun t => (δ' t : Sph)) = frontier (Trap mu n m))
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (hG' : ∀ c ∈ Crit mu n m, (c : Sph) ∈ frontier (Bas mu n m))
    (hJ : Julia lam n m = Julia mu n m) : lam = mu := by
  have hB : Bas lam n m = Bas mu n m := by
    rw [Bas, Bas, component_eq hlam hn hm infty_mem_basin, component_eq hmu hn hm infty_mem_basin, hJ]
  have hT : Trap lam n m = Trap mu n m := by
    rw [Trap, Trap, component_eq hlam hn hm zero_mem_basin, component_eq hmu hn hm zero_mem_basin, hJ]
  have h1 := corollary_3_4 h hlam hn hm hβ hτ hG
  have h2 := corollary_3_4 h' hmu hn hm hβ' hτ' hG'
  rw [hB, hT, h2] at h1
  have h3 : Crit mu n m = Crit lam n m := coe_injective.image_injective h1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (m * lam / n : ℂ) (show 0 < n + m by omega)
  have hc1 : c ∈ Crit lam n m := hc
  have hc2 : c ^ (n + m) = m * mu / n := by rw [← h3] at hc1; exact hc1
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hc, div_left_inj' hn'] at hc2
  exact mul_left_cancel₀ hm' hc2

end Gasket
