import Gasket.BlocksABC
import Gasket.Coord
import Gasket.Delta

/-!
# The blocks of Theorems A, B, C hold for the actual maps

Under (G), and under the theorems of Böttcher, Carathéodory and Schoenflies, the map `R_{λ,n,m}` has rays `γ`, `δ` as in the blocks of Theorem A (in
particular the rays of `B` do not cross, and neither do those of `T`), and its Julia set carries the data of
the blocks of Theorems B and C, with the actual map, the actual boundaries and the actual critical points.
-/

namespace Gasket.BlocksABC

open Complex Function Set Filter Topology OnePoint

variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)]

theorem blocks_apply (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (hL : LocallyConnectedSpace (frontier (Bas lam n m))) :
    ∃ (γ δ : UnitAddCircle → ℂ) (A : AngleData (Julia lam n m) (n + m) n m),
      RayData lam n m γ δ ∧ Unlinked γ ∧ Unlinked δ ∧
      range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m) ∧ range (fun t => (δ t : Sph)) = frontier (Trap lam n m) ∧
      (∀ x, (A.R x : Sph) = Rhat lam n m x) ∧ (∀ θ, (A.γ θ : Sph) = γ θ) ∧ (∀ t, (A.δ t : Sph) = δ t) ∧
      (fun x : Julia lam n m => (x : Sph)) '' range A.toSystem.c = (↑) '' Crit lam n m := by
  obtain ⟨Φ, D⟩ := exists_discCoord hB hC hlam hn hm hG hL
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS hG
  let I := T.input D hlam hn hm hS hG
  refine ⟨I.γ, I.δ, I.toAngleData hlam hn hm, I.rays, I.rays.unl_γ, I.rays.unl_δ, I.range_γ, I.range_δ, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  ext x; constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, (I.crit_eq hn).2 ⟨j, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨j, rfl⟩ := (I.crit_eq hn).1 hz
    exact ⟨_, ⟨j, rfl⟩, rfl⟩

end Gasket.BlocksABC
