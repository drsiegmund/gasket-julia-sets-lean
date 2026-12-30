import Gasket.CellsFull

/-!
# Proposition 4.2 in seven blocks

The sectors are found by counting: every sector contains exactly one of the `N` zeros of `R`, and a point lies in as many closed sectors as its multiplicity
as a root of `P_y(z) = z^m (R(z) - y)`. The theorems `prop_4_2_block1` to `prop_4_2_block7` are the statements of the blocks.
-/

namespace Gasket.BlocksSectors

open Gasket Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)]

omit [NeZero (n + m)] in
/-- **Proposition 4.2, Block 1** (Preimages of B̄, β and Ω): the preimages of `B̄` and of `Ω`. -/
theorem prop_4_2_block1 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Rhat lam n m ⁻¹' closure (Bas lam n m) = closure (Bas lam n m) ∪ closure (Trap lam n m) ∧
    Rhat lam n m ⁻¹' frontier (Bas lam n m) = frontier (Bas lam n m) ∪ frontier (Trap lam n m) ∧
    Rhat lam n m ⁻¹' Om lam n m = Om lam n m \ closure (Trap lam n m) := by
  refine ⟨Set.ext fun x => Sectors.pre_closure hlam hn hm x, Set.ext fun x => preimage_frontier_Bas hlam hn hm x, ?_⟩
  ext x
  have := Sectors.pre_closure (lam := lam) hlam hn hm x
  simp only [Om, mem_preimage, mem_compl_iff, this, mem_union, not_or, Set.mem_sdiff]

variable {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
include T D hlam hn hm

include hS hG in
/-- **Proposition 4.2, Block 2** (Inverse branches): the components of `R⁻¹(Ω)` are the `N` disjoint sets `S_j = g_j(Ω)`, they are Jordan domains, `g_j` is continuous on `Ω̄`, holomorphic in `Ω`,
and an inverse of `R`, which is injective on the closure of `S_j`. -/
theorem prop_4_2_block2 :
    (∀ V, (∃ x ∈ Rhat lam n m ⁻¹' Om lam n m, V = connectedComponentIn (Rhat lam n m ⁻¹' Om lam n m) x) ↔ ∃ j, V = brS b j '' Om lam n m) ∧
    (∀ i j, i ≠ j → Disjoint (brS b i '' Om lam n m) (brS b j '' Om lam n m)) ∧
    ∀ j, IsJordanDomain (brS b j '' Om lam n m) ∧ ContinuousOn (brS b j) (closure (Om lam n m)) ∧ (∀ x ∈ closure (Om lam n m), Rhat lam n m (brS b j x) = x) ∧
      brS b j '' closure (Om lam n m) = closure (brS b j '' Om lam n m) ∧ InjOn (Rhat lam n m) (closure (brS b j '' Om lam n m)) ∧
      DifferentiableOn ℂ (fun z : ℂ => low (brS b j z)) {z : ℂ | (z : Sph) ∈ Om lam n m} := by
  have S := T.sectionFour D hlam hn hm hS hG
  refine ⟨fun V => (S.cells 1 V).trans ⟨?_, ?_⟩, fun i j hij => S.cells_disj [i] [j] rfl (by simpa using hij), fun j =>
    ⟨S.cell_jordan [j], S.cell_cont [j], S.cell_inv [j], S.cell_closure [j], S.cell_inj [j], S.cell_holo [j]⟩⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hw
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨[j], rfl, rfl⟩

/-- **Proposition 4.2, Block 3** (One zero in each sector): every sector contains exactly one zero of `R`; the zeros are the solutions of `z^N = -λ`, and the rotation `ρ` permutes them, and the sectors, in one cycle. -/
theorem prop_4_2_block3 : ((0 : ℂ) : Sph) ∈ (Bas lam n m)ᶜ ∧ (∀ z : ℂ, z ≠ 0 → (R lam n m z = 0 ↔ z ^ (n + m) = -lam)) ∧
    (∀ j, b j 0 ^ (n + m) = -lam) ∧ Injective (fun j => b j 0) ∧ (∀ z : ℂ, z ^ (n + m) = -lam → ∃ j, z = b j 0) ∧
    (∀ j, ∀ z : ℂ, z ^ (n + m) = -lam → (z : Sph) ∈ cell lam n m b [j] → z = b j 0) ∧
    (∀ j, b (j + 1) 0 = omega (n + m) * b j 0) ∧
    ∀ j, rotH (omega (n + m)) (omega_ne_zero _) '' cell lam n m b [j] = cell lam n m b [j + 1] := by
  have h0 := D.zero_mem_KC hn
  have hz : ∀ z : ℂ, z ≠ 0 → (R lam n m z = 0 ↔ z ^ (n + m) = -lam) := fun z hz => by
    have := pow_ne_zero m hz
    rw [R, ← mul_left_inj' this, add_mul, ← pow_add, div_mul_cancel₀ _ this, zero_mul, add_eq_zero_iff_eq_neg]
  have hne : ∀ z : ℂ, z ^ (n + m) = -lam → z ≠ 0 := by
    rintro z h rfl; rw [zero_pow (by omega)] at h; exact hlam (neg_eq_zero.1 h.symm)
  have hb : ∀ j, b j 0 ^ (n + m) = -lam := fun j => (hz _ (T.ne j 0 h0)).1 (T.R_b j 0 h0)
  have hrot : ∀ j, b (j + 1) 0 = omega (n + m) * b j 0 := fun j => by have := T.rot j 0 h0; rwa [mul_zero] at this
  have hinj : Injective fun j => b j 0 := by
    intro i j hij
    by_contra hne'
    have hc := T.toBranches.common_crit hlam (by omega) hm h0 hne' hij
    have h1 : b i 0 ^ (n + m) = m * lam / n := hc
    rw [hb i] at h1
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : ((n + m : ℕ) : ℂ) * lam = 0 := by rw [eq_div_iff hn0] at h1; push_cast; linear_combination -h1
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hlam h2
  have hsurj : ∀ z : ℂ, z ^ (n + m) = -lam → ∃ j, z = b j 0 := fun z h => by
    have h1 := (hz z (hne z h)).2 h
    obtain ⟨j, hj⟩ := T.toBranches.surj hlam (by omega) hm (hne z h) (by rw [h1]; exact h0)
    rw [h1] at hj; exact ⟨j, hj.symm⟩
  refine ⟨h0, hz, hb, hinj, hsurj, fun j z h => ?_, hrot, fun j => T.rot_cell hlam hn hm j⟩
  rintro ⟨x, hx, hxz⟩
  have h1 : Rhat lam n m (brS b j x) = x := R_brS T.toBranches j hx
  have h2 : brS b j x = (z : Sph) := hxz
  rw [h2, Rhat_coe (hne z h), (hz z (hne z h)).2 h] at h1
  rw [← h1] at h2
  exact (coe_injective h2).symm

omit D in
/-- **Proposition 4.2, Block 4** (The closed sectors which contain a given point): for `y ∈ Ω̄` the points `g_j(y)` are the `N` roots of `P_y`, counted with multiplicity. The closed sectors cover `R⁻¹(Ω̄)`; a common point of two of them is critical. -/
theorem prop_4_2_block4 : (∀ y : ℂ, (y : Sph) ∉ Bas lam n m → (X ^ (n + m) + (C lam - C y * X ^ m) : ℂ[X]) = ∏ j, (X - C (b j y))) ∧
    (∀ x : Sph, Rhat lam n m x ∉ Bas lam n m ↔ ∃ j, x ∈ cell lam n m b [j]) ∧
    ∀ i j, i ≠ j → ∀ x ∈ cell lam n m b [i], x ∈ cell lam n m b [j] → ∃ c ∈ Crit lam n m, x = c := by
  refine ⟨T.fact, fun x => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := low_KC h
    have hx : x ≠ ∞ := by rintro rfl; rw [Rhat_infty] at h2; exact coe_ne_infty _ h2
    have hx0 : low x ≠ 0 := by intro h0; rw [← coe_low hx, h0, Rhat_zero] at h2; exact coe_ne_infty _ h2
    have h3 : R lam n m (low x) = low (Rhat lam n m x) := by conv_rhs => rw [← coe_low hx, Rhat_coe hx0, low_coe]
    obtain ⟨j, hj⟩ := T.toBranches.surj hlam (by omega) hm hx0 (by rw [h3]; exact h1)
    refine ⟨j, Rhat lam n m x, h, ?_⟩
    change ((b j (low (Rhat lam n m x)) : ℂ) : Sph) = x
    rw [← h3, hj, coe_low hx]
  · rintro ⟨j, y, hy, rfl⟩
    change Rhat lam n m (brS b j y) ∉ _
    rw [R_brS T.toBranches j hy]; exact hy
  · rintro i j hij _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    obtain ⟨c, hc, h4⟩ := T.meet_one hlam hn hm hij hx hy h.symm
    exact ⟨c, hc, h4.symm⟩

include hS hG in
/-- **Proposition 4.2, Block 5** (S̄_j meets β in a_j): a critical point lies in exactly two closed sectors, `c_j` in those with the numbers `j - 1` and `j`; and `S̄_j ∩ β = a_j`. -/
theorem prop_4_2_block5 : (∀ i j : ZMod (n + m), (gam Φ (θ₀ + ang (n + m) i) : Sph) ∈ cell lam n m b [j] ↔ j = i ∨ j = i - 1) ∧
    (∀ i : ZMod (n + m), i ≠ i - 1) ∧
    ∀ j, cell lam n m b [j] ∩ frontier (Bas lam n m) = arcA (gam Φ) θ₀ j := by
  have hA := T.cell_beta D hlam hn hm hS hG
  have hN : (0 : ℝ) ≤ 1 / (n + m : ℕ) := by positivity
  have hne : ∀ i : ZMod (n + m), i ≠ i - 1 := fun i h => by
    have : Fact (1 < n + m) := ⟨by omega⟩
    have : (1 : ZMod (n + m)) = 0 := by linear_combination h
    exact one_ne_zero this
  refine ⟨fun i j => ⟨?_, ?_⟩, hne, hA⟩
  · rintro ⟨x, hx, h⟩
    have h1 : b j (low x) = gam Φ (θ₀ + ang (n + m) i) := coe_injective h
    rcases T.corner_sectors D hlam hn hm hS (low_KC hx).1 h1 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [← h]; ring)
  · rintro (rfl | rfl)
    · refine ((hA j).symm ▸ ?_ : _ ∈ cell lam n m b [j] ∩ frontier (Bas lam n m)).1
      exact ⟨0, ⟨le_rfl, hN⟩, by simp⟩
    · refine ((hA (i - 1)).symm ▸ ?_ : _ ∈ cell lam n m b [i - 1] ∩ frontier (Bas lam n m)).1
      refine ⟨1 / (n + m : ℕ), ⟨hN, le_rfl⟩, ?_⟩
      beta_reduce
      rw [← ang_one', add_assoc, ← ang_add, sub_add_cancel]

include hS hG in
/-- **Proposition 4.2, Block 6** (S̄_j meets τ in e_j): `S̄_j ∩ τ = e_j` and `∂S_j = a_j ∪ e_j`, where `δ`, `t₀` are the parametrisation of `τ` and the angle of `c_0` with respect to it. -/
theorem prop_4_2_block6 : ∀ j, cell lam n m b [j] ∩ frontier (Trap lam n m) = arcE (T.input D hlam hn hm hS hG).δ (T.input D hlam hn hm hS hG).t₀ j ∧
    frontier (brS b j '' Om lam n m) = arcA (gam Φ) θ₀ j ∪ arcE (T.input D hlam hn hm hS hG).δ (T.input D hlam hn hm hS hG).t₀ j :=
  fun j => ⟨T.cell_tau D hlam hn hm hS hG j, (T.sectionFour D hlam hn hm hS hG).sector_frontier j⟩

include hS hG in
/-- **Proposition 4.2, Block 7** (Common points of two closed sectors). -/
theorem prop_4_2_block7 : (∀ i j : ZMod (n + m), i ≠ j → cell lam n m b [i] ∩ cell lam n m b [j] =
      {(gam Φ (θ₀ + ang (n + m) i) : Sph), (gam Φ (θ₀ + ang (n + m) (i + 1)) : Sph)} ∩
      {(gam Φ (θ₀ + ang (n + m) j) : Sph), (gam Φ (θ₀ + ang (n + m) (j + 1)) : Sph)}) ∧
    closure (Om lam n m) \ Trap lam n m = ⋃ j, cell lam n m b [j] :=
  ⟨fun _ _ hij => T.cell_inter D hlam hn hm hS hG hij, by
    rw [show closure (Om lam n m) = (Bas lam n m)ᶜ from (T.sectionFour D hlam hn hm hS hG).closure_Om]; exact T.split_one D hlam hn hm⟩

end Gasket.BlocksSectors
