import Gasket.Wandering

/-!
# `J` is the Julia set

In this project `J` is defined as the boundary of the basin of `∞` (`Julia`). Here it is proved that this is the Julia set in the usual sense, the
complement of the set where the iterates form a normal family. The definitions `FatouSet` and `JuliaSet` are those of the library
`no-wandering-domains`; normality refers to locally uniform convergence in the sphere.
-/

namespace Gasket

open Function Set Filter Topology
open OnePoint hiding some
open NoWanderingDomains (FatouSet JuliaSet)

variable {lam : ℂ} {n m : ℕ}

/-- near `∞` the `k`-th iterate has absolute value at least `k` -/
theorem iter_large (hn : 2 ≤ n) {z : ℂ} (hz : 3 + ‖lam‖ < ‖z‖) (k : ℕ) :
    ∃ w : ℂ, (Rhat lam n m)^[k] (z : Sph) = (w : Sph) ∧ 3 + ‖lam‖ < ‖w‖ ∧ (k : ℝ) ≤ ‖w‖ := by
  induction k with
  | zero => exact ⟨z, rfl, hz, by simp⟩
  | succ k ih =>
    obtain ⟨w, h1, h2, h3⟩ := ih
    have h0 := norm_nonneg lam
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have := escape (m := m) hn h2
    refine ⟨R lam n m w, by rw [iterate_succ_apply', h1, Rhat_coe hw0], by linarith, by push_cast; linarith⟩

/-- near `∞` the iterates tend to `∞` uniformly -/
theorem iter_uniform (hn : 2 ≤ n) (ρ : ℝ) : ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ nbInf (3 + ‖lam‖), (Rhat lam n m)^[k] x ∈ nbInf ρ := by
  obtain ⟨K, hK⟩ := exists_nat_gt ρ
  refine ⟨K, fun k hk x hx => ?_⟩
  induction x using OnePoint.rec with
  | infty => rw [Rhat_iter_infty]; exact infty_mem_nbInf ρ
  | coe z =>
    obtain ⟨w, h1, -, h3⟩ := iter_large (m := m) hn (coe_mem_nbInf.1 hx) k
    rw [h1, coe_mem_nbInf]
    exact hK.trans_le ((Nat.cast_le.2 hk).trans h3)

/-- on the basin of `∞` the iterates are normal -/
theorem basin_sub_fatou (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : basin lam n m ⊆ FatouSet (Rhat lam n m) := by
  intro x hx
  obtain ⟨k₀, hk₀⟩ := ((show Tendsto (fun k => (Rhat lam n m)^[k] x) atTop (𝓝 ∞) from hx).eventually
    ((isOpen_nbInf (3 + ‖lam‖)).mem_nhds (infty_mem_nbInf _))).exists
  refine ⟨(Rhat lam n m)^[k₀] ⁻¹' nbInf (3 + ‖lam‖), ((isOpen_nbInf _).preimage (iter_cont hlam hn hm k₀)).mem_nhds hk₀, fun seq => ?_⟩
  choose k hk using fun j => (seq j).2
  by_cases hb : ∃ N, ∃ᶠ j in atTop, k j = N
  · -- one iterate occurs infinitely often
    obtain ⟨N, hN⟩ := hb
    obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hN
    refine ⟨φ, hφ, (Rhat lam n m)^[N], fun u hu y _ => ⟨univ, univ_mem, Eventually.of_forall fun j z _ => ?_⟩⟩
    change (_, (seq (φ j) : Sph → Sph) z) ∈ u
    rw [← hk, h j]
    exact refl_mem_uniformity hu
  · -- the iterates tend to `∞`
    have hT : Tendsto k atTop atTop := by
      refine tendsto_atTop.2 fun N => ?_
      have h1 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range N, k j ≠ i := by
        rw [Filter.eventually_all_finset]
        exact fun i _ => not_frequently.1 fun h => hb ⟨i, h⟩
      filter_upwards [h1] with j hj
      by_contra h
      exact hj (k j) (Finset.mem_range.2 (not_le.1 h)) rfl
    refine ⟨id, strictMono_id, fun _ => ∞, fun u hu y _ => ⟨_, self_mem_nhdsWithin, ?_⟩⟩
    obtain ⟨V, hVu, hVo, hV⟩ := mem_nhds_iff.1 (mem_nhds_left (∞ : Sph) hu)
    obtain ⟨ρ, -, hρ⟩ := exists_nbInf_subset hVo hV
    obtain ⟨K, hK⟩ := iter_uniform (lam := lam) (m := m) hn ρ
    filter_upwards [hT.eventually_ge_atTop (K + k₀)] with j hj z hz
    change (_, (seq j : Sph → Sph) z) ∈ u
    rw [← hk, show k j = (k j - k₀) + k₀ by omega]
    refine hVu (hρ ?_)
    change (Rhat lam n m)^[(k j - k₀) + k₀] z ∈ nbInf ρ
    rw [iterate_add_apply]
    exact hK _ (by omega) _ hz

/-- **`J` is the Julia set**: for `λ ≠ 0`, `n ≥ 2`, `m ≥ 1` the boundary of the basin of `∞` is the complement of the set of normality. -/
theorem julia_eq (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : Julia lam n m = JuliaSet (Rhat lam n m) := by
  refine subset_antisymm (fun x hx h => fatou_sub hlam hn hm h hx) fun x hx => ⟨?_, ?_⟩
  · by_contra h
    exact hx (sub_fatou hlam hn hm h)
  · exact fun h => hx (basin_sub_fatou hlam hn hm (interior_subset h))

end Gasket
