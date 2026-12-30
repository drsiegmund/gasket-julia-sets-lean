import Gasket.Basics
import Mathlib.Topology.Connected.Basic

/-!
# The basin of `∞`, `B`, `T` and the Julia set; Lemma 2.8

The basin of `∞`, the immediate basin `B`, the trap door `T` and the Julia set `J` of `R(z) = zⁿ + λ/z^m` on the Riemann
sphere `OnePoint ℂ`. `periodic_crit_notMem_closure` proves that a periodic free critical point is not in `J`; so Lemma 2.8
holds as stated in the article (`lemma_2_8`).
-/

namespace Gasket

open Complex Function Set Filter Topology OnePoint

/-- The Riemann sphere. -/
abbrev Sph := OnePoint ℂ

/-- The basin of attraction of `∞`. -/
def basin (lam : ℂ) (n m : ℕ) : Set Sph := {z | Tendsto (fun k => (Rhat lam n m)^[k] z) atTop (𝓝 ∞)}

/-- The immediate basin `B`: the component of the basin which contains `∞`. -/
def Bas (lam : ℂ) (n m : ℕ) : Set Sph := connectedComponentIn (basin lam n m) ∞

/-- The component `T` of the basin which contains `0` (the trap door). -/
def Trap (lam : ℂ) (n m : ℕ) : Set Sph := connectedComponentIn (basin lam n m) ((0 : ℂ) : Sph)

/-- The Julia set, as the boundary of the basin of `∞`. (`∞` is superattracting, and the Julia set of a rational map is the
boundary of the basin of every attracting fixed point; Milnor, Corollary 4.12.) -/
def Julia (lam : ℂ) (n m : ℕ) : Set Sph := frontier (basin lam n m)

variable {lam : ℂ} {n m : ℕ}

theorem Rhat_iter_infty (k : ℕ) : (Rhat lam n m)^[k] ∞ = ∞ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, Rhat_infty]

/-- As long as the orbit does not meet `0`, the iterates on the sphere are those of the formula. -/
theorem Rhat_iter_coe (z : ℂ) (k : ℕ) (h : ∀ i < k, (R lam n m)^[i] z ≠ 0) :
    (Rhat lam n m)^[k] (z : Sph) = (((R lam n m)^[k] z : ℂ) : Sph) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih fun i hi => h i (by omega), Rhat_coe (h k (by omega)), iterate_succ_apply']

/-- If the point `z` is periodic for `Rhat`, its orbit does not meet `0`. -/
theorem orbit_ne_zero {z : ℂ} {p : ℕ} (h : (Rhat lam n m)^[p] (z : Sph) = (z : Sph)) :
    ∀ i < p, (R lam n m)^[i] z ≠ 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi h0
    have h1 := Rhat_iter_coe (lam := lam) (n := n) (m := m) z i fun j hj => ih j hj (by omega)
    rw [h0] at h1
    have h2 : (Rhat lam n m)^[i + 1] (z : Sph) = ∞ := by rw [iterate_succ_apply', h1, Rhat_zero]
    have h3 : (Rhat lam n m)^[p] (z : Sph) = ∞ := by
      obtain ⟨d, rfl⟩ : ∃ d, p = d + (i + 1) := ⟨p - (i + 1), by omega⟩
      rw [iterate_add_apply, h2, Rhat_iter_infty]
    rw [h] at h3; exact coe_ne_infty z h3

/-- **A periodic free critical point is superattracting**: it has a neighbourhood which is disjoint from the basin of `∞`. -/
theorem periodic_crit_notMem_closure (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {e : ℂ} (he : e ∈ Crit lam n m) {p : ℕ}
    (hp : 1 ≤ p) (hper : (Rhat lam n m)^[p] (e : Sph) = (e : Sph)) : (e : Sph) ∉ closure (basin lam n m) := by
  have horb := orbit_ne_zero hper
  have hfix : (R lam n m)^[p] e = e := by
    have := Rhat_iter_coe (lam := lam) (n := n) (m := m) e p horb
    rw [hper] at this; exact (coe_injective this).symm
  -- the iterates are differentiable at `e`, with derivative `0` from the first one on
  have hder : ∀ k ≤ p, ∃ d : ℂ, HasDerivAt (R lam n m)^[k] d e ∧ (1 ≤ k → d = 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨1, hasDerivAt_id e, fun h => absurd h (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨d, hd, hd0⟩ := ih (by omega)
      have h1 := (hasDerivAt_R (lam := lam) (n := n) (m := m) (horb k (by omega))).comp e hd
      refine ⟨_, by rw [iterate_succ']; exact h1, fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h2 := (deriv_eq_zero_iff (lam := lam) (n := n) (m := m) hn (crit_ne_zero hlam hn hm he)).2 he
        rw [(hasDerivAt_R (crit_ne_zero hlam hn hm he)).deriv] at h2
        simp only [iterate_zero, id_eq]
        rw [h2, zero_mul]
      · rw [hd0 hk0, mul_zero]
  obtain ⟨d, hd, hd0⟩ := hder p le_rfl
  rw [hd0 hp] at hd
  -- contraction near `e`
  have hcon : ∀ᶠ z in 𝓝 e, ‖(R lam n m)^[p] z - e‖ ≤ 1 / 2 * ‖z - e‖ := by
    have := (hasDerivAt_iff_isLittleO.1 hd).def (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [this] with z hz
    rw [hfix] at hz; simpa using hz
  have hnz : ∀ᶠ z in 𝓝 e, ∀ i < p, (R lam n m)^[i] z ≠ 0 := by
    have : ∀ i ∈ Finset.range p, ∀ᶠ z in 𝓝 e, (R lam n m)^[i] z ≠ 0 := by
      intro i hi
      obtain ⟨d, hd, _⟩ := hder i (Finset.mem_range.1 hi).le
      exact hd.continuousAt.eventually_ne (horb i (Finset.mem_range.1 hi))
    filter_upwards [(Finset.eventually_all _).2 this] with z hz i hi using hz i (Finset.mem_range.2 hi)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcon.and hnz)
  have stay : ∀ z : ℂ, dist z e < ε → ∀ i, dist (((R lam n m)^[p])^[i] z) e < ε ∧
      (Rhat lam n m)^[p * i] (z : Sph) = ((((R lam n m)^[p])^[i] z : ℂ) : Sph) := by
    intro z hz i
    induction i with
    | zero => exact ⟨hz, rfl⟩
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨c1, c2⟩ := hball h1
      rw [iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm] at h1 ⊢
        linarith [norm_nonneg (((R lam n m)^[p])^[i] z - e)]
      · rw [Nat.mul_succ, add_comm, iterate_add_apply, h2, Rhat_iter_coe _ _ c2]
  -- the image of the ball is an open neighbourhood of `e` without points of the basin
  intro hcl
  have hopen : IsOpen ((↑) '' Metric.ball e ε : Set Sph) := isOpen_image_coe.2 Metric.isOpen_ball
  obtain ⟨_, ⟨z, hz, rfl⟩, hzb⟩ := mem_closure_iff.1 hcl _ hopen ⟨e, Metric.mem_ball_self hε, rfl⟩
  have hK : ((↑) '' Metric.closedBall e ε : Set Sph)ᶜ ∈ 𝓝 (∞ : Sph) :=
    (isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds infty_notMem_image_coe
  have hzb' : Tendsto (fun k => (Rhat lam n m)^[k] (z : Sph)) atTop (𝓝 ∞) := hzb
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hzb'.eventually hK)
  apply hk₀ (p * k₀) (Nat.le_mul_of_pos_left _ hp)
  obtain ⟨h1, h2⟩ := stay z hz k₀
  rw [h2]; exact ⟨_, h1.le, rfl⟩

/-- **Lemma 2.8** as in the article: if `Crit ⊆ J`, then `R^k(c) ∉ Crit` for `c ∈ Crit`, `k ≥ 1`. -/
theorem lemma_2_8 (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) (hJ : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m)
    {c c' : ℂ} (hc : c ∈ Crit lam n m) (hc' : c' ∈ Crit lam n m) {k : ℕ} (hk : 1 ≤ k) :
    (Rhat lam n m)^[k] (c : Sph) ≠ (c' : Sph) :=
  no_critical_relations hlam hn hm
    (fun e he _ hj h => periodic_crit_notMem_closure hlam hn hm he hj h (frontier_subset_closure (hJ e he))) hc hc' hk

end Gasket
