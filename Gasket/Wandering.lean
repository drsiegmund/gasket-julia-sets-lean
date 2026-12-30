import Gasket.PeriodicSphere
import Gasket.BoettcherProof
import Gasket.CaratheodoryProof
import Gasket.SchoenfliesProof
import NoWanderingDomains.Dynamics.NoWanderingDomains
import NoWanderingDomains.NormalFamilies.Montel

/-!
# The Fatou set is the basin of `∞`, without assuming Sullivan's theorem

Sullivan's theorem that there are no wandering domains is taken from the library `no-wandering-domains` by Will (Ziang) Li. Together with
`Sectors.no_periodic_comp` it gives Lemma 5.1 for the maps with (G).
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open OnePoint hiding some
open NoWanderingDomains (FatouSet IsNormal IsFatouComponent fcOrbit IsRational degreeOfRational RationalData)

variable {lam : ℂ} {n m : ℕ}

/-! ### `R` as a rational map of the library -/

/-- the data of `R` -/
noncomputable def ratData (lam : ℂ) (n m : ℕ) : RationalData := ⟨X ^ (n + m) + Polynomial.C lam, X ^ m, (monic_X_pow m).ne_zero⟩

theorem ratData_reduced (hlam : lam ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧
    (ratData lam n m).numReduced = (X ^ (n + m) + Polynomial.C lam) * Polynomial.C c ∧ (ratData lam n m).denReduced = X ^ m * Polynomial.C c := by
  have h : IsUnit (gcd (X ^ (n + m) + Polynomial.C lam : ℂ[X]) (X ^ m)) := (gcd_isUnit_iff _ _).2 (coprime_PQ hlam)
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.1 h
  refine ⟨c⁻¹, inv_ne_zero hc.ne_zero, ?_, ?_⟩
  · change (X ^ (n + m) + Polynomial.C lam : ℂ[X]) / gcd (X ^ (n + m) + Polynomial.C lam : ℂ[X]) (X ^ m) = _
    rw [← he, Polynomial.div_C]
  · change (X ^ m : ℂ[X]) / gcd (X ^ (n + m) + Polynomial.C lam : ℂ[X]) (X ^ m) = _
    rw [← he, Polynomial.div_C]

theorem ratData_degrees (hlam : lam ≠ 0) (hn : 1 ≤ n) :
    (ratData lam n m).numReduced.natDegree = n + m ∧ (ratData lam n m).denReduced.natDegree = m := by
  obtain ⟨c, hc, h1, h2⟩ := ratData_reduced (n := n) (m := m) hlam
  rw [h1, h2, natDegree_mul_C hc, natDegree_mul_C hc, natDegree_X_pow_add_C, natDegree_X_pow]
  exact ⟨rfl, rfl⟩

theorem ratData_eq (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) : Rhat lam n m = (ratData lam n m).toSphereMap := by
  obtain ⟨c, hc, h1, h2⟩ := ratData_reduced (n := n) (m := m) hlam
  obtain ⟨h3, h4⟩ := ratData_degrees (n := n) (m := m) hlam hn
  rw [← ratMap_eq hlam hn hm]
  funext x
  induction x using OnePoint.rec with
  | infty =>
    change (∞ : Sph) = if _ then _ else if _ then _ else _
    rw [h3, h4, if_neg (by omega), if_neg (by omega)]
  | coe z =>
    change (if _ then _ else _) = if _ then _ else _
    rw [h1, h2]
    by_cases hz : (X ^ m : ℂ[X]).eval z = 0
    · rw [if_pos hz, if_pos (by rw [eval_mul, hz, zero_mul])]
    · rw [if_neg hz, if_neg (by rw [eval_mul, eval_C]; exact mul_ne_zero hz hc)]
      congr 1
      rw [eval_mul, eval_mul, eval_C, mul_div_mul_right _ _ hc]

theorem Rhat_rational (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsRational (Rhat lam n m) ∧ 2 ≤ degreeOfRational (Rhat lam n m) := by
  have h := ratData_eq hlam (by omega : 1 ≤ n) hm
  refine ⟨⟨_, h⟩, ?_⟩
  rw [NoWanderingDomains.degreeOfRational_eq_of_witness _ _ h, RationalData.degree, (ratData_degrees hlam (by omega)).1]
  exact le_trans (by omega) (le_max_left _ _)

/-! ### The Fatou set of the library and `J` -/

section

variable (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include hlam hn hm

/-- outside the closure of the basin the iterates are normal -/
theorem sub_fatou : (closure (basin lam n m))ᶜ ⊆ FatouSet (Rhat lam n m) := by
  set V : Set ℂ := {z : ℂ | (z : Sph) ∈ (closure (basin lam n m))ᶜ} with hV
  have hVo : IsOpen V := isClosed_closure.isOpen_compl.preimage continuous_coe
  have hfar : ∀ z ∈ V, ∀ k, (Rhat lam n m)^[k] (z : Sph) ∉ nbInf (3 + ‖lam‖) := fun z hz k h =>
    hz (subset_closure ((R_iter_mem_basin k _).1 (nbInf_subset_basin hn h)))
  have hinf : ∀ z ∈ V, ∀ k, (Rhat lam n m)^[k] (z : Sph) ≠ ∞ := fun z hz k h => hfar z hz k (h ▸ infty_mem_nbInf _)
  have hnor : IsNormal (range fun (k : ℕ) (z : ℂ) => low ((Rhat lam n m)^[k] (z : Sph))) V := by
    refine NoWanderingDomains.montel_locallyBounded hVo (fun K hK _ => ⟨3 + ‖lam‖, ?_⟩) ?_
    · rintro _ ⟨k, rfl⟩ z hz
      have h1 := hfar z (hK hz) k
      rw [← coe_low (hinf z (hK hz) k), coe_mem_nbInf, not_lt] at h1
      exact h1
    · rintro _ ⟨k, rfl⟩ z hz
      exact (iter_analytic hlam hn hm k (hinf z hz k)).differentiableAt.differentiableWithinAt
  have hnor' : IsNormal ((fun F : Sph → Sph => F ∘ ((↑) : ℂ → Sph)) '' (range fun k : ℕ => (Rhat lam n m)^[k])) V := by
    intro seq
    choose F hF hFe using fun j => (seq j).2
    choose k hk using hF
    obtain ⟨φ, hφ, g, hg⟩ := hnor fun j => ⟨_, k j, rfl⟩
    refine ⟨φ, hφ, fun z => (g z : Sph), (NoWanderingDomains.tendstoLocallyUniformlyOn_coe hg).congr fun j z hz => ?_⟩
    change ((low ((Rhat lam n m)^[k (φ j)] (z : Sph)) : ℂ) : Sph) = (seq (φ j) : ℂ → Sph) z
    rw [coe_low (hinf z hz _), ← hFe, ← hk]
    rfl
  have h2 := IsNormal.of_comp_isOpenEmbedding (isOpenEmbedding_coe (X := ℂ)) hnor'
  intro x hx
  have hxi : x ≠ ∞ := fun h => hx (h ▸ subset_closure infty_mem_basin)
  refine ⟨((↑) : ℂ → Sph) '' V, (isOpenEmbedding_coe.isOpenMap _ hVo).mem_nhds ⟨low x, ?_, coe_low hxi⟩, h2⟩
  change ((low x : ℂ) : Sph) ∈ (closure (basin lam n m))ᶜ
  rwa [coe_low hxi]

/-- on `J` the iterates are not normal -/
theorem fatou_sub : FatouSet (Rhat lam n m) ⊆ (Julia lam n m)ᶜ := by
  rintro x ⟨U, hU, hN⟩ hxJ
  obtain ⟨φ, hφ, g, hg⟩ := hN fun k => ⟨_, k, rfl⟩
  have hg' := hg.mono (interior_subset (s := U))
  have hx : x ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  have hc : ContinuousOn g (interior U) :=
    hg'.continuousOn (Frequently.of_forall fun k => (iter_cont hlam hn hm (φ k)).continuousOn)
  have h1 : ∀ y ∈ interior U ∩ basin lam n m, g y = ∞ := fun y hy =>
    tendsto_nhds_unique (hg'.tendsto_at hy.1) ((show Tendsto (fun k => (Rhat lam n m)^[k] y) atTop (𝓝 ∞) from hy.2).comp hφ.tendsto_atTop)
  have hgx : g x = ∞ := by
    have hcl : x ∈ closure (interior U ∩ basin lam n m) :=
      isOpen_interior.inter_closure ⟨hx, frontier_subset_closure hxJ⟩
    have h2 : Tendsto g (𝓝[interior U ∩ basin lam n m] x) (𝓝 (g x)) := (hc x hx).mono_left (nhdsWithin_mono _ inter_subset_left)
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (h1 y hy).symm
  have h3 : ∀ k, (Rhat lam n m)^[k] x ∈ Julia lam n m := by
    intro k
    induction k with
    | zero => exact hxJ
    | succ k ih => rw [iterate_succ_apply']; exact (R_mem_Julia hlam hn hm _).2 ih
  have h4 : (∞ : Sph) ∈ Julia lam n m := isClosed_frontier.mem_of_tendsto (hgx ▸ hg'.tendsto_at hx) (Eventually.of_forall fun k => h3 _)
  exact (isOpen_basin hlam hn hm).inter_frontier_eq.subset ⟨infty_mem_basin, h4⟩

/-- outside the basin the components of the two sets agree -/
theorem comp_agree {y : Sph} (hy : y ∉ Julia lam n m) (hyb : y ∉ basin lam n m) :
    connectedComponentIn (FatouSet (Rhat lam n m)) y = connectedComponentIn (Julia lam n m)ᶜ y ∧ y ∈ FatouSet (Rhat lam n m) := by
  have hbo := isOpen_basin (lam := lam) hlam hn hm
  have h1 : connectedComponentIn (Julia lam n m)ᶜ y ⊆ FatouSet (Rhat lam n m) := by
    rcases conn_compl_frontier hbo isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) with h | h
    · exact absurd (h (mem_connectedComponentIn hy)) hyb
    · refine fun z hz => sub_fatou hlam hn hm fun h' => ?_
      exact Set.disjoint_left.1 (h.closure_right (isClosed_frontier.isOpen_compl.connectedComponentIn)) hz h'
  have h2 := h1 (mem_connectedComponentIn hy)
  exact ⟨subset_antisymm (connectedComponentIn_mono y (fatou_sub hlam hn hm))
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy) h1), h2⟩

/-- **No wandering domains**: if `J` has a complementary component outside the basin, then it has a periodic one. -/
theorem exists_periodic {z : Sph} (hz : z ∉ Julia lam n m) (hzb : z ∉ basin lam n m) :
    ∃ W ∈ Comps (Julia lam n m), Disjoint W (basin lam n m) ∧ ∃ p, 0 < p ∧ MapsTo (Rhat lam n m)^[p] W W := by
  obtain ⟨hr, hd⟩ := Rhat_rational hlam hn hm
  have hJ : ∀ k, (Rhat lam n m)^[k] z ∉ Julia lam n m := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih => rw [iterate_succ_apply', R_mem_Julia hlam hn hm]; exact ih
  have hb : ∀ k, (Rhat lam n m)^[k] z ∉ basin lam n m := fun k => by rwa [R_iter_mem_basin]
  have hU : IsFatouComponent (Rhat lam n m) (connectedComponentIn (FatouSet (Rhat lam n m)) z) :=
    ⟨z, (comp_agree hlam hn hm hz hzb).2, rfl⟩
  have horb : ∀ k, fcOrbit (Rhat lam n m) (connectedComponentIn (FatouSet (Rhat lam n m)) z) k =
      connectedComponentIn (Julia lam n m)ᶜ ((Rhat lam n m)^[k] z) := fun k => by
    rw [NoWanderingDomains.fcOrbit_eq_connectedComponentIn k hr (by omega) hU (mem_connectedComponentIn (comp_agree hlam hn hm hz hzb).2)]
    exact (comp_agree hlam hn hm (hJ k) (hb k)).1
  obtain ⟨i, j, hij, he⟩ := NoWanderingDomains.fatouComponent_isEventuallyPeriodic hr hd hU
  rw [horb, horb] at he
  refine ⟨_, ⟨_, hJ i, rfl⟩, ?_, j - i, by omega, ?_⟩
  · rcases conn_compl_frontier (isOpen_basin hlam hn hm) isPreconnected_connectedComponentIn
      (connectedComponentIn_subset (Julia lam n m)ᶜ ((Rhat lam n m)^[i] z)) with h | h
    · exact absurd (h (mem_connectedComponentIn (hJ i))) (hb i)
    · exact h
  · intro x hx
    rw [he]
    have h1 : (Rhat lam n m)^[j - i] ((Rhat lam n m)^[i] z) = (Rhat lam n m)^[j] z := by
      rw [← iterate_add_apply]; congr 2; omega
    have hJk : ∀ k y, y ∉ Julia lam n m → (Rhat lam n m)^[k] y ∉ Julia lam n m := by
      intro k y hy
      induction k with
      | zero => exact hy
      | succ k ih => rw [iterate_succ_apply', R_mem_Julia hlam hn hm]; exact ih
    refine (isPreconnected_connectedComponentIn.image _ (iter_cont hlam hn hm (j - i)).continuousOn).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (hJ i), h1⟩ ?_ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hJk _ _ (connectedComponentIn_subset _ _ hy)

end

/-- **Lemma 5.1**, first part, for maps with (G): the Fatou set is the basin of `∞`. Sullivan's theorem is not assumed. -/
theorem Sectors.basin_compl_full [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
    (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) : basin lam n m = (Julia lam n m)ᶜ := by
  refine subset_antisymm (fun x hx => basin_J hx hlam hn hm) fun x hx => ?_
  by_contra hxb
  obtain ⟨W, hW, hWb, p, hp, hmap⟩ := exists_periodic hlam hn hm hx hxb
  exact T.no_periodic_comp D hlam hn hm hS hG hW hWb hp hmap

/-- `SullivanG` holds -/
theorem sullivanG : SullivanG := by
  intro lam n m hlam hn hm h
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨Φ, D⟩ := exists_discCoord boettcher caratheodory hlam hn hm h.crit h.lc
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm schoenflies h.crit
  exact T.basin_compl_full D hlam hn hm schoenflies h.crit

end Gasket
