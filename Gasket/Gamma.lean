import Gasket.Rays

/-!
# Theorem A(a) for `γ`, from the disc coordinate and the Schoenflies theorem
-/

namespace Gasket

open Complex Function Set Filter Topology
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-- the complex number behind a point of the sphere (`0` for `∞`) -/
noncomputable def low (x : Sph) : ℂ := x.elim 0 id

@[simp] theorem low_coe (z : ℂ) : low (z : Sph) = z := rfl
theorem coe_low {x : Sph} (h : x ≠ ∞) : ((low x : ℂ) : Sph) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem low_continuousOn {X : Type*} [TopologicalSpace X] {f : X → Sph} {s : Set X} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, f x ≠ ∞) : ContinuousOn (fun x => low (f x)) s := by
  rw [isOpenEmbedding_coe.isInducing.continuousOn_iff]
  exact hf.congr fun x hx => coe_low (h x hx)

theorem infty_notMem_frontier (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : ∞ ∉ frontier (Bas lam n m) := fun h =>
  frontier_component_disjoint (isOpen_basin hlam hn hm) _ h infty_mem_basin

theorem zero_notMem_frontier (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : ((0 : ℂ) : Sph) ∉ frontier (Bas lam n m) := fun h =>
  frontier_component_disjoint (isOpen_basin hlam hn hm) _ h zero_mem_basin

/-- the landing point of the external ray of angle `θ` -/
noncomputable def gam (Φ : ℂ → Sph) (θ : UnitAddCircle) : ℂ := low (Φ (ee (-θ)))

namespace DiscCoord

variable {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include D hlam hn hm

theorem coe_gam (θ : UnitAddCircle) : (gam Φ θ : Sph) = Φ (ee (-θ)) :=
  coe_low fun h => infty_notMem_frontier hlam hn hm (h ▸ D.mem_fr (ee_norm (-θ)))

theorem range_gam : range (fun θ => (gam Φ θ : Sph)) = frontier (Bas lam n m) := by
  rw [← D.bdry]; ext x; constructor
  · rintro ⟨θ, rfl⟩; exact ⟨_, mem_s.2 (ee_norm (-θ)), (D.coe_gam hlam hn hm θ).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := ee_surj (mem_s.1 hz)
    exact ⟨-θ, by change (gam Φ (-θ) : Sph) = _; rw [D.coe_gam hlam hn hm, neg_neg]⟩

theorem gam_ne (θ : UnitAddCircle) : gam Φ θ ≠ 0 := fun h => by
  refine zero_notMem_frontier hlam hn hm (lam := lam) (n := n) (m := m) ?_
  rw [← h, ← D.range_gam hlam hn hm]; exact ⟨θ, rfl⟩

theorem gam_cont : Continuous (gam Φ) := by
  rw [← continuousOn_univ]
  refine low_continuousOn (D.cont.comp (ee_cont.comp continuous_neg).continuousOn fun θ _ => mem_cb.2 (ee_norm (-θ)).le)
    fun θ _ h => infty_notMem_frontier hlam hn hm (lam := lam) (n := n) (m := m) ?_
  rw [← h]; exact D.mem_fr (ee_norm (-θ))

theorem R_gam (θ : UnitAddCircle) : R lam n m (gam Φ θ) = gam Φ (n • θ) := by
  apply coe_injective
  rw [← Rhat_coe (D.gam_ne hlam hn hm θ), D.coe_gam hlam hn hm, D.coe_gam hlam hn hm, D.conj _ (mem_cb.2 (ee_norm _).le),
    ← ee_nsmul, smul_neg]

theorem rot_gam (θ : UnitAddCircle) :
    gam Φ (θ + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) * gam Φ θ := by
  apply coe_injective
  rw [← rot_coe, D.coe_gam hlam hn hm, D.coe_gam hlam hn hm, ← D.rot _ (mem_cb.2 (ee_norm _).le), neg_add, ee_add,
    ee_neg ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle), ee_one_div, mul_comm]

theorem gam_unlinked (hS : Schoenflies) : Unlinked (gam Φ) := by
  intro a b a' b' h1 h2 h3
  refine D.not_linked hS hlam hn hm ?_ ?_ fun h => h3 (coe_injective ?_)
  · rw [← D.coe_gam hlam hn hm, h1, D.coe_gam hlam hn hm]
  · rw [← D.coe_gam hlam hn hm, h2, D.coe_gam hlam hn hm]
  · rw [D.coe_gam hlam hn hm, D.coe_gam hlam hn hm, h]

/-- **Theorem A(a)** for `γ` -/
theorem gam_inj (hS : Schoenflies) : Injective (gam Φ) :=
  injective_of_close hn (by omega : n + 1 ≤ n + m) (fun a b h => by rw [← D.R_gam hlam hn hm, h, D.R_gam hlam hn hm])
    fun _ _ h => coland_close (by omega) (omega_prim (by omega)) (D.gam_ne hlam hn hm) (D.rot_gam hlam hn hm)
      (D.gam_unlinked hlam hn hm hS) h

/-- `Φ` is injective on the closed disc (Theorem A(b)) -/
theorem inj_closed (hS : Schoenflies) : InjOn Φ (Metric.closedBall 0 1) := by
  have hdis : ∀ {y}, y ∈ frontier (Bas lam n m) → y ∉ Bas lam n m := fun hy h => by
    rw [(isOpen_Bas hlam hn hm).frontier_eq] at hy; exact hy.2 h
  intro z hz w hw h
  rw [mem_cb] at hz hw
  rcases hz.lt_or_eq with h1 | h1 <;> rcases hw.lt_or_eq with h2 | h2
  · exact D.inj (mem_b.2 h1) (mem_b.2 h2) h
  · exact absurd (h ▸ D.mem_Bas h1) (hdis (D.mem_fr h2))
  · exact absurd (h ▸ D.mem_Bas h2) (hdis (D.mem_fr h1))
  · obtain ⟨a, rfl⟩ := ee_surj h1
    obtain ⟨b, rfl⟩ := ee_surj h2
    have := D.gam_inj hlam hn hm hS (a₁ := -a) (a₂ := -b) (by
      apply coe_injective; rw [D.coe_gam hlam hn hm, D.coe_gam hlam hn hm, neg_neg, neg_neg, h])
    rw [neg_injective this]

/-- The complement of `B` is a closed disc; the parametrisation can be chosen with `κ(e(θ)) = γ(θ)`. -/
theorem disc_param (hS : Schoenflies) : ∃ κ : ℂ → ℂ, ContinuousOn κ (Metric.closedBall 0 1) ∧
    InjOn κ (Metric.closedBall 0 1) ∧ (fun z => (κ z : Sph)) '' Metric.closedBall 0 1 = (Bas lam n m)ᶜ ∧
    (∀ θ, κ (ee θ) = gam Φ θ) ∧ ∃ k' : Sph → ℂ, ContinuousOn k' (Bas lam n m)ᶜ ∧ MapsTo k' (Bas lam n m)ᶜ (Metric.closedBall 0 1) ∧
      (∀ x ∈ (Bas lam n m)ᶜ, (κ (k' x) : Sph) = x) ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, k' (κ z) = z := by
  let hc := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  let f : Circle → Sph := fun z => (gam Φ (hc.symm z) : Sph)
  have hr : range f = frontier (Bas lam n m) := by
    rw [← D.range_gam hlam hn hm]; exact hc.symm.surjective.range_comp (fun θ => (gam Φ θ : Sph))
  obtain ⟨H, hH, hB⟩ := straighten hS (f := f) (continuous_coe.comp ((D.gam_cont hlam hn hm).comp hc.symm.continuous))
    (coe_injective.comp ((D.gam_inj hlam hn hm hS).comp hc.symm.injective)) (isOpen_Bas hlam hn hm)
    isPreconnected_connectedComponentIn ⟨∞, mem_connectedComponentIn infty_mem_basin⟩ hr.symm
  have hoff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H.symm (z : Sph) ∉ Bas lam n m := by
    intro z hz h
    rw [hB, mem_preimage, H.apply_symm_apply, coe_mem_nbInf] at h
    rw [mem_cb] at hz; linarith
  have hinf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H.symm (z : Sph) ≠ ∞ := fun z hz h =>
    hoff z hz (h ▸ mem_connectedComponentIn infty_mem_basin)
  refine ⟨fun z => low (H.symm (z : Sph)), low_continuousOn (H.symm.continuous.comp continuous_coe).continuousOn hinf, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw h
    have h1 := congrArg ((↑) : ℂ → Sph) h
    simp only [coe_low (hinf z hz), coe_low (hinf w hw)] at h1
    exact coe_injective (H.symm.injective h1)
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [coe_low (hinf z hz)]; exact hoff z hz
    · intro hx
      have hx' : H x ∉ nbInf 1 := fun h => hx (hB ▸ h)
      have h1 : H x ≠ ∞ := fun h => hx' (h ▸ infty_mem_nbInf 1)
      have h2 : low (H x) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_cb]; rw [← coe_low h1, coe_mem_nbInf, not_lt] at hx'; exact hx'
      refine ⟨low (H x), h2, ?_⟩
      simp only [coe_low (hinf _ h2)]
      rw [coe_low h1, H.symm_apply_apply]
  · intro θ
    apply coe_injective
    have h1 : H (gam Φ θ : Sph) = (ee θ : Sph) := by
      have := hH (hc θ)
      simp only [f, Homeomorph.symm_apply_apply] at this
      rw [this, ee, AddCircle.homeomorphCircle_apply]
    simp only [coe_low (hinf (ee θ) (mem_cb.2 (ee_norm θ).le))]
    rw [← h1, H.symm_apply_apply]
  · have h1 : ∀ x ∈ (Bas lam n m)ᶜ, H x ≠ ∞ ∧ low (H x) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro x hx
      have hx' : H x ∉ nbInf 1 := fun h => hx (hB ▸ h)
      have h1 : H x ≠ ∞ := fun h => hx' (h ▸ infty_mem_nbInf 1)
      exact ⟨h1, by rw [mem_cb]; rw [← coe_low h1, coe_mem_nbInf, not_lt] at hx'; exact hx'⟩
    refine ⟨fun x => low (H x), low_continuousOn H.continuous.continuousOn fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2,
      fun x hx => ?_, fun z hz => ?_⟩
    · simp only [coe_low (hinf _ (h1 x hx).2)]
      rw [coe_low (h1 x hx).1, H.symm_apply_apply]
    · simp only [coe_low (hinf z hz), H.apply_symm_apply, low_coe]

end DiscCoord

end Gasket
