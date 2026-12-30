import Gasket.Coord
import Gasket.Textbook
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Schoenflies.JordanSchoenflies

/-!
# The Schoenflies theorem on the sphere

The relative Jordan–Schoenflies theorem in the plane is taken from the library `schoenflies-lean` by Álvaro Begué (Apache 2.0), which
proves it from Mathlib. Here it is moved to the Riemann sphere, in the form used in this project: a point off the curve is sent to `∞`.
-/

namespace Gasket

open Complex Function Set Filter Topology
open OnePoint hiding some

/-- The translation by `-a` on the sphere. -/
noncomputable def transl (a : ℂ) : Sph ≃ₜ Sph := (Homeomorph.subRight a).onePointCongr

theorem transl_self (a : ℂ) : transl a (a : Sph) = ((0 : ℂ) : Sph) := by
  change ((a - a : ℂ) : Sph) = _
  rw [sub_self]

/-- A homeomorphism of the sphere that sends `x` to `∞`. -/
theorem exists_to_infty (x : Sph) : ∃ M : Sph ≃ₜ Sph, M x = ∞ := by
  induction x using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe a => exact ⟨(transl a).trans rcp, by rw [Homeomorph.trans_apply, transl_self, rcp_zero]⟩

/-- A Jordan curve does not fill the sphere. -/
theorem circle_not_surj (f : Circle → Sph) (hf : Continuous f) (hi : Injective f) : ∃ x, x ∉ range f := by
  by_contra hcon
  push Not at hcon
  have hs : Surjective f := hcon
  set h : Circle ≃ₜ Sph := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩) with hh
  set z₀ : Circle := h.symm ∞ with hz₀
  set g : ℂ → ℝ := fun w => ((h.symm (w : Sph) / z₀ : Circle) : ℂ).im with hg
  have hgc : Continuous g :=
    Complex.continuous_im.comp (continuous_subtype_val.comp ((h.symm.continuous.comp continuous_coe).div_const z₀))
  have hsym : ∀ u : Circle, u ≠ 1 → ∃ w : ℂ, h.symm (w : Sph) = u * z₀ := by
    intro u hu
    have h1 : h (u * z₀) ≠ ∞ := fun e => by
      have h2 : u * z₀ = z₀ := by
        rw [hz₀]
        nth_rewrite 2 [← e]
        rw [h.symm_apply_apply]
      exact hu (mul_eq_right.1 h2)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
    exact ⟨w, by rw [hw, h.symm_apply_apply]⟩
  have hne1 : ∀ {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1), z ≠ 1 → (⟨z, hz⟩ : Circle) ≠ 1 := fun hz hz1 e =>
    hz1 (congrArg (fun u : Circle => (u : ℂ)) e)
  have hm1 : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hmI : I ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hmI' : -I ∈ Metric.sphere (0 : ℂ) 1 := by simp
  obtain ⟨p, hp⟩ := hsym ⟨-1, hm1⟩ (hne1 hm1 (by norm_num))
  obtain ⟨q, hq⟩ := hsym ⟨I, hmI⟩ (hne1 hmI fun e => by simpa using congrArg Complex.im e)
  obtain ⟨q', hq'⟩ := hsym ⟨-I, hmI'⟩ (hne1 hmI' fun e => by simpa using congrArg Complex.im e)
  have hcan : ∀ u : Circle, u * z₀ / z₀ = u := fun u => by rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
  have hgv : ∀ (u : Circle) (w : ℂ), h.symm (w : Sph) = u * z₀ → g w = (u : ℂ).im := fun u w e => by
    change ((h.symm (w : Sph) / z₀ : Circle) : ℂ).im = _
    rw [e, hcan]
  have hgq : g q = 1 := by
    rw [hgv _ _ hq]; exact I_im
  have hgq' : g q' = -1 := by
    rw [hgv _ _ hq']
    change (-I).im = -1
    simp
  have hgp : g p = 0 := by
    rw [hgv _ _ hp]
    change (-1 : ℂ).im = 0
    simp
  have hg0 : ∀ w ∈ ({p}ᶜ : Set ℂ), g w ≠ 0 := by
    intro w hw h0
    set u : Circle := h.symm (w : Sph) / z₀ with hu
    have h1 : (u : ℂ).im = 0 := h0
    have h2 : (u : ℂ).re * (u : ℂ).re = 1 := by
      have := Circle.normSq_coe u
      rw [Complex.normSq_apply, h1] at this
      linarith
    have h3 : h.symm (w : Sph) = u * z₀ := by rw [hu, div_mul_cancel]
    rcases mul_self_eq_one_iff.1 h2 with h4 | h4
    · have h5 : u = 1 := Circle.ext (Complex.ext (by simpa using h4) (by simpa using h1))
      rw [h5, one_mul, hz₀] at h3
      exact OnePoint.coe_ne_infty w (h.symm.injective h3)
    · have h5 : u = ⟨-1, hm1⟩ := Circle.ext (Complex.ext (by simpa using h4) (by simpa using h1))
      rw [h5, ← hp] at h3
      exact hw (OnePoint.coe_injective (h.symm.injective h3))
  have hq0 : q ∈ ({p}ᶜ : Set ℂ) := fun e => by
    rw [mem_singleton_iff] at e
    rw [e, hgp] at hgq
    norm_num at hgq
  have hq0' : q' ∈ ({p}ᶜ : Set ℂ) := fun e => by
    rw [mem_singleton_iff] at e
    rw [e, hgp] at hgq'
    norm_num at hgq'
  have h1 := (isConnected_compl_singleton_of_one_lt_rank (by simp) p).isPreconnected.lt_of_ne hgc.continuousOn hg0
    ⟨q, hq0, by rw [hgq]; exact one_pos⟩ hq0'
  rw [hgq'] at h1
  norm_num at h1

/-- An injective continuous image of the circle in the plane is a Jordan curve in the sense of the library. -/
theorem isJordanCurve_range {φ : Circle → _root_.Schoenflies.Plane} (hφ : Continuous φ) (hi : Injective φ) :
    _root_.Schoenflies.IsJordanCurve (range φ) := by
  have hπ := Real.pi_pos
  refine ⟨fun t => φ (Circle.exp (2 * Real.pi * t)), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hφ.comp (Circle.exp.continuous.comp (by fun_prop))).continuousOn
  · change φ _ = φ _
    congr 1
    exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  · intro s hs t ht e
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hi e)
    have h1 : s = t + k := by
      have : 2 * Real.pi * (s - (t + k)) = 0 := by linear_combination hk
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have h2 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h3 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
    have h4 : k = 0 := by
      have h5 : k < 1 := by exact_mod_cast h2
      have h6 : -1 < k := by exact_mod_cast h3
      omega
    rw [h1, h4, Int.cast_zero, add_zero]
  · ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact mem_range_self _
    · rintro ⟨z, rfl⟩
      refine ⟨Int.fract (arg z / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      change φ _ = φ _
      congr 1
      rw [← Circle.exp_arg z]
      refine Circle.exp_eq_exp.2 ⟨-⌊arg z / (2 * Real.pi)⌋, ?_⟩
      rw [← Int.self_sub_floor, Circle.exp_arg]
      push_cast
      field_simp
      ring

/-- **The Schoenflies theorem** on the sphere. -/
theorem schoenflies : Schoenflies := by
  intro f hf hi
  obtain ⟨x, hx⟩ := circle_not_surj f hf hi
  obtain ⟨M, hM⟩ := exists_to_infty x
  have h1 : ∀ z, ∃ w : ℂ, (w : Sph) = M (f z) := fun z =>
    OnePoint.ne_infty_iff_exists.1 fun e => hx ⟨z, M.injective (e.trans hM.symm)⟩
  choose f₀ hf₀ using h1
  have hf₀c : Continuous f₀ := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    exact (M.continuous.comp hf).congr fun z => (hf₀ z).symm
  have hf₀i : Injective f₀ := fun z z' e => hi (M.injective (by rw [← hf₀, ← hf₀, e]))
  let P : ℂ ≃ₜ _root_.Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hφ : Continuous (P ∘ f₀) := P.continuous.comp hf₀c
  have hφi : Injective (P ∘ f₀) := P.injective.comp hf₀i
  have hψ : Continuous fun z : Circle => P (z : ℂ) := P.continuous.comp continuous_subtype_val
  have hψi : Injective fun z : Circle => P (z : ℂ) := fun z z' e => Circle.ext (P.injective e)
  let e : range (P ∘ f₀) ≃ₜ range (fun z : Circle => P (z : ℂ)) :=
    (hφ.isClosedEmbedding hφi).isEmbedding.toHomeomorph.symm.trans (hψ.isClosedEmbedding hψi).isEmbedding.toHomeomorph
  obtain ⟨F, hF⟩ := _root_.Schoenflies.jordan_schoenflies_of_homeomorph (isJordanCurve_range hφ hφi) (isJordanCurve_range hψ hψi) e
  refine ⟨M.trans ((P.trans F).trans P.symm).onePointCongr, fun z => ?_⟩
  have h2 : F (P (f₀ z)) = P (z : ℂ) := by
    have h3 := hF ⟨P (f₀ z), z, rfl⟩
    rw [h3]
    have h4 : (hφ.isClosedEmbedding hφi).isEmbedding.toHomeomorph.symm ⟨P (f₀ z), z, rfl⟩ = z := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    change ((hψ.isClosedEmbedding hψi).isEmbedding.toHomeomorph
      ((hφ.isClosedEmbedding hφi).isEmbedding.toHomeomorph.symm ⟨P (f₀ z), z, rfl⟩) : _root_.Schoenflies.Plane) = _
    rw [h4]
    rfl
  rw [Homeomorph.trans_apply, ← hf₀]
  change ((P.symm (F (P (f₀ z))) : ℂ) : Sph) = _
  rw [h2, P.symm_apply_apply]

end Gasket
