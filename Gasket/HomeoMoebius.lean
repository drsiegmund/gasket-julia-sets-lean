import Gasket.SymmMain

/-!
# Homeomorphisms between the Julia sets of two MS maps

Theorem F(b), Lemma 7.3 and Corollary 7.6 together: apart from the case `n = m`, `κ = 1/2`, every homeomorphism between the Julia sets of two
MS maps with the same exponents is the restriction of a Möbius or an anti-Möbius transformation.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open OnePoint hiding some

variable {lam mu : ℂ} {n m : ℕ}

/-- complex conjugation of the sphere -/
noncomputable def cj : Sph → Sph := refl 1 norm_one

theorem cj_coe (z : ℂ) : cj z = ((conj z : ℂ) : Sph) := by simp [cj]
theorem cj_infty : cj ∞ = ∞ := rfl
theorem cj_cj (x : Sph) : cj (cj x) = x := refl_refl 1 norm_one x

theorem rot_rot (u v : ℂ) (x : Sph) : rot u (rot v x) = rot (u * v) x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => simp [mul_assoc]

theorem cj_rot (u : ℂ) (x : Sph) : cj (rot u x) = rot (conj u) (cj x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rw [rot_coe, cj_coe, cj_coe, rot_coe, map_mul]

theorem cj_rcp (x : Sph) : cj (rcp x) = rcp (cj x) := by
  induction x using OnePoint.rec with
  | infty => rw [rcp_infty, cj_coe, map_zero, cj_infty, rcp_infty]
  | coe z =>
    by_cases hz : z = 0
    · subst hz; rw [rcp_zero, cj_infty, cj_coe, map_zero, rcp_zero]
    · rw [rcp_coe hz, cj_coe, cj_coe, rcp_coe (by simpa using hz), map_inv₀]

theorem rcp_rot {u : ℂ} (hu : u ≠ 0) (x : Sph) : rcp (rot u x) = rot u⁻¹ (rcp x) := by
  induction x using OnePoint.rec with
  | infty => rw [rot_infty, rcp_infty, rot_coe, mul_zero]
  | coe z => rw [rot_coe, rcp_mul hu]

/-- `z ↦ uz`, `z ↦ u z̄`, `z ↦ u / z` or `z ↦ u / z̄`, with `u ≠ 0`; the first and the third are Möbius, the others anti-Möbius transformations. -/
def MoebiusType (F : Sph → Sph) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ ((∀ x, F x = rot u x) ∨ (∀ x, F x = rot u (cj x)) ∨ (∀ x, F x = rot u (rcp x)) ∨ ∀ x, F x = rot u (rcp (cj x)))

theorem MoebiusType.rot {F : Sph → Sph} (h : MoebiusType F) {v : ℂ} (hv : v ≠ 0) : MoebiusType fun x => rot v (F x) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨v * u, mul_ne_zero hv hu, ?_⟩
  rcases h with h | h | h | h
  · exact Or.inl fun x => by beta_reduce; rw [h, rot_rot]
  · exact Or.inr (Or.inl fun x => by beta_reduce; rw [h, rot_rot])
  · exact Or.inr (Or.inr (Or.inl fun x => by beta_reduce; rw [h, rot_rot]))
  · exact Or.inr (Or.inr (Or.inr fun x => by beta_reduce; rw [h, rot_rot]))

theorem MoebiusType.cj {F : Sph → Sph} (h : MoebiusType F) : MoebiusType fun x => cj (F x) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨conj u, by simpa using hu, ?_⟩
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl fun x => by beta_reduce; rw [h, cj_rot])
  · exact Or.inl fun x => by beta_reduce; rw [h, cj_rot, cj_cj]
  · exact Or.inr (Or.inr (Or.inr fun x => by beta_reduce; rw [h, cj_rot, cj_rcp]))
  · exact Or.inr (Or.inr (Or.inl fun x => by beta_reduce; rw [h, cj_rot, cj_rcp, cj_cj]))

/-- **Lemma 7.3(a)**, with the rotation: `S(J(R_λ)) = J(R_μ)` for `S(z) = uz`, `u^{n+m} = μ/λ` -/
theorem julia_rotH (hlam : lam ≠ 0) (hn : 2 ≤ n) (h : mu ^ (n - 1) = lam ^ (n - 1)) :
    ∃ (u : ℂ) (hu : u ≠ 0), ‖u‖ = 1 ∧ rotH u hu '' Julia lam n m = Julia mu n m := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (mu / lam) (show 0 < n + m by omega)
  have hu1 : u ^ ((n + m) * (n - 1)) = 1 := by rw [pow_mul, hu, div_pow, h, div_self (pow_ne_zero _ hlam)]
  have e : lam * u ^ (n + m) = mu := by rw [hu, mul_div_cancel₀ _ hlam]
  refine ⟨u, unit_ne hn hu1, unit_u hn hu1, ?_⟩
  have h1 : rotH u (unit_ne hn hu1) '' basin lam n m = basin mu n m := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [rotH_apply, ← e]; exact (basin_turn hn hu1 x).2 hx
    · intro hy
      refine ⟨(rotH u (unit_ne hn hu1)).symm y, ?_, Homeomorph.apply_symm_apply _ y⟩
      rw [← basin_turn hn hu1, e, ← rotH_apply u (unit_ne hn hu1), Homeomorph.apply_symm_apply]; exact hy
  rw [Julia, Julia, Homeomorph.image_frontier, h1]

/-- **Lemma 7.3(c)**: complex conjugation carries `J(R_λ)` to `J(R_λ̄)` -/
theorem julia_cj : refl 1 norm_one '' Julia lam n m = Julia (conj lam) n m := by
  exact julia_homeo_of _ fun k x ρ => by rw [Rhat_mirror, refl_mem_nbInf]

section
variable (hT : ThurstonMS) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hB : Boettcher)
include hT hS hM hNI hB

/-- Corollary 7.6 for MS maps, without the list: apart from `n = m`, `κ = 1/2`, every homeomorphism of `J` onto itself is the restriction of a
Möbius or an anti-Möbius transformation. -/
theorem self_homeo_moebius (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    (hex : n ≠ m ∨ ¬ IsKap lam n m ((1 / 2 : ℝ) : UnitAddCircle)) (q : Julia lam n m ≃ₜ Julia lam n m) :
    ∃ F, MoebiusType F ∧ ∀ x, (q x : Sph) = F x := by
  obtain ⟨Φ, D⟩ := exists_discCoord_ms hB hM hNI hlam hn hm h.crit h.fin
  have hG : HypG lam n m := ⟨h.crit, D.locallyConnected⟩
  have hne : ∀ {u : ℂ}, u ^ (n + m) = 1 → u ≠ 0 := by
    rintro _ hu rfl; rw [zero_pow (by omega)] at hu; exact zero_ne_one hu
  obtain ⟨k, hk⟩ := exists_kap hB hM hNI hlam hn hm h
  by_cases hk2 : k = ((1 / 2 : ℝ) : UnitAddCircle)
  · subst hk2
    rcases (corollary_7_6_half hT hS hM hNI hB hlam hn hm hG hk.isKappa (hex.resolve_right (not_not.2 hk))).1 q with ⟨u, hu, hq⟩ | ⟨u, hu, -, hq⟩
    · exact ⟨_, ⟨u, hne hu, Or.inl fun _ => rfl⟩, hq⟩
    · refine ⟨_, ⟨u, norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero), Or.inr (Or.inl fun _ => rfl)⟩, fun x => ?_⟩
      rw [hq]
      generalize (x : Sph) = y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z => rw [refl_coe, cj_coe, rot_coe]
  · rcases (corollary_7_6_generic hS hlam hn hm hG hk.isKappa hk2).1 q with ⟨u, hu, hq⟩ | ⟨-, hq⟩
    · exact ⟨_, ⟨u, hne hu, Or.inl fun _ => rfl⟩, hq⟩
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq lam (show 0 < n by omega)
      have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ha; exact hlam ha.symm
      obtain ⟨u, hu, hq⟩ := hq a ha
      exact ⟨_, ⟨u * a, mul_ne_zero (hne hu) ha0, Or.inr (Or.inr (Or.inl fun _ => rfl))⟩, fun x => by rw [hq, rot_rot]⟩

/-- **Homeomorphisms between the Julia sets of two MS maps** with the same exponents, `n ≠ m` or `κ(λ) ≠ 1/2`: each is the restriction of a Möbius or an
anti-Möbius transformation, of the form `uz`, `u z̄`, `u/z` or `u/z̄`. -/
theorem homeo_moebius (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m)
    (hex : n ≠ m ∨ ¬ IsKap lam n m ((1 / 2 : ℝ) : UnitAddCircle)) (f : Julia lam n m ≃ₜ Julia mu n m) :
    ∃ F, MoebiusType F ∧ ∀ x, (f x : Sph) = F x := by
  have key : ∀ S : Sph ≃ₜ Sph, S '' Julia lam n m = Julia mu n m → (∀ G, MoebiusType G → MoebiusType fun x => S (G x)) →
      ∃ F, MoebiusType F ∧ ∀ x, (f x : Sph) = F x := by
    intro S hSJ hcomp
    let s : Julia lam n m ≃ₜ Julia mu n m := (S.image _).trans (Homeomorph.setCongr hSJ)
    obtain ⟨G, hG, hq⟩ := self_homeo_moebius hT hS hM hNI hB hlam hn hm h hex (f.trans s.symm)
    refine ⟨_, hcomp G hG, fun x => ?_⟩
    rw [← hq x]
    exact congrArg Subtype.val (s.apply_symm_apply (f x)).symm
  rcases (theoremF_b hT hS hM hNI hB hlam hmu hn hm h h').1 ⟨f⟩ with e | e
  · obtain ⟨u, hu, -, hJ⟩ := julia_rotH (m := m) hlam hn e
    exact key _ hJ fun G hG => by simpa only [rotH_apply] using hG.rot hu
  · obtain ⟨u, hu, -, hJ⟩ := julia_rotH (m := m) (lam := conj lam) (by simpa using hlam) hn e
    refine key ((refl 1 norm_one).trans (rotH u hu)) (by rw [← hJ, ← julia_cj, ← image_comp]; rfl) fun G hG => ?_
    simpa only [Homeomorph.trans_apply, rotH_apply, cj] using hG.cj.rot hu

end

end Gasket

