import Gasket.Symm
import Gasket.Rigidity

/-!
# Corollary 7.6: the homeomorphisms of the Julia set
-/

open Function Set Topology Complex OnePoint Filter
open scoped ComplexConjugate

namespace Gasket

open GasketSystem

variable {lam : ℂ} {n m : ℕ}

/-! ### The symmetries -/

/-- a homeomorphism of the sphere which maps `J` onto itself, restricted to `J` -/
theorem exists_restr {J : Set Sph} (F : Sph ≃ₜ Sph) (h : F '' J = J) : ∃ q : J ≃ₜ J, ∀ x, (q x : Sph) = F x :=
  ⟨(F.image J).trans (Homeomorph.setCongr h), fun _ => rfl⟩

theorem rot_sym (hn : 2 ≤ n) {u : ℂ} (hu : u ^ (n + m) = 1) : ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = rot u x := by
  have hu' : u ^ ((n + m) * (n - 1)) = 1 := by rw [pow_mul, hu, one_pow]
  obtain ⟨q, hq⟩ := exists_restr (J := Julia lam n m) (rotH u (unit_ne hn hu')) (by
    have := julia_homeo_of (lam := lam) (mu := lam * u ^ (n + m)) (n := n) (m := m) (rotH u (unit_ne hn hu')) fun k x ρ => by
      rw [rotH_apply, Rhat_turn hn hu', rot_mem_nbInf (by rw [norm_pow, unit_u hn hu', one_pow])]
    rwa [hu, mul_one] at this)
  exact ⟨q, fun x => by rw [hq, rotH_apply]⟩

/-- the reflection `z ↦ u z̄`, for `u^N = λ/λ̄` -/
theorem refl_sym (hn : 2 ≤ n) (hc : conj lam ^ (n - 1) = lam ^ (n - 1)) (hlam : lam ≠ 0) {u : ℂ} (hu : u ^ (n + m) * conj lam = lam) :
    ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = rot u (refl 1 norm_one x) := by
  have hl : conj lam ≠ 0 := by simpa using hlam
  have hu' : u ^ ((n + m) * (n - 1)) = 1 := by
    rw [pow_mul, eq_div_of_mul_eq hl hu, div_pow, hc, div_self (pow_ne_zero _ hlam)]
  obtain ⟨q, hq⟩ := exists_restr (J := Julia lam n m) ((refl 1 norm_one).trans (rotH u (unit_ne hn hu'))) (by
    refine julia_homeo_of _ fun k x ρ => ?_
    have h1 := Rhat_turn (lam := conj lam) (m := m) hn hu' k (refl 1 norm_one x)
    rw [mul_comm, hu] at h1
    rw [Homeomorph.trans_apply, rotH_apply, h1, rot_mem_nbInf (by rw [norm_pow, unit_u hn hu', one_pow]), Rhat_mirror, refl_mem_nbInf])
  exact ⟨q, fun x => by rw [hq, Homeomorph.trans_apply, rotH_apply]⟩

/-- the map `z ↦ u a / z`, for `n = m`, `a^n = λ`, `u^{2n} = 1`; for `u = 1` it is the involution `H` -/
theorem inv_sym (hlam : lam ≠ 0) (hn : 2 ≤ n) {a u : ℂ} (ha : a ^ n = lam) (hu : u ^ (n + n) = 1) :
    ∃ q : Julia lam n n ≃ₜ Julia lam n n, ∀ x, (q x : Sph) = rot u (rot a (rcp x)) := by
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ha; exact hlam ha.symm
  have hR : ∀ x, Rhat lam n n (rot a (rcp x)) = Rhat lam n n x := by
    intro x
    induction x using OnePoint.rec with
    | infty => rw [rcp_infty, rot_coe, mul_zero, Rhat_zero, Rhat_infty]
    | coe z =>
      by_cases hz : z = 0
      · subst hz; rw [rcp_zero, rot_infty, Rhat_infty, Rhat_zero]
      · rw [rcp_coe hz, rot_coe, Rhat_coe (mul_ne_zero ha0 (inv_ne_zero hz)), Rhat_coe hz]
        congr 1
        simp only [R]
        rw [mul_pow, ha, inv_pow]; field_simp; ring
  obtain ⟨q, hq⟩ := exists_restr (J := Julia lam n n) (rcp.trans (rotH a ha0)) (by
    ext y
    have key : ∀ x, (rcp.trans (rotH a ha0)) x ∈ Julia lam n n ↔ x ∈ Julia lam n n := fun x => by
      rw [Homeomorph.trans_apply, rotH_apply, ← R_mem_Julia hlam hn (by omega), hR, R_mem_Julia hlam hn (by omega)]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (key x).2 hx
    · intro hy
      exact ⟨(rcp.trans (rotH a ha0)).symm y, (key _).1 (by rwa [Homeomorph.apply_symm_apply]), Homeomorph.apply_symm_apply _ _⟩)
  obtain ⟨q', hq'⟩ := rot_sym (lam := lam) hn hu
  exact ⟨q.trans q', fun x => by rw [Homeomorph.trans_apply, hq', hq, Homeomorph.trans_apply, rotH_apply]⟩

/-! ### The combinatorial part, applied to `J` -/

/-- The combinatorial part for the actual Julia set: `z j` are the free critical points in cyclic order, and `τ q = (ε, e)` records `q(z_0) = z_e`, `q(z_1) = z_{e+ε}`. -/
theorem exists_signs [NeZero (n + m)] {k} (hk : IsKappa lam n m k) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (h : n ≠ m ∨ k ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    ∃ (τ : (Julia lam n m ≃ₜ Julia lam n m) → Aut (n + m)) (c : ZMod (n + m) → Julia lam n m) (z : ZMod (n + m) → ℂ), (∀ j, (c j : Sph) = z j) ∧
      (∀ j, z j ∈ Crit lam n m) ∧ (∀ j, z (j + 1) = omega (n + m) * z j) ∧ Injective c ∧
      (∀ q, q (c 0) = c (τ q).2 ∧ q (c 1) = c ((τ q).2 + sg (n + m) (τ q).1)) ∧ (∀ q q' : Julia lam n m ≃ₜ Julia lam n m, q (c 0) = q' (c 0) → q (c 1) = q' (c 1) → q = q') ∧
      ∀ q, (τ q).1 = false → n = m ∨ k = ((1 / 2 : ℝ) : UnitAddCircle) := by
  obtain ⟨I, P, hIk⟩ := hk.model hS hlam hn hm hG
  have H := I.plane hlam hn hm P
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  set A := I.toAngleData hlam hn hm with hA
  have hhalf : (∃ w : ℤ, 2 * A.kap = w) → k = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rintro ⟨w, hw⟩
    rw [← hIk, coe_eq_iff]
    rcases Int.even_or_odd w with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact (kap_not_int A ⟨v, by push_cast at hw; linarith⟩).elim
    · exact ⟨v, by push_cast at hw; linarith⟩
  obtain ⟨σ, ch, T⟩ := exists_tree (S := A.toSystem) (S' := A.toSystem) H H
  have hd : Dense (Pre A.toSystem) := by
    refine dense_Pre A (Continuous.subtype_mk (continuous_coe.comp I.rays.cont_γ) _) H.hg fun x => ?_
    rw [closure_subtype]
    refine closure_mono ?_ (julia_dense hlam hn hm x.2)
    rintro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    have hyJ : y ∈ Julia lam n m := by
      have h1 : (Rhat lam n m)^[k] y ∈ Julia lam n m := frontier_Bas_subset hlam hn hm hk
      clear hk
      induction k with
      | zero => exact h1
      | succ k ih => rw [iterate_succ_apply', R_mem_Julia hlam hn hm] at h1; exact ih h1
    refine ⟨⟨y, hyJ⟩, mem_iUnion.2 ⟨k, ?_⟩, rfl⟩
    change _ ∈ (I.sys hlam hn hm).β
    rw [I.sys_β hlam hn hm]
    have hit : ∀ (k : ℕ) (x : Julia lam n m), (((I.sys hlam hn hm).R^[k] x : Julia lam n m) : Sph) = (Rhat lam n m)^[k] x := by
      intro k x
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
    change (((I.sys hlam hn hm).R^[k] ⟨y, hyJ⟩ : Julia lam n m) : Sph) ∈ _
    rw [hit]; exact hk
  have h' : n ≠ m ∨ ¬∃ w : ℤ, 2 * A.kap = w := h.imp_right fun h1 h2 => h1 (hhalf h2)
  refine ⟨fun q => ((σ q).1, cor (σ q) 0), A.toSystem.c, fun j => I.γ (I.θ₀ + ang (n + m) j), fun j => rfl, fun j => (I.crit_eq hn).2 ⟨j, rfl⟩, fun j => ?_,
    A.toSystem.c_inj, fun q => ⟨crit_image q (T.im q) 0, ?_⟩, fun q q' h0 h1 => T.unique hd h' h0 h1, fun q hq => (T.neg q hq).imp_right hhalf⟩
  · rw [← I.rays.rot_γ, add_assoc]; change I.γ (_ + ang (n + m) (j + 1)) = _; congr 2
    rw [ang_add]; congr 1
    have h1 := ang_intCast (n + m) 1
    rw [Int.cast_one] at h1; rw [h1]; push_cast; rfl
  · change q (A.toSystem.c 1) = A.toSystem.c (cor (σ q) 0 + sg (n + m) (σ q).1)
    rw [crit_image q (T.im q), ← cor_succ, zero_add]

/-- the count: `τ` is a bijection onto the pairs which occur -/
theorem card_of_signs [NeZero (n + m)] {X : Type*} (τ : X → Aut (n + m)) (hτ : Injective τ) (h1 : ∀ e, ∃ q, τ q = (true, e)) :
    ((∀ e, ∃ q, τ q = (false, e)) → Nat.card X = 2 * (n + m)) ∧ ((∀ q, (τ q).1 = true) → Nat.card X = n + m) := by
  constructor
  · intro h2
    have hs : Surjective τ := by
      rintro ⟨b, e⟩; cases b
      · exact h2 e
      · exact h1 e
    rw [Nat.card_congr (Equiv.ofBijective τ ⟨hτ, hs⟩), Nat.card_prod, Nat.card_zmod]; simp
  · intro h2
    have hb : Bijective fun q => (τ q).2 := by
      refine ⟨fun q q' h => hτ (Prod.ext ((h2 q).trans (h2 q').symm) h), fun e => ?_⟩
      obtain ⟨q, hq⟩ := h1 e
      exact ⟨q, congrArg Prod.snd hq⟩
    rw [Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_zmod]

section final
variable [NeZero (n + m)] {τ : (Julia lam n m ≃ₜ Julia lam n m) → Aut (n + m)} {c : ZMod (n + m) → Julia lam n m} {z : ZMod (n + m) → ℂ}
  (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
  (hcz : ∀ j, (c j : Sph) = z j) (hz : ∀ j, z j ∈ Crit lam n m) (hω : ∀ j, z (j + 1) = omega (n + m) * z j) (hc : Injective c)
  (hτ : ∀ q, q (c 0) = c (τ q).2 ∧ q (c 1) = c ((τ q).2 + sg (n + m) (τ q).1))
include hn hm hcz hc hτ

/-- a homeomorphism with prescribed values at `z_0`, `z_1` has the sign and the index which belong to them -/
theorem tau_of {q : Julia lam n m ≃ₜ Julia lam n m} {b : Bool} {e} (h0 : (q (c 0) : Sph) = z e) (h1 : (q (c 1) : Sph) = z (e + sg (n + m) b)) : τ q = (b, e) := by
  obtain ⟨a1, a2⟩ := hτ q
  have e0 : (τ q).2 = e := hc (by rw [← a1]; exact Subtype.ext (by rw [h0, hcz]))
  have e1 : (τ q).2 + sg (n + m) (τ q).1 = e + sg (n + m) b := hc (by rw [← a2]; exact Subtype.ext (by rw [h1, hcz]))
  rw [e0] at e1
  exact Prod.ext (sg_inj (by omega) (add_left_cancel e1)) e0

include hlam hz hω

theorem exists_rot (e) : ∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ q : Julia lam n m ≃ₜ Julia lam n m, (∀ x, (q x : Sph) = rot u x) → τ q = (true, e) := by
  have h0 := crit_ne_zero hlam (by omega) hm (hz 0)
  have hpow : ∀ j, z j ^ (n + m) = m * lam / n := hz
  refine ⟨z e / z 0, by rw [div_pow, hpow, ← hpow 0, div_self (pow_ne_zero _ h0)], fun q hq => ?_⟩
  refine tau_of hn hm hcz hc hτ ?_ ?_
  · rw [hq, hcz, rot_coe, div_mul_cancel₀ _ h0]
  · rw [hq, hcz, rot_coe, sg, if_pos rfl, hω, ← zero_add (1 : ZMod (n + m)), hω]; congr 1; field_simp

theorem exists_refl (e) : ∃ u : ℂ, u ^ (n + m) * conj lam = lam ∧
    ∀ q : Julia lam n m ≃ₜ Julia lam n m, (∀ x, (q x : Sph) = rot u (refl 1 norm_one x)) → τ q = (false, e) := by
  have h0 := crit_ne_zero hlam (by omega) hm (hz 0)
  have h0' : conj (z 0) ≠ 0 := by simpa using h0
  have hpow : ∀ j, z j ^ (n + m) = m * lam / n := hz
  have hω0 : omega (n + m) ≠ 0 := by unfold omega; exact exp_ne_zero _
  have hω1 : conj (omega (n + m)) = (omega (n + m))⁻¹ :=
    (Complex.inv_eq_conj (norm_eq_one_of_pow_eq_one (omega_pow_self (by omega)) (by omega))).symm
  have hl : conj lam ≠ 0 := by simpa using hlam
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine ⟨z e / conj (z 0), ?_, fun q hq => ?_⟩
  · rw [div_pow, hpow, ← map_pow, hpow]; simp only [map_div₀, map_mul, map_natCast]; field_simp
  · refine tau_of hn hm hcz hc hτ ?_ ?_
    · rw [hq, hcz, refl_coe, one_mul, rot_coe, div_mul_cancel₀ _ h0']
    · have h1 := hω (e - 1)
      rw [sub_add_cancel] at h1
      rw [hq, hcz, refl_coe, one_mul, rot_coe, sg, if_neg (by decide), ← sub_eq_add_neg, ← zero_add (1 : ZMod (n + m)), hω, map_mul, hω1, zero_add, h1]
      congr 1; field_simp

theorem exists_inv (hnm : n = m) {a : ℂ} (ha : a ^ n = lam) (e) : ∃ u : ℂ, u ^ (n + m) = 1 ∧
    ∀ q : Julia lam n m ≃ₜ Julia lam n m, (∀ x, (q x : Sph) = rot u (rot a (rcp x))) → τ q = (false, e) := by
  have hz0 := fun j => crit_ne_zero hlam (by omega) hm (hz j)
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ha; exact hlam ha.symm
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : ∀ j, z j ^ (n + m) = lam := fun j => by
    have : z j ^ (n + m) = m * lam / n := hz j
    rw [this, ← hnm]; field_simp
  have hω0 : omega (n + m) ≠ 0 := by unfold omega; exact exp_ne_zero _
  have hap : a ^ (n + m) = lam * lam := by rw [pow_add, ← hnm, ha]
  refine ⟨z e * z 0 / a, by rw [div_pow, mul_pow, hpow, hpow, hap, div_self (mul_ne_zero hlam hlam)], fun q hq => ?_⟩
  refine tau_of hn hm hcz hc hτ ?_ ?_
  · rw [hq, hcz, rcp_coe (hz0 0), rot_coe, rot_coe]; congr 1; have := hz0 0; field_simp
  · have h1 := hω (e - 1)
    rw [sub_add_cancel] at h1
    have h2 := hz0 0
    rw [hq, hcz, rcp_coe (hz0 1), rot_coe, rot_coe, sg, if_neg (by decide), ← sub_eq_add_neg, ← zero_add (1 : ZMod (n + m)), hω, zero_add, h1]
    congr 1; field_simp

end final

/-- **Corollary 7.6 for `κ ≠ 1/2`**: every homeomorphism of `J` onto itself is a rotation `z ↦ uz`, `u^N = 1`, or, for `n = m`, the composition of a
rotation with the involution `H(z) = a/z`, `a^n = λ`; all these maps are homeomorphisms of `J`, and there are `2N` of them for `n = m` and `N` otherwise. -/
theorem corollary_7_6_generic (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hG : HypG lam n m) {k} (hk : IsKappa lam n m k)
    (hk2 : k ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    (∀ q : Julia lam n m ≃ₜ Julia lam n m, (∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u x) ∨
      (n = m ∧ ∀ a : ℂ, a ^ n = lam → ∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u (rot a (rcp x)))) ∧
    (∀ u : ℂ, u ^ (n + m) = 1 → ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = rot u x) ∧
    (n = m → ∀ a u : ℂ, a ^ n = lam → u ^ (n + m) = 1 → ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = rot u (rot a (rcp x))) ∧
    Nat.card (Julia lam n m ≃ₜ Julia lam n m) = if n = m then 2 * (n + m) else n + m := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨τ, c, z, hcz, hz, hω, hc, hτ, huniq, hneg⟩ := exists_signs hk hS hlam hn hm hG.crit (Or.inr hk2)
  have hinj : Injective τ := fun q q' h => huniq q q' (by rw [(hτ q).1, (hτ q').1, h]) (by rw [(hτ q).2, (hτ q').2, h])
  have hinv : n = m → ∀ a u : ℂ, a ^ n = lam → u ^ (n + m) = 1 → ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = rot u (rot a (rcp x)) := by
    rintro rfl a u ha hu; exact inv_sym hlam hn ha hu
  have key : ∀ q : Julia lam n m ≃ₜ Julia lam n m, (∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u x) ∨
      (n = m ∧ ∀ a : ℂ, a ^ n = lam → ∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u (rot a (rcp x))) := by
    intro q
    cases hs : (τ q).1
    · have hnm := (hneg q hs).resolve_right hk2
      refine Or.inr ⟨hnm, fun a ha => ?_⟩
      obtain ⟨u, hu, hu'⟩ := exists_inv hlam hn hm hcz hz hω hc hτ hnm ha (τ q).2
      obtain ⟨q', hq'⟩ := hinv hnm a u ha hu
      have : q = q' := hinj (by rw [hu' q' hq', ← hs])
      exact ⟨u, hu, this ▸ hq'⟩
    · obtain ⟨u, hu, hu'⟩ := exists_rot hlam hn hm hcz hz hω hc hτ (τ q).2
      obtain ⟨q', hq'⟩ := rot_sym (lam := lam) hn hu
      have : q = q' := hinj (by rw [hu' q' hq', ← hs])
      exact Or.inl ⟨u, hu, this ▸ hq'⟩
  have hrot : ∀ e, ∃ q, τ q = (true, e) := fun e => by
    obtain ⟨u, hu, hu'⟩ := exists_rot hlam hn hm hcz hz hω hc hτ e
    obtain ⟨q', hq'⟩ := rot_sym (lam := lam) hn hu
    exact ⟨q', hu' q' hq'⟩
  refine ⟨key, fun u hu => rot_sym hn hu, hinv, ?_⟩
  split_ifs with hnm
  · refine (card_of_signs τ hinj hrot).1 fun e => ?_
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq lam (show 0 < n by omega)
    obtain ⟨u, hu, hu'⟩ := exists_inv hlam hn hm hcz hz hω hc hτ hnm ha e
    obtain ⟨q', hq'⟩ := hinv hnm a u ha hu
    exact ⟨q', hu' q' hq'⟩
  · refine (card_of_signs τ hinj hrot).2 fun q => ?_
    by_contra hs
    rw [Bool.not_eq_true] at hs
    exact (hneg q hs).elim hnm hk2

/-- **`κ = 1/2` and (G) imply MS** (proof of Corollary 7.6) -/
theorem isMS_of_half (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
    (hk : IsKappa lam n m ((1 / 2 : ℝ) : UnitAddCircle)) : IsMS lam n m := by
  obtain ⟨Φ, θ, D, hθ, hk⟩ := hk
  refine ⟨hG, fun c hc => ?_⟩
  have hM : 0 < 2 * ((n + m) * (n - 1)) := by have : 0 < n - 1 := by omega
                                              positivity
  have hθ2 : (2 * ((n + m) * (n - 1))) • θ = 0 := by
    rw [mul_nsmul', ← hk, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]; exact ⟨1, by simp⟩
  have hc0 := crit_ne_zero hlam (by omega) hm hθ
  have hN : n + m ≠ 0 := by omega
  have : NeZero (n + m) := ⟨hN⟩
  -- every critical point is `γ(t)` with `t` a torsion element
  obtain ⟨t, ht, rfl⟩ : ∃ t : UnitAddCircle, (2 * ((n + m) * (n - 1))) • t = 0 ∧ gam Φ t = c := by
    obtain ⟨i, -, hi⟩ := (omega_prim hN).eq_pow_of_pow_eq_one (ξ := c / gam Φ θ) (by
      have h1 : c ^ (n + m) = m * lam / n := hc
      have h2 : gam Φ θ ^ (n + m) = m * lam / n := hθ
      rw [div_pow, h1, ← h2, div_self (pow_ne_zero _ hc0)])
    refine ⟨θ + ((i / (n + m : ℕ) : ℝ) : UnitAddCircle), ?_, ?_⟩
    · have hN' : ((n + m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN
      rw [nsmul_add, hθ2, zero_add, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨(2 * (n - 1) * i : ℕ), ?_⟩
      rw [nsmul_eq_mul, show 2 * ((n + m) * (n - 1)) = (n + m) * (2 * (n - 1)) by ring, Nat.cast_mul (n + m)]
      field_simp; push_cast; simp
    · rw [rot_iterate (D.rot_gam hlam hn hm) i θ, hi, div_mul_cancel₀ _ hc0]
  have horb : ∀ k, (Rhat lam n m)^[k] (gam Φ t : Sph) = (gam Φ (n ^ k • t) : Sph) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, Rhat_coe (D.gam_ne hlam hn hm _), D.R_gam hlam hn hm, ← mul_nsmul', pow_succ']
  refine ((AddCircle.finite_torsion (1 : ℝ) hM).image fun t => (gam Φ t : Sph)).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨n ^ k • t, ?_, (horb k).symm⟩
  change (2 * ((n + m) * (n - 1))) • n ^ k • t = 0
  rw [smul_comm, ht, nsmul_zero]

/-- for `κ = 1/2` the Julia set has a reflection: `λ̄^{n-1} = λ^{n-1}`; this uses Proposition 7.5(c), hence Thurston's theorem -/
theorem conj_pow_of_half (hT : ThurstonMS) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hB : Boettcher) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (hk : IsKappa lam n m ((1 / 2 : ℝ) : UnitAddCircle)) : conj lam ^ (n - 1) = lam ^ (n - 1) := by
  have hMS := isMS_of_half hlam hn hm hG hk
  obtain ⟨k, h1⟩ := exists_kap hB hM hNI hlam hn hm hMS
  have hneg : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_neg, coe_eq_iff]; exact ⟨-1, by norm_num⟩
  have h2 : k = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rcases (classification_aux hS hlam hlam hn hm hn hm hG hG (Homeomorph.refl _) hk h1.isKappa).2 with h | h
    · exact h
    · rw [h, hneg]
  subst h2
  have h3 := h1.mirror hlam hn hm
  rw [hneg] at h3
  exact rigidity_c hT hS hM hNI hlam (by simpa using hlam) hn hm hMS hMS.mirror h1 h3

/-- **Corollary 7.6 for `κ = 1/2`, `n ≠ m`**: every homeomorphism of `J` onto itself is a rotation `z ↦ uz`, `u^N = 1`, or a reflection `z ↦ u z̄` in a
line through the origin, `u^N = λ/λ̄`; all these maps are homeomorphisms of `J`, and there are `2N` of them. -/
theorem corollary_7_6_half (hT : ThurstonMS) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hB : Boettcher) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : HypG lam n m) (hk : IsKappa lam n m ((1 / 2 : ℝ) : UnitAddCircle)) (hnm : n ≠ m) :
    (∀ q : Julia lam n m ≃ₜ Julia lam n m, (∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u x) ∨
      ∃ (u : ℂ) (hu : ‖u‖ = 1), u ^ (n + m) * conj lam = lam ∧ ∀ x, (q x : Sph) = refl u hu x) ∧
    (∀ u : ℂ, u ^ (n + m) = 1 → ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = rot u x) ∧
    (∀ (u : ℂ) (hu : ‖u‖ = 1), u ^ (n + m) * conj lam = lam → ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = refl u hu x) ∧
    Nat.card (Julia lam n m ≃ₜ Julia lam n m) = 2 * (n + m) := by
  have : NeZero (n + m) := ⟨by omega⟩
  have hc' := conj_pow_of_half hT hS hM hNI hB hlam hn hm hG.crit hk
  obtain ⟨τ, c, z, hcz, hz, hω, hc, hτ, huniq, hneg⟩ := exists_signs hk hS hlam hn hm hG.crit (Or.inl hnm)
  have hinj : Injective τ := fun q q' h => huniq q q' (by rw [(hτ q).1, (hτ q').1, h]) (by rw [(hτ q).2, (hτ q').2, h])
  have hnorm : ∀ {u : ℂ}, u ^ (n + m) * conj lam = lam → ‖u‖ = 1 := by
    intro u hu
    have h1 := congrArg norm hu
    rw [norm_mul, norm_conj, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 (mul_eq_right₀ (norm_ne_zero_iff.2 hlam) |>.1 h1)
  have hrr : ∀ (u : ℂ) (hu : ‖u‖ = 1) x, rot u (refl 1 norm_one x) = refl u hu x := by
    intro u hu x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => rw [refl_coe, refl_coe, rot_coe, one_mul]
  have hrot : ∀ e, ∃ (u : ℂ) (q : Julia lam n m ≃ₜ Julia lam n m), u ^ (n + m) = 1 ∧ (∀ x, (q x : Sph) = rot u x) ∧ τ q = (true, e) := fun e => by
    obtain ⟨u, hu, hu'⟩ := exists_rot hlam hn hm hcz hz hω hc hτ e
    obtain ⟨q', hq'⟩ := rot_sym (lam := lam) hn hu
    exact ⟨u, q', hu, hq', hu' q' hq'⟩
  have href : ∀ e, ∃ (u : ℂ) (hu : ‖u‖ = 1) (q : Julia lam n m ≃ₜ Julia lam n m), u ^ (n + m) * conj lam = lam ∧ (∀ x, (q x : Sph) = refl u hu x) ∧
      τ q = (false, e) := fun e => by
    obtain ⟨u, hu, hu'⟩ := exists_refl hlam hn hm hcz hz hω hc hτ e
    obtain ⟨q', hq'⟩ := refl_sym hn hc' hlam hu
    exact ⟨u, hnorm hu, q', hu, fun x => by rw [hq', hrr], hu' q' hq'⟩
  refine ⟨fun q => ?_, fun u hu => rot_sym hn hu, fun u hu h => ?_, ?_⟩
  · cases hs : (τ q).1
    · obtain ⟨u, hu, q', h1, h2, h3⟩ := href (τ q).2
      have : q = q' := hinj (by rw [h3, ← hs])
      exact Or.inr ⟨u, hu, h1, this ▸ h2⟩
    · obtain ⟨u, q', h1, h2, h3⟩ := hrot (τ q).2
      have : q = q' := hinj (by rw [h3, ← hs])
      exact Or.inl ⟨u, h1, this ▸ h2⟩
  · obtain ⟨q, hq⟩ := refl_sym hn hc' hlam h
    exact ⟨q, fun x => by rw [hq, hrr]⟩
  · exact (card_of_signs τ hinj fun e => by obtain ⟨u, q, -, -, h⟩ := hrot e; exact ⟨q, h⟩).1 fun e => by
      obtain ⟨u, hu, q, -, -, h⟩ := href e; exact ⟨q, h⟩

end Gasket
