import Gasket.Conformal

/-!
# Rigidity in blocks (Lemma 7.3, Proposition 7.5, Theorem F(b))

`prop_7_5_block3` is Block 3 in the proof of Proposition 7.5, and so on. `Φ` is `u ↦ φ⁻¹(1/u)` on the closed unit disc, so that `gam Φ θ = γ(θ)`; `X` is the inverse of the coordinate `χ`
on `T̄` (`TCoord`); `ee s` is `e^{2πis}`; `rot u` is `z ↦ uz`, `refl 1` is `z ↦ z̄`, and `brS b j` is the inverse branch `g_j`.
-/

namespace Gasket.BlocksRigid

open Complex ComplexConjugate Function Set Filter Topology
open OnePoint hiding some

variable {lam mu : ℂ} {n m : ℕ}

/-! ### Turning the parameter -/

/-- (G) is preserved when the parameter is turned or reflected; the hypothesis on `F` holds for `z ↦ uz` and for `z ↦ z̄` -/
theorem hypG_of (F : Sph ≃ₜ Sph) (h1 : F '' frontier (Bas lam n m) = frontier (Bas mu n m)) (h2 : ∀ c ∈ Crit mu n m, ∃ c' ∈ Crit lam n m, F (c' : Sph) = c) (h : HypG lam n m) :
    HypG mu n m := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨c', h3, h4⟩ := h2 c hc
    rw [← h1, ← h4]; exact ⟨_, h.crit c' h3, rfl⟩
  · have := h.lc
    rw [← h1]
    exact (F.image (frontier (Bas lam n m))).symm.isOpenEmbedding.locallyConnectedSpace

/-- **Turning the parameter** (Lemma 7.3(a)): let `u^{N(n-1)} = 1` and `μ = λu^N`. Then `R_μ^k(uz) = u^{n^k} R_λ^k(z)`, the rotation `z ↦ uz` maps `B`, `Crit` and `J` of `R_λ` onto those of `R_μ`, and
with `R_λ` also `R_μ` satisfies (G), or is an MS map. The numbers `λu^N` are exactly the `μ` with `μ^{n-1} = λ^{n-1}`. -/
theorem turn_parameter (hn : 2 ≤ n) (_hm : 1 ≤ m) {u : ℂ} (hu : u ^ ((n + m) * (n - 1)) = 1) :
    (∀ (k : ℕ) (x : Sph), (Rhat (lam * u ^ (n + m)) n m)^[k] (rot u x) = rot (u ^ n ^ k) ((Rhat lam n m)^[k] x)) ∧
    rot u '' Bas lam n m = Bas (lam * u ^ (n + m)) n m ∧ (∀ c, c ∈ Crit lam n m ↔ u * c ∈ Crit (lam * u ^ (n + m)) n m) ∧
    rot u '' Julia lam n m = Julia (lam * u ^ (n + m)) n m ∧ (HypG lam n m → HypG (lam * u ^ (n + m)) n m) ∧ (IsMS lam n m → IsMS (lam * u ^ (n + m)) n m) := by
  have hu0 := unit_ne hn hu
  have e : rot u = rotH u hu0 := funext fun x => (rotH_apply u hu0 x).symm
  have hcr : ∀ c, c ∈ Crit lam n m ↔ u * c ∈ Crit (lam * u ^ (n + m)) n m := fun c =>
    ⟨crit_turn', fun h => by have := crit_turn hn hu h; rwa [inv_mul_cancel_left₀ hu0] at this⟩
  refine ⟨Rhat_turn hn hu, ?_, hcr, ?_, ?_, IsMS.turn hn hu⟩
  · rw [e]; exact (image_turn hn hu).2
  · rw [e, Julia, Julia, (rotH u hu0).image_frontier]; congr 1
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [rotH_apply]; exact (basin_turn hn hu x).2 hx
    · intro hy
      refine ⟨(rotH u hu0).symm y, (basin_turn hn hu _).1 ?_, (rotH u hu0).apply_symm_apply y⟩
      rwa [← rotH_apply u hu0, (rotH u hu0).apply_symm_apply]
  · refine hypG_of (rotH u hu0) (image_turn hn hu).1 fun c hc => ⟨u⁻¹ * c, crit_turn hn hu hc, ?_⟩
    rw [rotH_apply, rot_coe, mul_inv_cancel_left₀ hu0]

theorem turn_parameter_iff (hlam : lam ≠ 0) (hn : 2 ≤ n) : mu ^ (n - 1) = lam ^ (n - 1) ↔ ∃ u : ℂ, u ^ ((n + m) * (n - 1)) = 1 ∧ mu = lam * u ^ (n + m) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (mu / lam) (show 0 < n + m by omega)
    exact ⟨u, by rw [pow_mul, hu, div_pow, h, div_self (pow_ne_zero _ hlam)], by rw [hu, mul_div_cancel₀ _ hlam]⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mul_pow, ← pow_mul, hu, mul_one]

/-- **The critical angles turn** (Lemma 7.3(b)): let `N(n-1)s = 0`, `u = e^{2πis}` and `μ = λu^N`. Then `γ_μ(θ) = u γ_λ(θ - s)`. So if `θ` is a critical angle of `R_λ`, then `θ + s` is one of
`R_μ`. -/
theorem angles_turn (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) {s : UnitAddCircle} (hs : ((n + m) * (n - 1)) • s = 0) :
    ∃ Φ', HolCoord (lam * ee s ^ (n + m)) n m Φ' ∧ (∀ θ, gam Φ' θ = ee s * gam Φ (θ - s)) ∧
      ∀ θ, gam Φ θ ∈ Crit lam n m → gam Φ' (θ + s) ∈ Crit (lam * ee s ^ (n + m)) n m := by
  have hu : ee s ^ ((n + m) * (n - 1)) = 1 := by rw [← ee_nsmul, hs]; simp [ee]
  refine ⟨_, D.turn_param hn hu, fun θ => gam_turn_param (D.coe_ne hlam hn hm) θ, fun θ h => ?_⟩
  rw [gam_turn_param (D.coe_ne hlam hn hm), add_sub_cancel_right]; exact crit_turn' h

/-- **The invariant `κ`** (Lemma 7.3(b), (c)): `κ(μ) = κ(λ)` if `μ^{n-1} = λ^{n-1}`, and `κ(λ̄) = -κ(λ)`. -/
theorem kappa_symm (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {k} (h : IsKap lam n m k) :
    (mu ^ (n - 1) = lam ^ (n - 1) → IsKap mu n m k) ∧ IsKap (conj lam) n m (-k) :=
  ⟨h.turn hlam hn hm, h.mirror hlam hn hm⟩

/-- the mirror image: `z ↦ z̄` maps `J` of `R_λ` onto `J` of `R_λ̄`; (G) and MS are preserved -/
theorem mirrored : (∀ (k : ℕ) (x : Sph), (Rhat (conj lam) n m)^[k] (refl 1 norm_one x) = refl 1 norm_one ((Rhat lam n m)^[k] x)) ∧
    refl 1 norm_one '' Julia lam n m = Julia (conj lam) n m ∧ (HypG lam n m → HypG (conj lam) n m) ∧ (IsMS lam n m → IsMS (conj lam) n m) := by
  refine ⟨Rhat_mirror, ?_, ?_, IsMS.mirror⟩
  · rw [Julia, Julia, (refl 1 norm_one).image_frontier]; congr 1
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact (basin_mirror x).2 hx
    · intro hy
      refine ⟨(refl 1 norm_one).symm y, (basin_mirror _).1 ?_, (refl 1 norm_one).apply_symm_apply y⟩
      rwa [(refl 1 norm_one).apply_symm_apply]
  · refine hypG_of (refl 1 norm_one) (image_fr _ rfl basin_mirror) fun c hc => ⟨conj c, ?_, ?_⟩
    · exact crit_mirror.1 (by rwa [conj_conj])
    · rw [refl_coe, one_mul, conj_conj]

/-! ### The same angle gives a conjugacy -/

section act2
variable [NeZero (n + m)] {Φ Φ' X X' : ℂ → Sph} {b b' : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hlam : lam ≠ 0) (D : HolCoord lam n m Φ) (T : Sectors lam n m Φ b θ₀) (C : TCoord lam n m Φ b θ₀ X)
  (hmu : mu ≠ 0) (D' : HolCoord mu n m Φ') (T' : Sectors mu n m Φ' b' θ₀) (C' : TCoord mu n m Φ' b' θ₀ X')

include hn hm hS hlam D T C hmu D' T' C' in
/-- **Proposition 7.5, Block 1** (The conjugacy on B̄ ∪ T̄): there is a continuous `ψ` on `E = B̄ ∪ T̄` with `ψ ∘ R = R' ∘ ψ`, `ψ(γ(θ)) = γ'(θ)` and `ψ(δ(t)) = δ'(t)`. -/
theorem prop_7_5_block1 : ∃ ψ : Sph → Sph, ContinuousOn ψ (closure (Bas lam n m) ∪ closure (Trap lam n m)) ∧
    (∀ x ∈ closure (Bas lam n m) ∪ closure (Trap lam n m), ψ (Rhat lam n m x) = Rhat mu n m (ψ x)) ∧
    (∀ θ, ψ (gam Φ θ : Sph) = (gam Φ' θ : Sph)) ∧ ∀ t, ψ (Sectors.del Φ b θ₀ t : Sph) = (Sectors.del Φ' b' θ₀ t : Sph) := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_psi hn hm hS hlam D T C hmu D' T' C'
  have hpow : ∀ (k : ℕ) {u : ℂ}, u ∈ Metric.closedBall (0 : ℂ) 1 → u ^ k ∈ Metric.closedBall (0 : ℂ) 1 := fun k u hu =>
    mem_cb.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_cb.1 hu))
  have hcb : ∀ t, ee t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => mem_cb.2 (ee_norm t).le
  refine ⟨ψ, h1, ?_, fun θ => ?_, fun t => ?_⟩
  · rintro x (hx | hx)
    · rw [← closure_Bas_eq D] at hx; obtain ⟨u, hu, rfl⟩ := hx
      rw [D.conj u hu, h2 _ (hpow n hu), h2 u hu, D'.conj u hu]
    · rw [← C.img] at hx; obtain ⟨u, hu, rfl⟩ := hx
      rw [C.R_X u hu, h2 _ (hpow m hu), h3 u hu, C'.R_X u hu]
  · rw [D.toDiscCoord.coe_gam hlam hn hm, D'.toDiscCoord.coe_gam hmu hn hm, h2 _ (hcb _)]
  · rw [← C.bdry, ← C'.bdry, h3 _ (hcb _)]

include hn hm hlam D T in
/-- **Proposition 7.5, Block 2** (Uniqueness): let the pieces of `R` shrink. A map `Θ` of the sphere, continuous or not, which is the identity on `B̄ ∪ T̄`, maps `Ω̄` into itself and satisfies
`Θ ∘ g_j = g_j ∘ Θ` on `Ω̄` for all `j`, is the identity. -/
theorem prop_7_5_block2 (hsm : SmallP lam n m b) {Θ : Sph → Sph} (h1 : ∀ x ∈ closure (Bas lam n m) ∪ closure (Trap lam n m), Θ x = x)
    (h2 : ∀ x ∉ Bas lam n m, Θ x ∉ Bas lam n m) (h3 : ∀ j, ∀ x ∉ Bas lam n m, Θ (brS b j x) = brS b j (Θ x)) : Θ = id :=
  funext (unique_of_branches hn hm hlam D T hsm h1 h2 h3)

include hn hm hS hlam D T C hmu D' T' C' in
/-- **Proposition 7.5, Block 3** (Extension to the sphere): let the pieces of `R'` shrink. Then there is a continuous map `Ψ` of the sphere which is `φ'⁻¹ ∘ φ` on `B̄` and `χ'⁻¹ ∘ χ` on `T̄`, maps `Ω̄` into `Ω̄'`,
and satisfies `Ψ ∘ g_j = g'_j ∘ Ψ` on `Ω̄` for all `j`. -/
theorem prop_7_5_block3 (hsm : SmallP mu n m b') : ∃ Ψ : Sph → Sph, Continuous Ψ ∧ (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u) ∧
    (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (X u) = X' u) ∧ (∀ x ∉ Bas lam n m, Ψ x ∉ Bas mu n m) ∧ ∀ j, ∀ x ∉ Bas lam n m, Ψ (brS b j x) = brS b' j (Ψ x) :=
  exists_ext hn hm hS hlam D T C hmu D' T' C' hsm

include hn hm hS hlam D T C hmu D' T' C' in
/-- **Proposition 7.5, Block 4** (Ψ is a conjugacy): let the pieces of both maps shrink. Then there is a homeomorphism `Ψ` of the sphere with the properties of Block 3, and `Ψ ∘ R = R' ∘ Ψ`. -/
theorem prop_7_5_block4 (hsm : SmallP lam n m b) (hsm' : SmallP mu n m b') : ∃ Ψ : Sph ≃ₜ Sph, (∀ x, Ψ (Rhat lam n m x) = Rhat mu n m (Ψ x)) ∧
    (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u) ∧ (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (X u) = X' u) ∧
    ∀ j, ∀ x ∉ Bas lam n m, Ψ (brS b j x) = brS b' j (Ψ x) :=
  exists_sphere_conj hn hm hS hlam D T C hmu D' T' C' hsm hsm'

end act2

/-- **Proposition 7.5, Block 4 for MS maps** (part (a)): two MS maps with the same exponents and a common critical angle are conjugate by a homeomorphism `Ψ` of the sphere which is holomorphic on the
basin of `∞`, the Fatou set. -/
theorem prop_7_5_block4_MS (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m)
    {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {θ : UnitAddCircle} (hc : gam Φ θ ∈ Crit lam n m) (hc' : gam Φ' θ ∈ Crit mu n m) :
    ∃ Ψ : Sph ≃ₜ Sph, (∀ x, Ψ (Rhat lam n m x) = Rhat mu n m (Ψ x)) ∧ (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u) ∧
      basin lam n m = (Julia lam n m)ᶜ ∧ Ψ ∞ = ∞ ∧ (∀ x : ℂ, Ψ x ≠ ∞) ∧ (∀ x : ℂ, (x : Sph) ∈ basin lam n m → AnalyticAt ℂ (fun z : ℂ => low (Ψ z)) x) ∧
      AnalyticAt ℂ (fun z : ℂ => low (rcp (Ψ (rcp z)))) 0 :=
  rigidity_a_conformal hS hM hNI hlam hmu hn hm h h' D D' hc hc'

/-! ### Thurston's theorem -/

open Polynomial in
/-- **Proposition 7.5, Block 5** (Three postcritical points): the free critical points of an MS map have at least three different images under the iterates `R^k`, `k ≥ 1`. -/
theorem prop_7_5_block5 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) :
    ∃ z₁ z₂ z₃ : ℂ, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ (z₁ : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) ∧
      (z₂ : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) ∧ (z₃ : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) :=
  three_postcritical hlam hn hm h

/-- **Proposition 7.5, Block 6** (Möbius conjugacies are rotations): if a Möbius transformation conjugates `R_λ` to the MS map `R_μ`, it is `z ↦ ζz` with `ζ^{n-1} = 1`, and `μ = λζ^{m+1} = λζ^N`. -/
theorem prop_7_5_block6 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hbc : basin mu n m = (Julia mu n m)ᶜ)
    (M : Sph ≃ₜ Sph) (hM : ∀ x, M (Rhat lam n m x) = Rhat mu n m (M x))
    (hab : ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ z : ℂ, c * z + d ≠ 0 → M (z : Sph) = (((a * z + b) / (c * z + d) : ℂ) : Sph)) :
    ∃ ζ : ℂ, ζ ^ (n - 1) = 1 ∧ mu = lam * ζ ^ (m + 1) ∧ mu = lam * ζ ^ (n + m) := by
  obtain ⟨ζ, h1, h2⟩ := moebius_step hlam hn hm hbc M hM hab
  exact ⟨ζ, h1, h2, by rw [h2, show n + m = (n - 1) + (m + 1) by omega, pow_add ζ (n - 1), h1, one_mul]⟩

section thurston
variable (hT : ThurstonMS) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent)
include hT hS hM hNI

/-- **Proposition 7.5, Block 7** (The critical angles determine the map): MS maps with the same exponents and a common critical angle are equal. -/
theorem prop_7_5_block7 (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m)
    {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {θ : UnitAddCircle} (hc : gam Φ θ ∈ Crit lam n m) (hc' : gam Φ' θ ∈ Crit mu n m) : lam = mu :=
  rigidity_b hT hS hM hNI hlam hmu hn hm h h' D D' hc hc'

/-- **The invariant is complete** (Proposition 7.5(c)): for MS maps with the same exponents, `κ(λ) = κ(μ)` if and only if `μ^{n-1} = λ^{n-1}`. -/
theorem kappa_complete (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m) {k k'} (hk : IsKap lam n m k) (hk' : IsKap mu n m k') :
    k = k' ↔ mu ^ (n - 1) = lam ^ (n - 1) := by
  constructor
  · rintro rfl
    obtain ⟨Φ, θ, D, h1, rfl⟩ := hk
    obtain ⟨Φ', θ', D', h1', h2⟩ := hk'
    have hs : ((n + m) * (n - 1)) • (θ' - θ) = 0 := by rw [nsmul_sub, h2, sub_self]
    have hu : ee (θ' - θ) ^ ((n + m) * (n - 1)) = 1 := by rw [← ee_nsmul, hs]; simp [ee]
    obtain ⟨Φ₁, D₁, -, h3⟩ := angles_turn hlam hn hm D hs
    have h4 := h3 θ h1
    rw [add_sub_cancel] at h4
    exact (turn_parameter_iff (m := m) hlam hn).2 ⟨_, hu, (prop_7_5_block7 hT hS hM hNI (mul_ne_zero hlam (pow_ne_zero _ (unit_ne hn hu))) hmu hn hm
      ((turn_parameter hn hm hu).2.2.2.2.2 h) h' D₁ D' h4 h1').symm⟩
  · exact fun e => ((kappa_symm hlam hn hm hk).1 e).unique hS hmu hn hm hk'

/-- **Theorem F(b)**, in terms of the parameters. The direction `if` is `homeo_of_params`; it needs no hypothesis on the maps. -/
theorem theoremF_b_params (hB : Boettcher) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m) :
    Nonempty (Julia lam n m ≃ₜ Julia mu n m) ↔ (mu ^ (n - 1) = lam ^ (n - 1) ∨ mu ^ (n - 1) = conj lam ^ (n - 1)) := by
  refine ⟨?_, classification_if hlam hn hm⟩
  rintro ⟨f⟩
  obtain ⟨k, hk⟩ := exists_kap hB hM hNI hlam hn hm h
  obtain ⟨k', hk'⟩ := exists_kap hB hM hNI hmu hn hm h'
  rcases (classification_aux hS hlam hmu hn hm hn hm h.crit h'.crit f hk.isKappa hk'.isKappa).2 with rfl | rfl
  · exact Or.inl ((kappa_complete hT hS hM hNI hlam hmu hn hm h h' hk hk').1 rfl)
  · exact Or.inr ((kappa_complete hT hS hM hNI (by simpa using hlam) hmu hn hm (mirrored.2.2.2 h) h' (kappa_symm (mu := mu) hlam hn hm hk).2 hk').1 rfl)

end thurston

theorem homeo_of_params (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : mu ^ (n - 1) = lam ^ (n - 1) ∨ mu ^ (n - 1) = conj lam ^ (n - 1)) :
    ∃ F : Sph ≃ₜ Sph, F '' Julia lam n m = Julia mu n m := by
  have key : ∀ {l : ℂ}, l ≠ 0 → mu ^ (n - 1) = l ^ (n - 1) → ∃ F : Sph ≃ₜ Sph, F '' Julia l n m = Julia mu n m := fun hl h => by
    obtain ⟨u, hu, rfl⟩ := (turn_parameter_iff (m := m) hl hn).1 h
    refine ⟨rotH u (unit_ne hn hu), ?_⟩
    rw [← (turn_parameter hn hm hu).2.2.2.1]; exact image_congr fun x _ => rotH_apply u _ x
  rcases h with h | h
  · exact key hlam h
  · obtain ⟨F, hF⟩ := key (by simpa using hlam) h
    exact ⟨(refl 1 norm_one).trans F, by rw [← hF, ← mirrored.2.1, ← image_comp]; rfl⟩

end Gasket.BlocksRigid
