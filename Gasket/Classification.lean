import Gasket.Blocks
import Gasket.Final

/-!
# Theorem 4.3 of Devaney, Moreno Rocha and Siegmund (2007) for all exponents: the actual maps

`IsKappa lam n m k` says that `k = N (n-1) θ`, where `θ` is the angle of a ray in the immediate basin of `∞` which lands at a free critical point.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

variable {lam mu : ℂ} {n m n' m' : ℕ}

/-- `k` is the invariant `κ(λ) = N(n-1)θ₀` of the map `R_{λ,n,m}`; here `θ₀` is the angle of a free critical point in the Böttcher coordinate on `B`. -/
def IsKappa (lam : ℂ) (n m : ℕ) (k : UnitAddCircle) : Prop :=
  ∃ Φ θ, DiscCoord lam n m Φ ∧ gam Φ θ ∈ Crit lam n m ∧ k = ((n + m) * (n - 1)) • θ

theorem kap_coe {J : Type*} {N : ℕ} [NeZero N] (A : AngleData J N n m) :
    ((A.kap : ℝ) : UnitAddCircle) = ((n + m) * (n - 1)) • (A.θ₀ : UnitAddCircle) := by
  have h : (N : ℝ) = (n + m : ℕ) := by rw [A.hN]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AngleData.kap, h, Nat.cast_mul, Nat.cast_sub (by have := A.hn; omega), Nat.cast_one]

/-- For every representation of `κ` there is a model with this angle. -/
theorem IsKappa.model [NeZero (n + m)] {k} (hk : IsKappa lam n m k) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) :
    ∃ I : Input lam n m, I.PlaneInput hlam hn hm ∧ (((I.toAngleData hlam hn hm).kap : ℝ) : UnitAddCircle) = k := by
  obtain ⟨Φ, θ, D, hθ, rfl⟩ := hk
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS hG
  refine ⟨_, T.planeInput D hlam hn hm hS hG, ?_⟩
  obtain ⟨j, hj⟩ := (D.crit_iff hlam hn hm T.crit₀ _).1 hθ
  have h1 : θ = θ₀ + ang (n + m) j := D.gam_inj hlam hn hm hS hj
  have h2 : (n + m) • ang (n + m) j = 0 := by
    have hN : ((n + m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (n + m)
    rw [ang, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hN]; exact_mod_cast coe_int (j.val : ℤ)
  have h3 : ((n + m) * (n - 1)) • ang (n + m) j = 0 := by rw [mul_comm, mul_nsmul', h2, nsmul_zero]
  rw [kap_coe, h1, nsmul_add, h3, add_zero]; rfl

/-- the angle `θ₀` of the sectors can be prescribed -/
theorem DiscCoord.sectors_at [NeZero (n + m)] {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) {θ₀ : ℝ} (h0 : gam Φ θ₀ ∈ Crit lam n m) : ∃ b, Sectors lam n m Φ b θ₀ := by
  obtain ⟨b, θ₁, T⟩ := D.exists_sectors hlam hn hm hS hG
  obtain ⟨j, hj⟩ := (D.crit_iff hlam hn hm T.crit₀ _).1 h0
  have h1 : (θ₀ : UnitAddCircle) = θ₁ + ang (n + m) j := D.gam_inj hlam hn hm hS hj
  refine ⟨fun i => b (i + j), T.toBranches.shift j, h0, fun i s hs => ?_⟩
  have h2 : (θ₀ : UnitAddCircle) + ang (n + m) i + (s : UnitAddCircle) = θ₁ + ang (n + m) (i + j) + (s : UnitAddCircle) := by rw [h1, ang_add]; abel
  rw [h2]; exact T.arc _ s hs

theorem classification_aux (hS : Schoenflies) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (hG' : ∀ c ∈ Crit mu n' m', (c : Sph) ∈ frontier (Bas mu n' m'))
    (f : Julia lam n m ≃ₜ Julia mu n' m') {k k'} (hk : IsKappa lam n m k) (hk' : IsKappa mu n' m' k') :
    (n = n' ∧ m = m') ∧ (k' = k ∨ k' = -k) := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, P, rfl⟩ := hk.model hS hlam hn hm hG
  obtain ⟨I', P', rfl⟩ := hk'.model hS hmu hn' hm' hG'
  have H := I.plane hlam hn hm P
  have H' := I'.plane hmu hn' hm' P'
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have : PreconnectedSpace (Julia mu n' m') := isPreconnected_iff_preconnectedSpace.1 P'.conn
  have hN : n + m = n' + m' := (crit_invariant H H' f).1
  have key : ∀ {N N' : ℕ} [NeZero N] [NeZero N'] (A : AngleData (Julia lam n m) N n m) (A' : AngleData (Julia mu n' m') N' n' m'), N = N' →
      A.toSystem.Plane → A'.toSystem.Plane → (n = n' ∧ m = m') ∧ ((A'.kap : UnitAddCircle) = A.kap ∨ (A'.kap : UnitAddCircle) = -(A.kap : UnitAddCircle)) := by
    intro N N' _ _ A A' hNN h1 h2
    subst hNN
    obtain ⟨h3, h4⟩ := theoremF_a_blocks A A' h1 h2 f
    refine ⟨h3, h4.imp ?_ ?_⟩
    · rintro ⟨z, hz⟩; exact coe_eq_iff.2 ⟨z, hz⟩
    · rintro ⟨z, hz⟩; rw [← AddCircle.coe_neg]; exact coe_eq_iff.2 ⟨z, hz⟩
  exact key _ _ hN H H'

/-- **The classification under (G)**: if the Julia sets of `R_{λ,n,m}` and `R_{μ,n',m'}` are homeomorphic, by any homeomorphism, then the exponents
agree and `κ(μ) = ±κ(λ)`. -/
theorem classification_G (hS : Schoenflies) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m')
    (h : HypG lam n m) (h' : HypG mu n' m') (f : Julia lam n m ≃ₜ Julia mu n' m') {k k'} (hk : IsKappa lam n m k) (hk' : IsKappa mu n' m' k') :
    (n = n' ∧ m = m') ∧ (k' = k ∨ k' = -k) :=
  classification_aux hS hlam hmu hn hm hn' hm' h.crit h'.crit f hk hk'

theorem DiscCoord.exists_kappa {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) : ∃ k, IsKappa lam n m k := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (m * lam / n : ℂ) (show 0 < n + m by omega)
  have hc' : c ∈ Crit lam n m := hc
  have h1 := hG c hc'
  rw [← D.range_gam hlam hn hm] at h1
  obtain ⟨θ, hθ⟩ := h1
  exact ⟨_, Φ, θ, D, by rwa [show gam Φ θ = c from coe_injective hθ], rfl⟩

/-- `κ` exists under (G). -/
theorem exists_kappa_G (hB : Boettcher) (hC : Caratheodory) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG lam n m) :
    ∃ k, IsKappa lam n m k := by
  obtain ⟨Φ, D⟩ := exists_discCoord hB hC hlam hn hm h.crit h.lc
  exact D.exists_kappa hlam hn hm h.crit

/-- `κ` exists for MS maps. -/
theorem exists_kappa_MS (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) :
    ∃ k, IsKappa lam n m k := by
  obtain ⟨Φ, D⟩ := exists_discCoord_ms hB hM hNI hlam hn hm h.crit h.fin
  exact D.exists_kappa hlam hn hm h.crit

/-! ### The converse: symmetries of the parameter plane -/

theorem julia_homeo_of (F : Sph ≃ₜ Sph) (h : ∀ (k : ℕ) (x : Sph) (ρ : ℝ), (Rhat mu n m)^[k] (F x) ∈ nbInf ρ ↔ (Rhat lam n m)^[k] x ∈ nbInf ρ) :
    F '' Julia lam n m = Julia mu n m := by
  have h1 : F '' basin lam n m = basin mu n m := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_basin_iff] at hx ⊢; exact fun ρ => (hx ρ).mono fun k hk => (h k x ρ).2 hk
    · intro hy
      refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
      rw [mem_basin_iff] at hy ⊢
      exact fun ρ => (hy ρ).mono fun k hk => (h k _ ρ).1 (by rwa [F.apply_symm_apply])
  rw [Julia, Julia, F.image_frontier, h1]

theorem rot_mem_nbInf {u : ℂ} (hu : ‖u‖ = 1) (ρ : ℝ) (x : Sph) : rot u x ∈ nbInf ρ ↔ x ∈ nbInf ρ := by
  induction x using OnePoint.rec with
  | infty => exact Iff.rfl
  | coe z => rw [rot_coe, coe_mem_nbInf, coe_mem_nbInf, norm_mul, hu, one_mul]

/-- If `μ^{n-1} = λ^{n-1}`, then `J(R_μ)` is a rotated copy of `J(R_λ)`. -/
theorem julia_rot (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : mu ^ (n - 1) = lam ^ (n - 1)) :
    ∃ F : Sph ≃ₜ Sph, F '' Julia lam n m = Julia mu n m := by
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (mu / lam) (show 0 < n + m by omega)
  have hw : (mu / lam) ^ (n - 1) = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hlam)]
  have hwn : (mu / lam) ^ n = mu / lam := by
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hw; rw [pow_succ, hw, one_mul]
  have hw1 : ‖mu / lam‖ = 1 := norm_eq_one_of_pow_eq_one hw (by omega)
  have he1 : ‖e‖ = 1 := by
    have : ‖e‖ ^ (n + m) = 1 := by rw [← norm_pow, he, hw1]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  have hne : ∀ {u : ℂ}, ‖u‖ = 1 → u ≠ 0 := fun hu => norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have step : ∀ {u : ℂ}, ‖u‖ = 1 → u ^ (n + m) = mu / lam → ∀ x, Rhat mu n m (rot u x) = rot (u ^ n) (Rhat lam n m x) := by
    intro u hu huN x
    have hu0 := hne hu
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      by_cases hz : z = 0
      · subst hz; rw [rot_coe, mul_zero, Rhat_zero, Rhat_zero, rot_infty]
      · rw [rot_coe, Rhat_coe (mul_ne_zero hu0 hz), Rhat_coe hz, rot_coe]
        congr 1
        have hmu : mu = lam * u ^ (n + m) := by rw [huN]; field_simp
        simp only [R]
        rw [hmu, mul_pow, mul_pow, pow_add]; field_simp
  have iter : ∀ (k : ℕ) (x : Sph), ∃ v : ℂ, ‖v‖ = 1 ∧ v ^ (n + m) = mu / lam ∧ (Rhat mu n m)^[k] (rot e x) = rot v ((Rhat lam n m)^[k] x) := by
    intro k x
    induction k with
    | zero => exact ⟨e, he1, he, rfl⟩
    | succ k ih =>
      obtain ⟨v, h1, h2, h3⟩ := ih
      refine ⟨v ^ n, by rw [norm_pow, h1, one_pow], by rw [← pow_mul, mul_comm, pow_mul, h2, hwn], ?_⟩
      rw [iterate_succ_apply', h3, step h1 h2, ← iterate_succ_apply' (Rhat lam n m)]
  let F : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ e (hne he1)).onePointCongr
  have hF : ∀ x, F x = rot e x := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rfl
  refine ⟨F, julia_homeo_of F fun k x ρ => ?_⟩
  obtain ⟨v, h1, -, h3⟩ := iter k x
  rw [hF, h3, rot_mem_nbInf h1]

/-- `J(R_{λ̄})` is the mirror image of `J(R_λ)`. -/
theorem julia_conj : ∃ F : Sph ≃ₜ Sph, F '' Julia lam n m = Julia (conj lam) n m := by
  refine ⟨refl 1 norm_one, julia_homeo_of _ fun k x ρ => ?_⟩
  have step : ∀ x, Rhat (conj lam) n m (refl 1 norm_one x) = refl 1 norm_one (Rhat lam n m x) := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      by_cases hz : z = 0
      · subst hz; rw [refl_zero, Rhat_zero, Rhat_zero, refl_infty]
      · have hz' : conj z ≠ 0 := by simpa using hz
        rw [refl_coe, one_mul, Rhat_coe hz', Rhat_coe hz, refl_coe, one_mul]
        congr 1; simp [R]
  have iter : ∀ k : ℕ, (Rhat (conj lam) n m)^[k] (refl 1 norm_one x) = refl 1 norm_one ((Rhat lam n m)^[k] x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, step, ← iterate_succ_apply' (Rhat lam n m)]
  rw [iter, refl_mem_nbInf]

/-- **Theorem F(b), "if"**: no hypothesis on the maps is needed. -/
theorem classification_if (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : mu ^ (n - 1) = lam ^ (n - 1) ∨ mu ^ (n - 1) = conj lam ^ (n - 1)) :
    Nonempty (Julia lam n m ≃ₜ Julia mu n m) := by
  have key : ∃ F : Sph ≃ₜ Sph, F '' Julia lam n m = Julia mu n m := by
    rcases h with h | h
    · exact julia_rot hlam hn hm h
    · obtain ⟨F, hF⟩ := julia_conj (lam := lam) (n := n) (m := m)
      obtain ⟨F', hF'⟩ := julia_rot (lam := conj lam) (by simpa using hlam) hn hm h
      exact ⟨F.trans F', by rw [← hF', ← hF, ← image_comp]; rfl⟩
  obtain ⟨F, hF⟩ := key
  exact ⟨(F.image _).trans (Homeomorph.setCongr hF)⟩

end Gasket
