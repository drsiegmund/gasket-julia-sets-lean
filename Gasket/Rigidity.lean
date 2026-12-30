import Gasket.Turn

/-!
# Proposition 7.5: rigidity, and Theorem F(b)

`rigidity_a` needs no theorem of Thurston. `rigidity_b`, `rigidity_c` and the "only if" part of `theoremF_b` have the hypothesis
`ThurstonMS`, the consequence of Thurston's theorem for MS maps; it is proved without that theorem in `Gasket/RigidityProof.lean`.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam mu : ℂ} {n m : ℕ}

theorem Sectors.smallP [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀) (D : DiscCoord lam n m Φ)
    (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) : SmallP lam n m b := by
  choose U hU hUV using fun θ => mane_pt hlam hn hm h.crit hM hNI h.fin (D.range_gam hlam hn hm ▸ ⟨θ, rfl⟩ : (gam Φ θ : Sph) ∈ frontier (Bas lam n m))
  exact fun ε hε => T.small_pieces D hlam hn hm h.crit hU hUV hε

/-- **Proposition 7.5(a)**: MS maps with the same exponents and a common critical angle are conjugate by a homeomorphism `Ψ` of the sphere, which is `φ'⁻¹ ∘ φ` on `B̄`. -/
theorem rigidity_a (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m)
    {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {θ : UnitAddCircle} (hc : gam Φ θ ∈ Crit lam n m) (hc' : gam Φ' θ ∈ Crit mu n m) :
    ∃ Ψ : Sph ≃ₜ Sph, (∀ x, Ψ (Rhat lam n m x) = Rhat mu n m (Ψ x)) ∧ ∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨θ₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨b, T⟩ := D.toDiscCoord.sectors_at hS hlam hn hm h.crit (θ₀ := θ₀) hc
  obtain ⟨b', T'⟩ := D'.toDiscCoord.sectors_at hS hmu hn hm h'.crit (θ₀ := θ₀) hc'
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := trap_coord D T hlam hn hm hS
  obtain ⟨X', y1, y2, y3, y4, y5⟩ := trap_coord D' T' hmu hn hm hS
  obtain ⟨Ψ, h1, h2, -, -⟩ := exists_sphere_conj hn hm hS hlam D T ⟨x1, x2, x3, x4, x5⟩ hmu D' T' ⟨y1, y2, y3, y4, y5⟩
    (T.smallP D.toDiscCoord hM hNI hlam hn hm h) (T'.smallP D'.toDiscCoord hM hNI hmu hn hm h')
  exact ⟨Ψ, h1, h2⟩

/-- `φ'⁻¹ ∘ φ` is holomorphic near the point `φ⁻¹(u₀)`, if the derivative of the coordinate at `u₀` is not `0` -/
theorem HolCoord.holo_at {Φ Φ' : ℂ → Sph} (hn : 2 ≤ n) (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {Ψ : Sph → Sph} (h : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u)
    {u₀ : ℂ} (hu2 : u₀ ∈ Metric.ball (0 : ℂ) 1) (hu3 : u₀ ≠ 0) (hu1 : deriv (fun z => low (rcp (Φ z))) u₀ ≠ 0) :
    ∃ (z₀ : ℂ) (q : ℂ → ℂ), Φ u₀ = z₀ ∧ AnalyticAt ℂ q z₀ ∧ ∀ᶠ z : ℂ in 𝓝 z₀, Ψ (z : Sph) = (q z : Sph) := by
  let f : ℂ → ℂ := fun z => low (rcp (Φ z))
  let g : ℂ → ℂ := fun z => low (rcp (Φ' z))
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hsub := Metric.ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)
  have key : ∀ {l : ℂ} {Ψ : ℂ → Sph}, HolCoord l n m Ψ → ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → low (rcp (Ψ z)) ≠ 0 ∧ Ψ z = (((low (rcp (Ψ z)))⁻¹ : ℂ) : Sph) := by
    intro l Ψ E z hz hz0
    have h5 : Ψ z ≠ ∞ := fun h' => hz0 (E.inj hz hb0 (h'.trans E.zero.symm))
    have hzn : z ^ n ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) (by omega)
    have h6 : low (Ψ z) ≠ 0 := fun h' => by
      have : Rhat l n m (Ψ z) = ∞ := by rw [← coe_low h5, h', Rhat_zero]
      rw [E.conj z (hsub hz)] at this
      exact hz0 (pow_eq_zero_iff (by omega) |>.1 (E.inj hzn hb0 (this.trans E.zero.symm)))
    generalize hy : Ψ z = y at h5 h6 ⊢
    rw [← coe_low h5, low_rcp, inv_inv]
    exact ⟨inv_ne_zero h6, rfl⟩
  have hfa : AnalyticOnNhd ℂ f (Metric.ball 0 1) := D.hol.analyticOnNhd Metric.isOpen_ball
  have hga : AnalyticOnNhd ℂ g (Metric.ball 0 1) := D'.hol.analyticOnNhd Metric.isOpen_ball
  have hfu : f u₀ ≠ 0 := (key D u₀ hu2 hu3).1
  let p : ℂ → ℂ := fun u => (f u)⁻¹
  have hpa : AnalyticAt ℂ p u₀ := (hfa u₀ hu2).inv hfu
  have hpd : deriv p u₀ ≠ 0 := by
    have h1 := ((hfa u₀ hu2).differentiableAt.hasDerivAt.inv hfu).deriv
    change deriv (fun u => (f u)⁻¹) u₀ ≠ 0
    have h1 : deriv (fun u => (f u)⁻¹) u₀ = _ := h1
    rw [h1]; exact div_ne_zero (neg_ne_zero.2 hu1) (pow_ne_zero _ hfu)
  let r : ℂ → ℂ := hpa.hasStrictDerivAt.localInverse _ _ _ hpd
  have hra : AnalyticAt ℂ r (p u₀) := hpa.analyticAt_localInverse hpd
  have hr0 : r (p u₀) = u₀ := HasStrictFDerivAt.localInverse_apply_image ..
  have hrr : ∀ᶠ z in 𝓝 (p u₀), p (r z) = z := (hpa.hasStrictDerivAt.hasStrictFDerivAt_equiv hpd).eventually_right_inverse
  refine ⟨p u₀, fun z => (g (r z))⁻¹, (key D u₀ hu2 hu3).2, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ g (r (p u₀)) := by rw [hr0]; exact hga u₀ hu2
    exact (h1.comp hra).inv (by change g (r (p u₀)) ≠ 0; rw [hr0]; exact (key D' u₀ hu2 hu3).1)
  · have h2 : ∀ᶠ z in 𝓝 (p u₀), r z ∈ Metric.ball (0 : ℂ) 1 ∧ r z ≠ 0 := by
      have h3 := hra.continuousAt.tendsto
      rw [hr0] at h3
      filter_upwards [h3 (Metric.isOpen_ball.mem_nhds hu2), h3 (isOpen_ne.mem_nhds hu3)] with z hz1 hz2 using ⟨hz1, hz2⟩
    filter_upwards [hrr, h2] with z hz1 ⟨hz2, hz3⟩
    have h4 := (key D (r z) hz2 hz3).2
    have h5 : ((p (r z) : ℂ) : Sph) = Φ (r z) := h4.symm
    rw [← hz1, h5, h _ (hsub hz2), hz1]
    exact (key D' (r z) hz2 hz3).2

/-- the coordinate `z ↦ 1/φ⁻¹(z)` has the derivative `1` at `0` -/
theorem HolCoord.deriv_zero {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) :
    AnalyticAt ℂ (fun z => low (rcp (Φ z))) 0 ∧ low (rcp (Φ 0)) = 0 ∧ deriv (fun z => low (rcp (Φ z))) 0 = 1 := by
  have hf0 : low (rcp (Φ 0)) = 0 := by rw [D.zero, rcp_infty, low_coe]
  refine ⟨D.hol.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self one_pos), hf0, HasDerivAt.deriv ?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  refine D.norm.congr fun z => ?_
  rw [slope_def_field, hf0, sub_zero, sub_zero]

/-- `φ'⁻¹ ∘ φ` is holomorphic near some point of the plane -/
theorem HolCoord.holo {Φ Φ' : ℂ → Sph} (hn : 2 ≤ n) (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {Ψ : Sph → Sph} (h : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u) :
    ∃ (z₀ : ℂ) (q : ℂ → ℂ), AnalyticAt ℂ q z₀ ∧ ∀ᶠ z : ℂ in 𝓝 z₀, Ψ (z : Sph) = (q z : Sph) := by
  obtain ⟨h1, -, h2⟩ := D.deriv_zero
  have hdc : ∀ᶠ z in 𝓝 (0 : ℂ), deriv (fun z => low (rcp (Φ z))) z ≠ 0 := h1.deriv.continuousAt.eventually_ne (by rw [h2]; exact one_ne_zero)
  obtain ⟨u₀, ⟨hu1, hu2⟩, hu3⟩ := ((hdc.filter_mono nhdsWithin_le_nhds).and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos))).and
    (self_mem_nhdsWithin : _ ∈ 𝓝[≠] (0 : ℂ)) |>.exists
  obtain ⟨z₀, q, -, h3⟩ := D.holo_at hn D' h hu2 hu3 hu1
  exact ⟨z₀, q, h3⟩

/-- the free critical points are critical points of the rational map -/
theorem crit_mem_critSet (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc : c ∈ Crit lam n m) : (c : Sph) ∈ critSet (X ^ (n + m) + C lam) (X ^ m) := by
  have hc0 := crit_ne_zero hlam hn hm hc
  have hc : c ^ (n + m) = m * lam / n := hc
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine Or.inr ⟨c, rfl, ?_⟩
  simp only [derivative_add, derivative_X_pow, derivative_C, add_zero, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_natCast, map_natCast]
  rw [eq_div_iff hn0] at hc
  refine (mul_eq_zero.1 (?_ : c * _ = 0)).resolve_left hc0
  have e1 : c * c ^ (n + m - 1) = c ^ (n + m) := by rw [← pow_succ']; congr 1; omega
  have e2 : c * c ^ (m - 1) = c ^ m := by rw [← pow_succ']; congr 1; omega
  calc _ = ((n + m : ℕ) : ℂ) * (c * c ^ (n + m - 1)) * c ^ m - (c ^ (n + m) + lam) * (m * (c * c ^ (m - 1))) := by ring
    _ = (c ^ (n + m) * n - m * lam) * c ^ m := by rw [e1, e2]; push_cast; ring
    _ = 0 := by rw [hc, sub_self, zero_mul]

theorem postCrit_finite (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) : (postCrit (X ^ (n + m) + C lam) (X ^ m)).Finite := by
  have hf : ({∞} ∪ ⋃ c ∈ Crit lam n m, range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite :=
    (finite_singleton _).union ((crit_finite (by omega)).biUnion fun c hc => h.fin c hc)
  refine hf.subset ?_
  rintro _ ⟨c, hc, k, hk, rfl⟩
  rw [ratMap_eq hlam (by omega) hm]
  rcases critSet_sub (by omega) hm c hc with rfl | ⟨a, rfl, rfl | ha⟩
  · left; exact Rhat_iter_infty k
  · left; obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [iterate_succ_apply, Rhat_zero]; exact Rhat_iter_infty k
  · right; exact mem_iUnion₂.2 ⟨a, ha, k, rfl⟩

/-- **`P` has at least three points** (proof of Proposition 7.5(b)) -/
theorem three_postcritical (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) :
    ∃ z₁ z₂ z₃ : ℂ, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ (z₁ : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) ∧
      (z₂ : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) ∧ (z₃ : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) := by
  have hN : n + m ≠ 0 := by omega
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (m * lam / n : ℂ) (Nat.pos_of_ne_zero hN)
  have hc : c ∈ Crit lam n m := hc
  have hcN : c ^ (n + m) = m * lam / n := hc
  have hc0 := crit_ne_zero hlam (by omega) hm hc
  set ω := omega (n + m) with hω
  have hωN : ω ^ (n + m) = 1 := omega_pow_self hN
  have hω0 : ω ≠ 0 := omega_ne_zero _
  set V := R lam n m c with hV
  have hV0 : V ≠ 0 := by
    have h1 : V * c ^ m = c ^ (n + m) * (1 + n / m) := by
      have h2 : lam = c ^ (n + m) * n / m := by rw [hcN]; field_simp
      rw [hV, R, add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hc0), ← pow_add]
      conv_lhs => rw [h2]
      ring
    intro h0
    rw [h0, zero_mul, eq_comm, mul_eq_zero, or_iff_right (pow_ne_zero _ hc0)] at h1
    have h3 : ((n + m : ℕ) : ℂ) = 0 := by push_cast; field_simp at h1; linear_combination h1
    exact Nat.cast_ne_zero.2 hN h3
  have hωc : ∀ j : ℕ, ω ^ j * c ∈ Crit lam n m := fun j => by
    change (_ * _) ^ (n + m) = _
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hωN, one_pow, one_mul]; exact hcN
  have hval : ∀ j : ℕ, Rhat lam n m ((ω ^ j * c : ℂ) : Sph) = ((ω ^ (n * j) * V : ℂ) : Sph) := fun j => by
    have h1 := Rhat_rot (lam := lam) (n := n) (m := m) (pow_ne_zero j hω0) (by rw [← pow_mul, mul_comm j, pow_mul, hωN, one_pow]) (c : Sph)
    rw [rot_coe, Rhat_coe hc0, rot_coe, ← pow_mul, mul_comm j] at h1; exact h1
  have hpc : ∀ (j k : ℕ), 1 ≤ k → (Rhat lam n m)^[k] ((ω ^ j * c : ℂ) : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) := fun j k hk =>
    ⟨_, crit_mem_critSet hlam (by omega) hm (hωc j), k, hk, by rw [ratMap_eq hlam (by omega) hm]⟩
  have hpc1 : ∀ j : ℕ, ((ω ^ (n * j) * V : ℂ) : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) := fun j => by
    have := hpc j 1 le_rfl
    rwa [iterate_one, hval] at this
  have hdvd : ∀ j : ℕ, ω ^ j = 1 → n + m ∣ j := fun j hj => ((omega_prim hN).pow_eq_one_iff_dvd j).1 hj
  have hne1 : V ≠ ω ^ (n * 1) * V := fun h1 => by
    have h2 : ω ^ (n * 1) = 1 := mul_right_cancel₀ hV0 (h1.symm.trans (one_mul V).symm)
    have := Nat.le_of_dvd (by omega) (hdvd _ h2); omega
  have hV1 : ((V : ℂ) : Sph) ∈ postCrit (X ^ (n + m) + C lam) (X ^ m) := by have := hpc1 0; rwa [mul_zero, pow_zero, one_mul] at this
  by_cases hnm : n = m
  · -- two critical values, and `R(v)` is a third point
    subst hnm
    have hcJ : ∀ c ∈ Crit lam n n, (c : Sph) ∈ Julia lam n n := fun c hc => frontier_Bas_subset hlam hn hm (h.crit c hc)
    have hVc : V ∉ Crit lam n n := fun h1 => lemma_2_8 hlam (by omega) hm hcJ hc h1 (k := 1) le_rfl (by rw [iterate_one, Rhat_coe hc0])
    have hR : ∀ c' ∈ Crit lam n n, R lam n n V ≠ R lam n n c' := by
      intro c' hc' he
      have hc'0 := crit_ne_zero hlam (by omega) hm hc'
      have h1 : c' ^ (n + n) = n * lam / n := hc'
      have h1 : c' ^ n * c' ^ n = lam := by rw [← pow_add, h1, mul_div_cancel_left₀ _ hn0]
      have a := pow_ne_zero n hV0
      have a' := pow_ne_zero n hc'0
      have h2 : (V ^ n - c' ^ n) * (V ^ n - c' ^ n) = 0 := by
        rw [R, R] at he
        generalize V ^ n = x at he a ⊢
        generalize c' ^ n = y at he a' h1 ⊢
        rw [← h1] at he
        field_simp at he
        linear_combination he
      have h3 : V ^ n = c' ^ n := sub_eq_zero.1 (mul_self_eq_zero.1 h2)
      refine hVc ?_
      change V ^ (n + n) = n * lam / n
      rw [pow_add, h3, h1, mul_div_cancel_left₀ _ hn0]
    refine ⟨V, ω ^ (n * 1) * V, R lam n n V, hne1, fun h1 => ?_, fun h1 => ?_, hV1, hpc1 1, ?_⟩
    · exact hR c hc h1.symm
    · refine hR _ (hωc 1) (h1.symm.trans (coe_injective ?_))
      have h2 := hval 1
      rw [Rhat_coe (mul_ne_zero (pow_ne_zero _ hω0) hc0)] at h2; exact h2.symm
    · have := hpc 0 2 (by omega)
      rwa [pow_zero, one_mul, iterate_succ_apply, iterate_one, Rhat_coe hc0, Rhat_coe hV0] at this
  · refine ⟨V, ω ^ (n * 1) * V, ω ^ (n * 2) * V, hne1, fun h1 => ?_, fun h1 => ?_, hV1, hpc1 1, hpc1 2⟩
    · have h2 : ω ^ (n * 2) = 1 := mul_right_cancel₀ hV0 (h1.symm.trans (one_mul V).symm)
      obtain ⟨d, hd⟩ := hdvd _ h2
      have h3 : d = 1 := by
        rcases d with _ | _ | d
        · omega
        · rfl
        · exfalso; nlinarith
      subst h3; omega
    · have h2 := mul_right_cancel₀ hV0 h1
      rw [show n * 2 = n * 1 + n * 1 by ring, pow_add] at h2
      have h3 : ω ^ (n * 1) = 1 := (mul_right_cancel₀ (pow_ne_zero (n * 1) hω0) ((one_mul _).trans h2)).symm
      have := Nat.le_of_dvd (by omega) (hdvd _ h3); omega

/-- **The Möbius transformation in the proof of Proposition 7.5(b)** is `z ↦ ζ z` with `ζ^{n-1} = 1` and `μ = λ ζ^{m+1}`. -/
theorem moebius_step (_hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hbc : basin mu n m = (Julia mu n m)ᶜ)
    (M : Sph ≃ₜ Sph) (hM : ∀ x, M (Rhat lam n m x) = Rhat mu n m (M x))
    (hab : ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ z : ℂ, c * z + d ≠ 0 → M (z : Sph) = (((a * z + b) / (c * z + d) : ℂ) : Sph)) :
    ∃ ζ : ℂ, ζ ^ (n - 1) = 1 ∧ mu = lam * ζ ^ (m + 1) := by
  have hit : ∀ (k : ℕ) (x : Sph), M ((Rhat lam n m)^[k] x) = (Rhat mu n m)^[k] (M x) := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hM, ih, iterate_succ_apply']
  have hinf : M ∞ = ∞ := by
    by_contra hne
    have hfix : ∀ k : ℕ, (Rhat mu n m)^[k] (M ∞) = M ∞ := fun k => by rw [← hit, Rhat_iter_infty]
    have h1 : M ∞ ∉ basin mu n m := fun h1 => by
      have h2 : Tendsto (fun k => (Rhat mu n m)^[k] (M ∞)) atTop (𝓝 ∞) := h1
      simp_rw [hfix] at h2
      exact hne (tendsto_nhds_unique tendsto_const_nhds h2)
    have h2 : M ∞ ∈ closure (basin mu n m) := by
      rw [hbc, mem_compl_iff, not_not] at h1; exact frontier_subset_closure h1
    have h3 : IsOpen (M '' nbInf (3 + ‖lam‖)) := M.isOpenMap _ (isOpen_nbInf _)
    obtain ⟨_, ⟨x, hx, rfl⟩, h4⟩ := mem_closure_iff.1 h2 _ h3 ⟨∞, infty_mem_nbInf _, rfl⟩
    have h5 : Tendsto (fun k => (Rhat lam n m)^[k] x) atTop (𝓝 ∞) := nbInf_subset_basin hn hx
    have h6 := (M.continuous.tendsto ∞).comp h5
    have h7 : Tendsto (fun k => (Rhat mu n m)^[k] (M x)) atTop (𝓝 ∞) := h4
    exact hne (tendsto_nhds_unique (h6.congr fun k => hit k x) h7)
  have h0 : M ((0 : ℂ) : Sph) = ((0 : ℂ) : Sph) := by
    have h1 := hM ((0 : ℂ) : Sph)
    rw [Rhat_zero, hinf] at h1
    exact (Rhat_eq_infty h1.symm).resolve_left fun h2 => coe_ne_infty (0 : ℂ) (M.injective (h2.trans hinf.symm))
  obtain ⟨a, b, c, d, hdet, hab⟩ := hab
  have hne : ∀ z : ℂ, M (z : Sph) ≠ ∞ := fun z h => coe_ne_infty z (M.injective (h.trans hinf.symm))
  have hc : c = 0 := by
    by_contra hc
    have hcont : Continuous fun z : ℂ => (c * z + d) * low (M (z : Sph)) :=
      ((continuous_const.mul continuous_id).add continuous_const).mul
        (continuousOn_univ.1 (low_continuousOn (M.continuous.comp continuous_coe).continuousOn fun z _ => hne z))
    have hcont' : Continuous fun z : ℂ => a * z + b := (continuous_const.mul continuous_id).add continuous_const
    have hd : Dense ({-d / c}ᶜ : Set ℂ) := dense_compl_singleton _
    have h1 := Continuous.ext_on hd hcont hcont' fun z hz => by
      have h2 : c * z + d ≠ 0 := fun h => hz (by change z = _; rw [eq_div_iff hc]; linear_combination h)
      rw [hab z h2, low_coe, mul_div_cancel₀ _ h2]
    have h2 := congrFun h1 (-d / c)
    beta_reduce at h2
    rw [mul_div_cancel₀ _ hc, neg_add_cancel, zero_mul] at h2
    apply hdet
    field_simp at h2; linear_combination h2
  subst hc
  rw [mul_zero, sub_zero] at hdet
  have ha : a ≠ 0 := left_ne_zero_of_mul hdet
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hdet
  have hz : ∀ z : ℂ, M (z : Sph) = (((a * z + b) / d : ℂ) : Sph) := fun z => by
    have := hab z (by rw [zero_mul, zero_add]; exact hd0)
    rwa [zero_mul, zero_add] at this
  have hb : b = 0 := by
    have h1 := (hz 0).symm.trans h0
    have h2 := coe_injective h1
    rw [mul_zero, zero_add, div_eq_zero_iff, or_iff_left hd0] at h2; exact h2
  subst hb
  set ζ := a / d with hζ
  have hζ0 : ζ ≠ 0 := div_ne_zero ha hd0
  have hz : ∀ z : ℂ, M (z : Sph) = ((ζ * z : ℂ) : Sph) := fun z => by rw [hz, add_zero, hζ, div_mul_eq_mul_div]
  have key : ∀ z : ℂ, z ≠ 0 → z ^ (n + m) * (ζ - ζ ^ n) = mu / ζ ^ m - ζ * lam := fun z h1 => by
    have h2 := hM (z : Sph)
    rw [Rhat_coe h1, hz, hz, Rhat_coe (mul_ne_zero hζ0 h1)] at h2
    have h3 := coe_injective h2
    rw [R, R, mul_pow, mul_pow] at h3
    have h4 := pow_ne_zero m h1
    have h5 := pow_ne_zero m hζ0
    rw [pow_add]
    field_simp at h3 ⊢
    linear_combination h3
  have h1 := key 1 one_ne_zero
  have h2 := key 2 two_ne_zero
  rw [one_pow, one_mul] at h1
  have h3 : ((2 : ℂ) ^ (n + m) - 1) * (ζ - ζ ^ n) = 0 := by linear_combination h2 - h1
  have h4 : ((2 : ℂ) ^ (n + m) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    intro h5
    have h6 : (2 : ℕ) ^ (n + m) = 1 := by exact_mod_cast h5
    have := Nat.one_lt_two_pow (show n + m ≠ 0 by omega); omega
  have h5 : ζ ^ n = ζ := (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4)).symm
  refine ⟨ζ, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rw [pow_succ] at h5; exact mul_right_cancel₀ hζ0 (h5.trans (one_mul ζ).symm)
  · rw [h5, sub_self, eq_comm, sub_eq_zero, div_eq_iff (pow_ne_zero m hζ0)] at h1
    rw [h1, pow_succ]; ring

/-- What Section 7 uses of Thurston's theorem: MS maps with the same exponents and a common critical angle are conjugate by a linear map.
It follows from `Thurston` (`thurstonMS_of_thurston`), and it is proved without Thurston's theorem in `Gasket/RigidityProof.lean`. -/
def ThurstonMS : Prop :=
  ∀ {lam mu : ℂ} {n m : ℕ}, lam ≠ 0 → mu ≠ 0 → 2 ≤ n → 1 ≤ m → IsMS lam n m → IsMS mu n m →
    ∀ {Φ Φ' : ℂ → Sph}, HolCoord lam n m Φ → HolCoord mu n m Φ' → ∀ {θ : UnitAddCircle}, gam Φ θ ∈ Crit lam n m → gam Φ' θ ∈ Crit mu n m →
      ∃ ζ : ℂ, ζ ^ (n - 1) = 1 ∧ mu = lam * ζ ^ (m + 1)

theorem thurstonMS_of_thurston (hT : Thurston) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) : ThurstonMS := by
  intro lam mu n m hlam hmu hn hm h h' Φ Φ' D D' θ hc hc'
  have hn1 : 1 ≤ n := by omega
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨Ψ, h1, h2⟩ := rigidity_a hS hM hNI hlam hmu hn hm h h' D D' hc hc'
  obtain ⟨hmon, hdeg⟩ := poly_facts (lam := lam) hn1 m
  obtain ⟨hmon', hdeg'⟩ := poly_facts (lam := mu) hn1 m
  have h3 := hT _ _ n _ _ n hn hmon (monic_X_pow m) (coprime_PQ (n := n) (m := m) hlam) hdeg hn hmon' (monic_X_pow m) (coprime_PQ (n := n) (m := m) hmu) hdeg'
    (postCrit_finite hlam hn hm h) (postCrit_finite hmu hn hm h') (three_postcritical hlam hn hm h) Ψ
  rw [ratMap_eq (lam := lam) hlam hn1 hm, ratMap_eq (lam := mu) hmu hn1 hm] at h3
  obtain ⟨M, h4, h5⟩ := h3 h1 (D.holo hn D' h2)
  obtain ⟨b, θ₀, T⟩ := D'.toDiscCoord.exists_sectors hmu hn hm hS h'.crit
  exact moebius_step hlam hn hm (T.basin_compl D'.toDiscCoord hmu hn hm hS h'.crit hM hNI h'.fin) M h4 h5

section
variable (hT : ThurstonMS) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent)
include hT hS hM hNI

/-- **Proposition 7.5(b)**: MS maps with the same exponents and a common critical angle are equal. -/
theorem rigidity_b (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m)
    {Φ Φ' : ℂ → Sph} (D : HolCoord lam n m Φ) (D' : HolCoord mu n m Φ') {θ : UnitAddCircle} (hc : gam Φ θ ∈ Crit lam n m) (hc' : gam Φ' θ ∈ Crit mu n m) : lam = mu := by
  have hN : n + m ≠ 0 := by omega
  have : NeZero (n + m) := ⟨hN⟩
  obtain ⟨ζ, hζ, hmu'⟩ := hT hlam hmu hn hm h h' D D' hc hc'
  have hu : ζ ^ ((n + m) * (n - 1)) = 1 := by rw [mul_comm, pow_mul, hζ, one_pow]
  have hNm : ζ ^ (n + m) = ζ ^ (m + 1) := by
    rw [show n + m = (n - 1) + (m + 1) by omega, pow_add, hζ, one_mul]
  have e : lam * ζ ^ (n + m) = mu := by rw [hNm, hmu']
  have D₁ := D.turn_param hn hu
  have hcr := crit_turn' (n := n) (m := m) (u := ζ) hc
  rw [e] at D₁ hcr
  have h1 := D₁.unique hmu hn hm D'
  obtain ⟨s, rfl⟩ := ee_surj (unit_u hn hu)
  have h2 : gam Φ' (θ + s) = ee s * gam Φ θ := by
    have h3 := gam_turn_param (Φ := Φ) (s := s) (D.coe_ne hlam hn hm) (θ + s)
    rw [add_sub_cancel_right] at h3
    rw [← h3]; change low (Φ' _) = low _; rw [← h1 (mem_cb.2 (ee_norm _).le)]
  rw [← h2] at hcr
  obtain ⟨j, hj⟩ := (D'.toDiscCoord.crit_iff hmu hn hm (θ₀ := (QuotientAddGroup.mk_surjective θ).choose) (by
    rw [show (((QuotientAddGroup.mk_surjective θ).choose : ℝ) : UnitAddCircle) = θ from (QuotientAddGroup.mk_surjective θ).choose_spec]; exact hc') _).1 hcr
  rw [show (((QuotientAddGroup.mk_surjective θ).choose : ℝ) : UnitAddCircle) = θ from (QuotientAddGroup.mk_surjective θ).choose_spec] at hj
  have h3 : s = ang (n + m) j := add_left_cancel (D'.toDiscCoord.gam_inj hmu hn hm hS hj)
  have h4 : ee s ^ (n + m) = 1 := by
    have h5 := ang_cast_div (n + m) 0 j
    rw [mul_zero, AddCircle.coe_zero, add_zero] at h5
    rw [← ee_nsmul, h3, h5]; simp [ee]
  rw [hmu', ← hNm, h4, mul_one]

end

/-- `κ(λ)` as in Section 7.3 of the article, with the Böttcher coordinate: `k = N(n-1)θ` for the angle `θ` of a free critical point. -/
def IsKap (lam : ℂ) (n m : ℕ) (k : UnitAddCircle) : Prop :=
  ∃ Φ θ, HolCoord lam n m Φ ∧ gam Φ θ ∈ Crit lam n m ∧ k = ((n + m) * (n - 1)) • θ

theorem IsKap.isKappa {k} (h : IsKap lam n m k) : IsKappa lam n m k := by
  obtain ⟨Φ, θ, D, h1, h2⟩ := h; exact ⟨Φ, θ, D.toDiscCoord, h1, h2⟩

/-- `κ` exists for MS maps -/
theorem exists_kap (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) : ∃ k, IsKap lam n m k := by
  obtain ⟨Φ, D⟩ := exists_holCoord_ms hB hM hNI hlam hn hm h.crit h.fin
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (m * lam / n : ℂ) (show 0 < n + m by omega)
  have h1 := h.crit c hc
  rw [← D.toDiscCoord.range_gam hlam hn hm] at h1
  obtain ⟨θ, hθ⟩ := h1
  have hθ : gam Φ θ = c := coe_injective hθ
  exact ⟨_, Φ, θ, D, by rw [hθ]; exact hc, rfl⟩

/-- `κ` is well defined -/
theorem IsKap.unique (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {k k'} (h : IsKap lam n m k) (h' : IsKap lam n m k') : k = k' := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨Φ, θ, D, h1, rfl⟩ := h
  obtain ⟨Φ', θ', D', h1', rfl⟩ := h'
  have h2 : gam Φ' θ' = gam Φ θ' := by change low _ = low _; rw [D'.unique hlam hn hm D (mem_cb.2 (ee_norm _).le)]
  rw [h2] at h1'
  obtain ⟨θ₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨j, hj⟩ := (D.toDiscCoord.crit_iff hlam hn hm (θ₀ := θ₀) h1 _).1 h1'
  rw [D.toDiscCoord.gam_inj hlam hn hm hS hj, nsmul_add]
  have h3 : ((n + m) * (n - 1)) • ang (n + m) j = 0 := by
    have h5 := ang_cast_div (n + m) 0 j
    rw [mul_zero, AddCircle.coe_zero, add_zero] at h5
    rw [mul_comm, mul_nsmul', h5, smul_zero]
  rw [h3, add_zero]

/-- `κ(λ u^N) = κ(λ) + N(n-1) s` for `u = e(s)`; in particular `κ` depends only on `λ^{n-1}` (Lemma 7.3(b)) -/
theorem IsKap.turn (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {k} (h : IsKap lam n m k) (hmu : mu ^ (n - 1) = lam ^ (n - 1)) : IsKap mu n m k := by
  obtain ⟨Φ, θ, D, h1, rfl⟩ := h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (mu / lam) (show 0 < n + m by omega)
  have hu1 : u ^ ((n + m) * (n - 1)) = 1 := by rw [pow_mul, hu, div_pow, hmu, div_self (pow_ne_zero _ hlam)]
  have e : lam * u ^ (n + m) = mu := by rw [hu, mul_div_cancel₀ _ hlam]
  have D₁ := D.turn_param hn hu1
  have hcr := crit_turn' (n := n) (m := m) (u := u) h1
  rw [e] at D₁ hcr
  obtain ⟨s, rfl⟩ := ee_surj (unit_u hn hu1)
  refine ⟨_, θ + s, D₁, ?_, ?_⟩
  · rw [gam_turn_param (D.coe_ne hlam hn hm), add_sub_cancel_right]; exact hcr
  · have h2 : ((n + m) * (n - 1)) • s = 0 := ee_inj (by rw [ee_nsmul, hu1]; simp [ee])
    rw [nsmul_add, h2, add_zero]

/-- `κ(λ̄) = -κ(λ)` (Lemma 7.3(c)) -/
theorem IsKap.mirror (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {k} (h : IsKap lam n m k) : IsKap (conj lam) n m (-k) := by
  obtain ⟨Φ, θ, D, h1, rfl⟩ := h
  refine ⟨_, -θ, D.mirror (by omega), ?_, by rw [smul_neg]⟩
  rw [gam_mirror (D.coe_ne hlam hn hm), neg_neg]
  exact crit_mirror.2 h1

section
variable (hT : ThurstonMS) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent)
include hT hS hM hNI

/-- **Proposition 7.5(c)**, the direction which needs Thurston's theorem -/
theorem rigidity_c (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m) {k} (hk : IsKap lam n m k) (hk' : IsKap mu n m k) :
    mu ^ (n - 1) = lam ^ (n - 1) := by
  obtain ⟨Φ, θ, D, h1, rfl⟩ := hk
  obtain ⟨Φ', θ', D', h1', h2⟩ := hk'
  let s := θ' - θ
  have hs : ((n + m) * (n - 1)) • s = 0 := by rw [nsmul_sub, h2, sub_self]
  have hu : ee s ^ ((n + m) * (n - 1)) = 1 := by rw [← ee_nsmul, hs]; simp [ee]
  have hu0 := unit_ne hn hu
  have h3 : gam (fun w => rot (ee s) (Φ (ee s * w))) θ' ∈ Crit (lam * ee s ^ (n + m)) n m := by
    rw [gam_turn_param (D.coe_ne hlam hn hm), show θ' - s = θ by simp [s]]
    exact crit_turn' h1
  have h4 := rigidity_b hT hS hM hNI (mul_ne_zero hlam (pow_ne_zero _ hu0)) hmu hn hm (h.turn hn hu) h' (D.turn_param hn hu) D' h3 h1'
  rw [← h4, mul_pow, ← pow_mul, hu, mul_one]

/-- **Proposition 7.5(c)** -/
theorem rigidity_c_iff (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m) {k k'} (hk : IsKap lam n m k) (hk' : IsKap mu n m k') :
    k = k' ↔ mu ^ (n - 1) = lam ^ (n - 1) :=
  ⟨fun e => rigidity_c hT hS hM hNI hlam hmu hn hm h h' hk (e ▸ hk'), fun e => (hk.turn hlam hn hm e).unique hS hmu hn hm hk'⟩

/-- **Theorem F(b)** (Theorem 4.3 of 2007 for all exponents): the Julia sets of two MS maps `R_{λ,n,m}`, `R_{μ,n,m}` are homeomorphic if and only if
`μ^{n-1} = λ^{n-1}` or `μ^{n-1} = λ̄^{n-1}`. -/
theorem theoremF_b (hB : Boettcher) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (h' : IsMS mu n m) :
    Nonempty (Julia lam n m ≃ₜ Julia mu n m) ↔ (mu ^ (n - 1) = lam ^ (n - 1) ∨ mu ^ (n - 1) = conj lam ^ (n - 1)) := by
  refine ⟨?_, classification_if hlam hn hm⟩
  rintro ⟨f⟩
  obtain ⟨k, hk⟩ := exists_kap hB hM hNI hlam hn hm h
  obtain ⟨k', hk'⟩ := exists_kap hB hM hNI hmu hn hm h'
  have h1 := (classification_aux hS hlam hmu hn hm hn hm h.crit h'.crit f hk.isKappa hk'.isKappa).2
  rcases h1 with rfl | rfl
  · exact Or.inl (rigidity_c hT hS hM hNI hlam hmu hn hm h h' hk hk')
  · exact Or.inr (rigidity_c hT hS hM hNI (by simpa using hlam) hmu hn hm h.mirror h' (hk.mirror hlam hn hm) hk')

end

end Gasket
