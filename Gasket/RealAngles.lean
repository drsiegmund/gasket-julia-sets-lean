import Gasket.VertexMS
import Gasket.RealMS
import Gasket.Turn

/-!
# Proposition 8.5(a): the critical angles of the real MS map
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

variable {q m : ℕ}

theorem N3 (hq : 1 ≤ q) (hm : 1 ≤ m) : 3 ≤ 2 * q + m := by omega

/-- **Proposition 8.5(a), the angles**: let `n = 2q`, `N = n + m`. The real MS map has the normalised Böttcher coordinate `Φ` (`HolCoord`), with `γ(0) = p₊`, a real fixed point `> 1`, and the critical
angles are `(2j+1)/(2N)`. -/
theorem real_angles (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    let lam : ℂ := lamstar (2 * q) m (by omega) hm
    ∃ (Φ : ℂ → Sph) (p : ℝ), HolCoord lam (2 * q) m Φ ∧ 1 < p ∧ R lam (2 * q) m p = p ∧ gam Φ 0 = p ∧
      gam Φ ((1 / (2 * (2 * q + m : ℕ)) : ℝ) : UnitAddCircle) ∈ Crit lam (2 * q) m ∧ ∀ θ, gam Φ (-θ) = conj (gam Φ θ) := by
  intro lam
  have hn : 2 ≤ 2 * q := by omega
  have hneg := lamstar_neg hn hm
  have hN : 2 * q + m ≠ 0 := by omega
  have : NeZero (2 * q + m) := ⟨hN⟩
  have hNr : (0 : ℝ) < (2 * q + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hMS : IsMS lam (2 * q) m := isMS_lamstar hn (even_two_mul q) hm
  have hlam : lam ≠ 0 := by simp only [lam]; exact_mod_cast hneg.ne
  have hreal : conj lam = lam := conj_ofReal _
  obtain ⟨l, hl⟩ : ∃ l, lamstar (2 * q) m (by omega) hm = -l := ⟨-lamstar (2 * q) m (by omega) hm, by ring⟩
  have hl0 : 0 < l := by linarith
  have hlaml : lam = -l := by simp only [lam, hl]; push_cast; ring
  obtain ⟨p, hp, hfix, huniq⟩ := exists_unique_fixed (n := 2 * q) (m := m) hn hl0
  have hp0 : 0 < p := by linarith
  have hRp : R lam (2 * q) m p = p := by rw [hlaml, R_real, hr, hfix]
  -- `p` lies on `β`
  have hBas : ∀ x : ℝ, p < x → ((x : ℂ) : Sph) ∈ Bas lam (2 * q) m := fun x hx => by rw [hlaml]; exact real_Bas hn hl0 hp hfix hx
  have hpβ : ((p : ℂ) : Sph) ∈ frontier (Bas lam (2 * q) m) := by
    rw [(isOpen_Bas hlam hn hm).frontier_eq]
    refine ⟨?_, fun h1 => ?_⟩
    · have h5 : Tendsto (fun t : ℝ => ((t : ℂ) : Sph)) (𝓝[>] p) (𝓝 ((p : ℂ) : Sph)) :=
        ((continuous_coe.comp continuous_ofReal).tendsto p).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto h5 (eventually_nhdsWithin_of_forall fun t ht => hBas t ht)
    · have h2 := p_notMem (n := 2 * q) (m := m) hn hp0 hfix 0
      rw [pow_zero, one_mul, ← hlaml] at h2
      exact h2 (connectedComponentIn_subset _ _ h1)
  obtain ⟨Φ₀, E₀⟩ := exists_holCoord_ms hB hM hNI hlam hn hm hMS.crit hMS.fin
  have D₀ := E₀.toDiscCoord
  have hsym₀ : ∀ θ, gam Φ₀ (-θ) = conj (gam Φ₀ θ) := by
    intro θ
    have E₁ := E₀.mirror hN
    rw [hreal] at E₁
    have h1 := gam_mirror (Φ := Φ₀) (E₀.coe_ne hlam hn hm) (-θ)
    rw [neg_neg] at h1
    rw [← h1]
    exact congrArg low (E₀.unique hlam hn hm E₁ (by rw [mem_cb]; exact (ee_norm _).le))
  obtain ⟨t, ht'⟩ : ∃ t, gam Φ₀ t = p := by
    rw [← D₀.range_gam hlam hn hm] at hpβ; obtain ⟨t, ht⟩ := hpβ; exact ⟨t, coe_injective ht⟩
  have ht : (2 * q) • t = t := D₀.gam_inj hlam hn hm hS (by rw [← D₀.R_gam hlam hn hm, ht', hRp])
  have D := D₀.turn ht
  set Φ := fun z => Φ₀ (ee (-t) * z) with hΦ
  have hγ0 : gam Φ 0 = p := by rw [hΦ, gam_turn, zero_add, ht']
  have hsym : ∀ θ, gam Φ (-θ) = conj (gam Φ θ) := by
    have h1 : gam Φ₀ (-t) = gam Φ₀ t := by rw [hsym₀, ht', conj_ofReal]
    have h2 : -t = t := D₀.gam_inj hlam hn hm hS h1
    intro θ
    rw [hΦ, gam_turn, gam_turn, ← hsym₀, neg_add, h2]
  have E : HolCoord lam (2 * q) m Φ := by
    have h1 : gam Φ₀ (-t) = gam Φ₀ t := by rw [hsym₀, ht', conj_ofReal]
    have h2 : -t = t := D₀.gam_inj hlam hn hm hS h1
    have h3 : 2 • t = 0 := by rw [two_nsmul]; nth_rw 1 [← h2]; exact neg_add_cancel t
    have h4 : t = 0 := by rw [← ht, mul_comm, mul_nsmul', h3, smul_zero]
    have h5 : Φ = Φ₀ := by funext z; simp only [hΦ, h4, neg_zero]; simp [ee]
    rw [h5]; exact E₀
  refine ⟨Φ, p, E, hp, hRp, hγ0, ?_, hsym⟩
  -- the critical angle in `(0, 1/N)`
  obtain ⟨b, t₀, T⟩ := D.exists_sectors hlam hn hm hS hMS.crit
  have hpc : ∀ j : ZMod (2 * q + m), gam Φ (t₀ + ang (2 * q + m) j) ≠ p := fun j e => by
    have hc : (p : ℂ) ∈ Crit lam (2 * q) m := (D.crit_iff hlam hn hm T.crit₀ _).2 ⟨j, e.symm⟩
    refine lemma_2_8 hlam (by omega) hm (fun c hc => frontier_Bas_subset hlam hn hm (hMS.crit c hc)) hc hc (k := 1) le_rfl ?_
    rw [iterate_one, Rhat_coe (by exact_mod_cast hp0.ne'), hRp]
  obtain ⟨i, s, hs0, hs1, hi⟩ := angle_decomp (2 * q + m) t₀ 0
  have hs0' : 0 < s := lt_of_le_of_ne hs0 fun e => hpc i (by rw [← hγ0, hi, ← e]; simp)
  set θ₀ : ℝ := 1 / (2 * q + m : ℕ) - s with hθ₀
  have h0 : θ₀ ∈ Ioo (0 : ℝ) (1 / (2 * q + m : ℕ)) := ⟨by linarith, by linarith⟩
  have hθj : (θ₀ : UnitAddCircle) = t₀ + ang (2 * q + m) (i + 1) := by
    rw [hθ₀, AddCircle.coe_sub, ← ang_one', ang_add]
    have : (s : UnitAddCircle) = -(t₀ + ang (2 * q + m) i) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hi.symm
    rw [this]; abel
  have hc : gam Φ θ₀ ∈ Crit lam (2 * q) m := (D.crit_iff hlam hn hm T.crit₀ _).2 ⟨i + 1, by rw [hθj]⟩
  set I := T.input D hlam hn hm hS hMS.crit with hI
  have P := T.planeInput D hlam hn hm hS hMS.crit
  set A := I.toAngleData hlam hn hm with hA
  have H := I.plane hlam hn hm P
  have : PreconnectedSpace (Julia lam (2 * q) m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have hγ : ∀ θ, ((A.γ θ : Julia lam (2 * q) m) : Sph) = gam Φ θ := fun θ => rfl
  obtain ⟨α, hα⟩ : ∃ α, A.γ 0 ∈ range (A.g α) := by obtain ⟨j, hj⟩ := A.cover (A.γ 0); exact ⟨j, _, hj⟩
  have hcrit : A.c (α + 1) = A.γ (θ₀ : UnitAddCircle) := A.crit_next hNr hα h0 hθj
  -- complex conjugation
  have hbas := refl_mem_basin (lam := lam) (n := 2 * q) (m := m) hreal (u := 1) norm_one (one_pow _)
  have hJ := homeo_Julia hbas
  let τ : Julia lam (2 * q) m ≃ₜ Julia lam (2 * q) m := (refl 1 norm_one).subtype fun x => (hJ x).symm
  have hτ : ∀ (x : Julia lam (2 * q) m) (z : ℂ), (x : Sph) = z → ((τ x : Julia lam (2 * q) m) : Sph) = ((conj z : ℂ) : Sph) := fun x z hx => by
    change refl 1 norm_one (x : Sph) = _
    rw [hx, refl_coe, one_mul]
  obtain ⟨σ, hσ⟩ := pieces_canonical H H τ
  have hτ0 : τ (A.γ 0) = A.γ 0 := Subtype.ext (by rw [hτ _ p (by rw [hγ, hγ0]), conj_ofReal, hγ, hγ0])
  have hact : act σ α = α := by
    by_contra hne
    have h1 : A.γ 0 ∈ range (A.g (act σ α)) := by
      have : A.γ 0 ∈ τ '' range (A.g α) := ⟨_, hα, hτ0⟩
      have h2 := hσ α
      change τ '' range (A.g α) = range (A.g (act σ α)) at h2
      rwa [h2] at this
    have h3 : ∃ j, A.γ 0 = A.c j := by
      rcases common_point (S := A.toSystem) hne h1 hα with ⟨-, e⟩ | ⟨-, e⟩ <;> exact ⟨_, e⟩
    obtain ⟨j, hj⟩ := h3
    refine hpc j ?_
    have := congrArg Subtype.val hj
    rw [hγ, hγ0] at this
    exact (coe_injective this).symm
  have hω0 := omega_ne_zero (2 * q + m)
  have hωc : omega (2 * q + m) * conj (omega (2 * q + m)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, (omega_prim hN).norm'_eq_one hN]; simp
  set c := gam Φ θ₀ with hcdef
  have hc0 : c ≠ 0 := crit_ne_zero hlam (by omega) hm hc
  have e1 : ((A.c (α + 1) : Julia lam (2 * q) m) : Sph) = c := by rw [hcrit, hγ]
  have e2 : ((A.c α : Julia lam (2 * q) m) : Sph) = (((omega (2 * q + m))⁻¹ * c : ℂ) : Sph) := by
    have h1 : gam Φ (A.θ₀ + ang (2 * q + m) (α + 1)) = c := coe_injective e1
    rw [ang_add, ← add_assoc, ang_one', D.rot_gam hlam hn hm] at h1
    change ((gam Φ (A.θ₀ + ang (2 * q + m) α) : ℂ) : Sph) = _
    rw [← h1, inv_mul_cancel_left₀ hω0]
  have hcor := crit_image (S := A.toSystem) (S' := A.toSystem) τ hσ α
  have key : omega (2 * q + m) * conj c = c := by
    have e3 := hτ _ _ e2
    rcases σ with ⟨_ | _, r⟩
    · have : cor (false, r) α = α + 1 := by
        have h1 : act (false, r) α = α := hact
        simp only [cor, Bool.false_eq_true, if_false, h1]
      rw [this] at hcor
      have h2 : ((A.c (α + 1) : Julia lam (2 * q) m) : Sph) = ((conj ((omega (2 * q + m))⁻¹ * c) : ℂ) : Sph) := by rw [← e3]; exact congrArg Subtype.val hcor.symm
      rw [e1] at h2
      have h3 := coe_injective h2
      rw [map_mul, map_inv₀] at h3
      have h4 : conj (omega (2 * q + m)) ≠ 0 := by simpa using hω0
      have h5 : (conj (omega (2 * q + m)))⁻¹ = omega (2 * q + m) := inv_eq_of_mul_eq_one_left hωc
      rw [h5] at h3; exact h3.symm
    · -- the conjugation would fix all critical points
      exfalso
      have hr : r = 0 := by have h1 : α + r = α := hact; exact left_eq_add.1 h1.symm
      have e4 := hτ _ _ e1
      have hcor' := crit_image (S := A.toSystem) (S' := A.toSystem) τ hσ (α + 1)
      have h1 : ∀ j, cor (true, r) j = j := fun j => by simp [cor, act, hr]
      rw [h1] at hcor hcor'
      have h2 : ((((omega (2 * q + m))⁻¹ * c : ℂ)) : Sph) = ((conj ((omega (2 * q + m))⁻¹ * c) : ℂ) : Sph) := by rw [← e3, ← e2]; exact congrArg Subtype.val hcor.symm
      have h3 : ((c : ℂ) : Sph) = ((conj c : ℂ) : Sph) := by rw [← e4, ← e1]; exact congrArg Subtype.val hcor'.symm
      have h2 := coe_injective h2
      have h3 := coe_injective h3
      have h5 : (conj (omega (2 * q + m)))⁻¹ = omega (2 * q + m) := inv_eq_of_mul_eq_one_left hωc
      rw [map_mul, map_inv₀, h5, ← h3] at h2
      have h6 := mul_right_cancel₀ hc0 h2
      have h7 : omega (2 * q + m) ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← h6]; exact inv_mul_cancel₀ hω0
      have := Nat.le_of_dvd (by norm_num) ((omega_prim hN).dvd_of_pow_eq_one 2 h7)
      omega
  -- the first critical point in the explicit form
  obtain ⟨s', hs', hsl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ (2 * q + m) = m * l / (2 * q : ℕ) := by
    refine ⟨(m * l / (2 * q : ℕ)) ^ ((2 * q + m : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
    exact Real.rpow_inv_natCast_pow (by positivity) hN
  obtain ⟨hc1, hc2⟩ := crit_value_real (q := q) hq hm hs' hsl 0
  set c₀ : ℂ := s' * Complex.exp (Real.pi * Complex.I * (2 * (0 : ℕ) + 1) / (2 * q + m : ℕ)) with hc₀
  have hx : ((2 * q + m : ℕ) : ℝ) / m * s' ^ (2 * q) = p := by
    refine huniq _ (by positivity) ?_
    have := (fixed_iff_lamstar (n := 2 * q) (m := m) hn hm hs' hsl).2 hl.symm
    have e : (((2 * q : ℕ) : ℝ) + m) / m * s' ^ (2 * q) = ((2 * q + m : ℕ) : ℝ) / m * s' ^ (2 * q) := by push_cast; ring
    rwa [e] at this
  rw [hx, ← hlaml] at hc2
  rw [← hlaml] at hc1
  have hc00 : c₀ ≠ 0 := crit_ne_zero hlam (by omega) hm hc1
  have key₀ : omega (2 * q + m) * conj c₀ = c₀ := by
    have h1 : omega (2 * q + m) = Complex.exp (2 * (Real.pi * Complex.I * (2 * (0 : ℕ) + 1) / (2 * q + m : ℕ))) := by rw [omega]; congr 1; push_cast; ring
    rw [hc₀, map_mul, conj_ofReal, ← Complex.exp_conj, h1, mul_left_comm, ← Complex.exp_add]
    congr 2
    have : conj ((Real.pi : ℂ) * Complex.I * (2 * (0 : ℕ) + 1) / (2 * q + m : ℕ)) = -((Real.pi : ℂ) * Complex.I * (2 * (0 : ℕ) + 1) / (2 * q + m : ℕ)) := by
      rw [map_div₀, map_mul, map_mul, conj_I, conj_ofReal, map_natCast]
      have : conj (2 * ((0 : ℕ) : ℂ) + 1) = 2 * ((0 : ℕ) : ℂ) + 1 := by simp
      rw [this]; ring
    rw [this]; ring
  -- `c = ± c₀`
  set w := c / c₀ with hw
  have hcw : c = w * c₀ := (div_mul_cancel₀ _ hc00).symm
  have hwN : w ^ (2 * q + m) = 1 := by
    have a1 : c ^ (2 * q + m) = _ := hc
    have a2 : c₀ ^ (2 * q + m) = _ := hc1
    rw [hw, div_pow, a1, ← a2, div_self (pow_ne_zero _ hc00)]
  have hwr : conj w = w := by
    rw [hw, map_div₀, div_eq_div_iff (by simpa using hc00) hc00]
    apply mul_left_cancel₀ hω0
    linear_combination c₀ * key - c * key₀
  have hw2 : w ^ 2 = 1 := by
    have : w * conj w = 1 := by rw [mul_conj, normSq_eq_norm_sq, norm_eq_one_of_pow_eq_one hwN hN]; simp
    rw [hwr] at this; rw [pow_two, this]
  have hw0 : w ≠ 0 := div_ne_zero hc0 hc00
  have hval : R lam (2 * q) m c = omega (2 * q + m) ^ q * p := by
    rw [hcw, R_rot hw0 hwN, hc2, pow_mul, hw2, one_pow, one_mul]; congr 2; ring
  -- the angle
  have hang : (((2 * q : ℕ) : ℝ) * θ₀ : ℝ) = ((q / (2 * q + m : ℕ) : ℝ) : ℝ) := by
    have h1 : ((((2 * q : ℕ) : ℝ) * θ₀ : ℝ) : UnitAddCircle) = ((q / (2 * q + m : ℕ) : ℝ) : UnitAddCircle) := by
      apply D.gam_inj hlam hn hm hS
      have h2 := rot_iterate (D.rot_gam hlam hn hm) q 0
      rw [zero_add, hγ0] at h2
      rw [h2, ← hval, hcdef, D.R_gam hlam hn hm, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have h3 := coe_small (x := ((2 * q : ℕ) : ℝ) * θ₀ - q / (2 * q + m : ℕ)) (by rw [AddCircle.coe_sub, h1, sub_self])
    have h4 : (q : ℝ) / (2 * q + m : ℕ) < 1 := by rw [div_lt_one hNr]; push_cast; have : (0 : ℝ) < m := by exact_mod_cast hm
                                                  linarith
    have h5 : ((2 * q : ℕ) : ℝ) * θ₀ < 1 := by
      calc _ < ((2 * q : ℕ) : ℝ) * (1 / (2 * q + m : ℕ)) := mul_lt_mul_of_pos_left h0.2 (by exact_mod_cast (by omega : 0 < 2 * q))
        _ ≤ 1 := by rw [mul_one_div, div_le_one hNr]; exact_mod_cast Nat.le_add_right _ _
    have h6 : 0 < ((2 * q : ℕ) : ℝ) * θ₀ := mul_pos (by exact_mod_cast (by omega : 0 < 2 * q)) h0.1
    have h7 : 0 < (q : ℝ) / (2 * q + m : ℕ) := div_pos hq0 hNr
    linarith [h3 (by linarith) (by linarith)]
  have hfin : θ₀ = 1 / (2 * (2 * q + m : ℕ)) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    rw [Nat.cast_mul, Nat.cast_ofNat] at hang
    field_simp at hang ⊢; linear_combination hang
  rw [← hfin]; exact hc

end Gasket
