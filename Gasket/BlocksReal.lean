import Gasket.RealMap
import Gasket.Conformal

/-!
# The real maps in blocks (Lemma 8.2, Lemma 8.3, Lemma 8.4, Proposition 8.5)

`prop_8_5_block2` is Block 2 in the proof of Proposition 8.5, and so on. `Φ` is `u ↦ φ⁻¹(1/u)` on the closed unit disc, extended to the boundary, so that `gam Φ θ = γ(θ)`.
-/

namespace Gasket.BlocksReal

open Complex ComplexConjugate Function Set Filter Topology
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ} {l : ℝ}

/-- (G) is preserved when the parameter is turned: `u^{N(n-1)} = 1` and `μ = λu^N` -/
theorem hypG_turn (hn : 2 ≤ n) {u : ℂ} (hu : u ^ ((n + m) * (n - 1)) = 1) (h : HypG lam n m) : HypG (lam * u ^ (n + m)) n m := by
  have hu0 := unit_ne hn hu
  have h1 := (image_turn (lam := lam) hn hu).1
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [← h1]
    refine ⟨_, h.crit _ (crit_turn hn hu hc), ?_⟩
    rw [rotH_apply, rot_coe, mul_inv_cancel_left₀ hu0]
  · have := h.lc
    rw [← h1]
    exact ((rotH u hu0).image (frontier (Bas lam n m))).symm.isOpenEmbedding.locallyConnectedSpace

/-- parameters with the same power `λ^{n-1}` arise from each other by turning -/
theorem turn_params {mu : ℂ} (hlam : lam ≠ 0) (hn : 2 ≤ n) (h : mu ^ (n - 1) = lam ^ (n - 1)) :
    ∃ u : ℂ, u ^ ((n + m) * (n - 1)) = 1 ∧ mu = lam * u ^ (n + m) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (mu / lam) (show 0 < n + m by omega)
  exact ⟨u, by rw [pow_mul, hu, div_pow, h, div_self (pow_ne_zero _ hlam)], by rw [hu, mul_div_cancel₀ _ hlam]⟩

/-- under (G) the normalised coordinate extends continuously to the boundary -/
theorem exists_coord (hB : Boettcher) (hC : Caratheodory) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG lam n m) : ∃ Φ, HolCoord lam n m Φ := by
  obtain ⟨f, h1, h2, h0, hlim, himg, hconj⟩ := boettcher_disc hB hlam hn hm h.crit
  obtain ⟨hWo, hWB, hWf, h0cl, hbd⟩ := disc_facts hlam hn hm h1 h2 h0 himg hconj
  have hL := h.lc
  set W := f '' Metric.ball 0 1 with hW
  have hLW : LocallyConnectedSpace (frontier W) := by
    let e : frontier W → frontier (Bas lam n m) := fun z => ⟨rcp (z : ℂ), (hWf z).1 z.2⟩
    have he : IsEmbedding e := by
      have h3 : IsEmbedding fun z : frontier W => rcp ((z : ℂ) : Sph) :=
        rcp.isEmbedding.comp (isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal)
      exact h3.codRestrict _ _
    have hs : Surjective e := by
      rintro ⟨x, hx⟩
      have h4 : rcp x ≠ ∞ := fun h => by
        have : x = ((0 : ℂ) : Sph) := by rw [← rcp_rcp x, h, rcp_infty]
        exact h0cl (this ▸ frontier_subset_closure hx)
      induction hy : rcp x using OnePoint.rec with
      | infty => exact absurd hy h4
      | coe y => 
        have h5 : rcp (y : Sph) = x := by rw [← hy, rcp_rcp]
        exact ⟨⟨y, (hWf y).2 (h5 ▸ hx)⟩, Subtype.ext h5⟩
    exact (⟨he, by rw [hs.range_eq]; exact isOpen_univ⟩ : IsOpenEmbedding e).locallyConnectedSpace
  obtain ⟨F, hF, hFf⟩ := hC f h1 h2 hbd hLW
  refine ⟨_, discCoord_of_ext' hlam hn hm h1 h2 h0 himg hconj hlim hF hFf, ?_, ?_⟩
  · refine h1.congr fun z hz => ?_
    rw [rcp_rcp, low_coe, hFf hz]
  · refine hlim.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz
    rw [rcp_rcp, low_coe, hFf hz]

/-! ### Two observations -/

/-- **The half-line through a critical point** (Lemma 8.2): `R(tc) = s(t) R(c)` with `s(t) > 1` for all positive `t ≠ 1`. -/
theorem halfline (hn : 1 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc0 : c ≠ 0) (hc : c ∈ Crit lam n m) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1) :
    1 < (m * t ^ n + n * t⁻¹ ^ m) / (m + n) ∧ R lam n m (t * c) = ((m * t ^ n + n * t⁻¹ ^ m) / (m + n) : ℝ) * R lam n m c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hmn : (m + n : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < m + n).ne'
  refine ⟨?_, ?_⟩
  · rw [one_lt_div (by positivity)]
    have h1 : 1 + n * (t - 1) ≤ t ^ n := by
      have := one_add_mul_le_pow (a := t - 1) (by linarith) n; rwa [add_sub_cancel] at this
    have h2 : 1 + m * (t⁻¹ - 1) ≤ t⁻¹ ^ m := by
      have := one_add_mul_le_pow (a := t⁻¹ - 1) (by linarith [inv_pos.2 ht0]) m; rwa [add_sub_cancel] at this
    have h3 : 0 < (t - 1) + (t⁻¹ - 1) := by
      have : (t - 1) + (t⁻¹ - 1) = (t - 1) ^ 2 / t := by field_simp; ring
      rw [this]; exact div_pos (by have := sub_ne_zero.2 ht1; positivity) ht0
    have h4 := mul_pos (mul_pos hm0 hn0) h3
    nlinarith [mul_le_mul_of_nonneg_left h1 hm0.le, mul_le_mul_of_nonneg_left h2 hn0.le]
  · have hcN : c ^ (n + m) = m * lam / n := hc
    have e1 : lam = (n : ℂ) / m * (c ^ n * c ^ m) := by rw [← pow_add, hcN]; field_simp
    have hcm := pow_ne_zero m hc0
    have htm := pow_ne_zero m htC
    rw [R, R, mul_pow, mul_pow, e1]
    push_cast
    rw [inv_pow]
    field_simp


/-- **The mirror symmetry** (Lemma 8.3(a)): for real `λ` complex conjugation turns `γ(θ)` into `γ(-θ)`. So `γ(θ)` is real exactly for `θ = 0` and `θ = 1/2`. -/
theorem mirror_symmetry (hS : Schoenflies) (hl : l ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ : ℂ → Sph} (D : HolCoord (l : ℂ) n m Φ) :
    (∀ θ, gam Φ (-θ) = conj (gam Φ θ)) ∧ ∀ θ, (gam Φ θ).im = 0 ↔ θ = 0 ∨ θ = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hlam : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have h1 : ∀ θ, gam Φ (-θ) = conj (gam Φ θ) := by
    intro θ
    have E := D.mirror (by omega)
    rw [conj_ofReal] at E
    have h1 := gam_mirror (Φ := Φ) (D.coe_ne hlam hn hm) (-θ)
    rw [neg_neg] at h1
    rw [← h1]
    exact congrArg low (D.unique hlam hn hm E (by rw [mem_cb]; exact (ee_norm _).le))
  refine ⟨h1, fun θ => ?_⟩
  have h2 : (gam Φ θ).im = 0 ↔ -θ = θ := by
    rw [← conj_eq_iff_im, ← h1]; exact (D.toDiscCoord.gam_inj hlam hn hm hS).eq_iff
  rw [h2]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) 1, (x : UnitAddCircle) = θ := by
      have := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
      rw [zero_add] at this
      have h3 : θ ∈ (QuotientAddGroup.mk '' Ico (0 : ℝ) 1 : Set (AddCircle (1 : ℝ))) := by rw [this]; trivial
      exact h3
    rw [← AddCircle.coe_neg, coe_eq_iff] at h
    obtain ⟨z, hz⟩ := h
    have h3 : (z : ℝ) ≤ 0 := by linarith [hx.1]
    have h4 : (-2 : ℝ) < z := by linarith [hx.2]
    have h3' : z ≤ 0 := by exact_mod_cast h3
    have h4' : -2 < z := by exact_mod_cast h4
    obtain rfl | rfl : z = 0 ∨ z = -1 := by omega
    · left; have : x = 0 := by push_cast at hz; linarith
      rw [this]; simp
    · right; congr 1; push_cast at hz; linarith
  · rintro (rfl | rfl)
    · exact neg_zero
    · rw [← AddCircle.coe_neg, coe_eq_iff]; exact ⟨-1, by push_cast; norm_num⟩

/-- **Proposition 8.5, Block 1** (The critical angles): if `λ` is real and (G) holds, the critical angles are `1/(2N) + j/N`. -/
theorem prop_8_5_block1 (hS : Schoenflies) (hl : l ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ : ℂ → Sph} (D : HolCoord (l : ℂ) n m Φ)
    (hG : ∀ c ∈ Crit (l : ℂ) n m, (c : Sph) ∈ frontier (Bas (l : ℂ) n m)) :
    gam Φ ((1 / (2 * (n + m : ℕ)) : ℝ) : UnitAddCircle) ∈ Crit (l : ℂ) n m ∧
    ∀ z, z ∈ Crit (l : ℂ) n m ↔ ∃ j : ℕ, z = gam Φ (((2 * j + 1) / (2 * (n + m : ℕ)) : ℝ) : UnitAddCircle) := by
  have hlam : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hN : n + m ≠ 0 := by omega
  have : NeZero (n + m) := ⟨hN⟩
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have D' := D.toDiscCoord
  have inj := D'.gam_inj hlam hn hm hS
  obtain ⟨θ₀, h0, hc⟩ := exists_angle hlam hn hm hG D'
  have hc' : gam Φ (-(θ₀ : UnitAddCircle)) ∈ Crit (l : ℂ) n m := by
    rw [(mirror_symmetry hS hl hn hm D).1]
    have := (crit_mirror (lam := (l : ℂ)) (n := n) (m := m)).2 hc
    rwa [conj_ofReal] at this
  obtain ⟨j, hj⟩ := (D'.crit_iff hlam hn hm hc _).1 hc'
  have h1 := inj hj
  rw [ang, ← AddCircle.coe_neg, ← AddCircle.coe_add, coe_eq_iff] at h1
  obtain ⟨z, hz⟩ := h1
  have h2 : θ₀ * (n + m : ℕ) * 2 = ((-(j.val : ℤ) - z * (n + m : ℕ) : ℤ) : ℝ) := by
    push_cast; push_cast at hz hNr; field_simp at hz; linarith
  have h3 : 0 < θ₀ * (n + m : ℕ) := mul_pos h0.1 hNr
  have h4 : θ₀ * (n + m : ℕ) < 1 := (lt_div_iff₀ hNr).1 h0.2
  have h5 : (-(j.val : ℤ) - z * (n + m : ℕ) : ℤ) = 1 := by
    have a1 : (0 : ℝ) < ((-(j.val : ℤ) - z * (n + m : ℕ) : ℤ) : ℝ) := by rw [← h2]; linarith
    have a2 : ((-(j.val : ℤ) - z * (n + m : ℕ) : ℤ) : ℝ) < 2 := by rw [← h2]; linarith
    have a1' : 0 < (-(j.val : ℤ) - z * (n + m : ℕ) : ℤ) := by exact_mod_cast a1
    have a2' : (-(j.val : ℤ) - z * (n + m : ℕ) : ℤ) < 2 := by exact_mod_cast a2
    omega
  have h6 : θ₀ = 1 / (2 * (n + m : ℕ)) := by rw [h5] at h2; push_cast at h2 ⊢; push_cast at hNr; field_simp; linarith
  rw [h6] at hc
  refine ⟨hc, fun z => ?_⟩
  have hrot : ∀ (j : ℕ) θ, gam Φ (θ + ((j / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) ^ j * gam Φ θ := rot_iterate (D'.rot_gam hlam hn hm)
  have e : ∀ j : ℕ, gam Φ (((2 * j + 1) / (2 * (n + m : ℕ)) : ℝ) : UnitAddCircle) = omega (n + m) ^ j * gam Φ ((1 / (2 * (n + m : ℕ)) : ℝ) : UnitAddCircle) := fun j => by
    rw [← hrot, ← AddCircle.coe_add]; congr 2; field_simp; ring
  constructor
  · intro hz
    obtain ⟨j, hj⟩ := (D'.crit_iff hlam hn hm hc z).1 hz
    exact ⟨j.val, by rw [hj, e, D'.gam_add_ang hlam hn hm]⟩
  · rintro ⟨j, rfl⟩
    rw [e]
    change _ ^ (n + m) = _
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, omega_pow_self hN, one_pow, one_mul]; exact hc

/-! ### The positive axis -/

/-- **The positive fixed point** (Lemma 8.4): for `λ = -ℓ < 0` there is exactly one positive fixed point `p`; `p > 1`, `R'(p) > n`, `(p, ∞) ⊆ B` and `p ∈ β`. -/
theorem posfix (hn : 2 ≤ n) (hm : 1 ≤ m) (hl : 0 < l) : ∃ p : ℝ, 1 < p ∧ R (-l : ℂ) n m p = p ∧ (∀ x : ℝ, 0 < x → R (-l : ℂ) n m x = x → x = p) ∧
    (n : ℝ) < n * p ^ (n - 1) + m * l / p ^ (m + 1) ∧ (∀ x : ℝ, p < x → ((x : ℂ) : Sph) ∈ Bas (-l : ℂ) n m) ∧ ((p : ℂ) : Sph) ∈ frontier (Bas (-l : ℂ) n m) := by
  obtain ⟨p, hp, hfix, huniq⟩ := exists_unique_fixed (n := n) (m := m) hn hl
  have hp0 : 0 < p := by linarith
  have hlam : (-l : ℂ) ≠ 0 := by simpa using hl.ne'
  have hBas : ∀ x : ℝ, p < x → ((x : ℂ) : Sph) ∈ Bas (-l : ℂ) n m := fun x hx => real_Bas hn hl hp hfix hx
  refine ⟨p, hp, by rw [R_real, hr, hfix], fun x hx h => huniq x hx ?_, multiplier_gt hn hm hl hp, hBas, ?_⟩
  · rw [R_real] at h; exact_mod_cast h
  · rw [(isOpen_Bas hlam hn hm).frontier_eq]
    refine ⟨?_, fun h1 => ?_⟩
    · have h5 : Tendsto (fun t : ℝ => ((t : ℂ) : Sph)) (𝓝[>] p) (𝓝 ((p : ℂ) : Sph)) :=
        ((continuous_coe.comp continuous_ofReal).tendsto p).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto h5 (eventually_nhdsWithin_of_forall fun t ht => hBas t ht)
    · have h2 := p_notMem (n := n) (m := m) hn hp0 hfix 0
      rw [pow_zero, one_mul] at h2
      exact h2 (connectedComponentIn_subset _ _ h1)

/-- **The ray `0`** (Lemma 8.4): let `n` be even and `λ = -ℓ < 0`. Then `γ(0) = p`, and `γ(j/N) = ω^j p`. -/
theorem rayzero (hS : Schoenflies) (hn : 2 ≤ n) (hm : 1 ≤ m) (he : Even n) (hl : 0 < l) {Φ : ℂ → Sph} (D : HolCoord ((-l : ℝ) : ℂ) n m Φ) {p : ℝ}
    (hp : 0 < p) (hfix : R ((-l : ℝ) : ℂ) n m p = p) :
    gam Φ 0 = p ∧ ∀ j : ℕ, gam Φ ((j / (n + m : ℕ) : ℝ) : UnitAddCircle) = omega (n + m) ^ j * p := by
  have hl' : (-l : ℝ) ≠ 0 := by linarith
  have hlam : ((-l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl'
  have D' := D.toDiscCoord
  have hN : n + m ≠ 0 := by omega
  have e : ((-l : ℝ) : ℂ) = (-l : ℂ) := by push_cast; rfl
  obtain ⟨p', -, h1, h2, -, -, h3⟩ := posfix (m := m) hn hm hl
  obtain rfl : p = p' := h2 p hp (by rw [← e]; exact hfix)
  rw [← e, ← D'.range_gam hlam hn hm] at h3
  obtain ⟨t, ht⟩ := h3
  have ht : gam Φ t = p := coe_injective ht
  have h4 : n • t = t := D'.gam_inj hlam hn hm hS (by rw [← D'.R_gam hlam hn hm, ht, hfix])
  have h0 : gam Φ 0 = p := by
    rcases (mirror_symmetry hS hl' hn hm D).2 t |>.1 (by rw [ht, ofReal_im]) with rfl | rfl
    · exact ht
    · exfalso
      obtain ⟨q, rfl⟩ := he.two_dvd
      rw [← AddCircle.coe_nsmul, coe_eq_iff] at h4
      obtain ⟨z, hz⟩ := h4
      rw [nsmul_eq_mul] at hz; push_cast at hz
      have : (2 * (q : ℤ) - 1 - 2 * z : ℤ) = 0 := by
        have : (2 * (q : ℝ) - 1 - 2 * z) = 0 := by linarith
        exact_mod_cast this
      omega
  refine ⟨h0, fun j => ?_⟩
  have := rot_iterate (D'.rot_gam hlam hn hm) j 0
  rwa [zero_add, h0] at this

/-- **The excluded parameters** (Lemma 8.3(b)): (G) fails for `λ > 0`, and for all real `λ` if `n` is odd. -/
theorem excluded (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hl : l ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG (l : ℂ) n m) : l < 0 ∧ Even n := by
  have pos : ∀ l : ℝ, 0 < l → ¬ HypG (l : ℂ) n m := by
    intro l hl h
    have hlam : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hN : n + m ≠ 0 := by omega
    obtain ⟨Φ, D⟩ := exists_coord hB hC hlam hn hm h
    have D' := D.toDiscCoord
    have inj := D'.gam_inj hlam hn hm hS
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    -- the positive critical point
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ (n + m) = m * l / n :=
      ⟨(m * l / n) ^ ((n + m : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by positivity) hN⟩
    have hcr : (c : ℂ) ∈ Crit (l : ℂ) n m := by change (c : ℂ) ^ (n + m) = _; exact_mod_cast hc
    have nofix : R (l : ℂ) n m c ≠ c := fun e => by
      refine lemma_2_8 hlam (by omega) hm (fun c hc => frontier_Bas_subset hlam hn hm (h.crit c hc)) hcr hcr (k := 1) le_rfl ?_
      rw [iterate_one, Rhat_coe (by exact_mod_cast hc0.ne'), e]
    obtain ⟨t, ht⟩ : ∃ t, gam Φ t = c := by
      have := h.crit c hcr
      rw [← D'.range_gam hlam hn hm] at this; obtain ⟨t, ht⟩ := this; exact ⟨t, coe_injective ht⟩
    have hR : ∀ x : ℝ, R (l : ℂ) n m x = ((x ^ n + l / x ^ m : ℝ) : ℂ) := fun x => by rw [R]; push_cast; rfl
    -- the value `R(c)` is the fixed point `γ(0)`
    have hv : R (l : ℂ) n m c = gam Φ 0 := by
      have h1 : (gam Φ (n • t)).im = 0 := by rw [← D'.R_gam hlam hn hm, ht, hR, ofReal_im]
      rcases (mirror_symmetry hS hl.ne' hn hm D).2 t |>.1 (by rw [ht, ofReal_im]) with rfl | rfl
      · exact absurd (by rw [← ht, D'.R_gam hlam hn hm, smul_zero]) nofix
      · rcases (mirror_symmetry hS hl.ne' hn hm D).2 _ |>.1 h1 with h2 | h2
        · rw [← h2, ← D'.R_gam hlam hn hm, ht]
        · exact absurd (by rw [← ht, D'.R_gam hlam hn hm, h2]) nofix
    set p : ℝ := c ^ n + l / c ^ m with hp
    have hp0 : 0 < p := by positivity
    have hfix : R (l : ℂ) n m p = p := by
      have : (p : ℂ) = gam Φ 0 := by rw [← hv, hR]
      rw [this, D'.R_gam hlam hn hm, smul_zero]
    -- the minimum of `R` on the positive axis is attained only at `c`
    have hpc : p = c := by
      by_contra hne
      have hcrc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      obtain ⟨hs, h1⟩ := halfline (t := p / c) (by omega) hm hcrc hcr (div_pos hp0 hc0) (by rwa [Ne, div_eq_one_iff_eq hc0.ne'])
      rw [show ((p / c : ℝ) : ℂ) * c = p by push_cast; field_simp, hfix, hR, ← hp] at h1
      have h2 := ofReal_injective (h1.trans (ofReal_mul _ _).symm)
      nlinarith
    apply nofix; rw [hR, ← hp, hpc]
  have hneg : l < 0 := lt_of_le_of_ne (not_lt.1 fun h' => pos l h' h) hl
  refine ⟨hneg, ?_⟩
  by_contra he
  have ho := Nat.not_even_iff_odd.1 he
  have hodd : Even (n - 1) := by obtain ⟨k, rfl⟩ := ho; exact ⟨k, by omega⟩
  have hlam : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  obtain ⟨u, hu, e⟩ := turn_params (mu := ((-l : ℝ) : ℂ)) (m := m) hlam hn (by push_cast; rw [hodd.neg_pow])
  exact pos (-l) (by linarith) (by rw [e]; exact hypG_turn hn hu h)

/-! ### One equation -/

/-- **Proposition 8.5, Block 2** (Critical values and the fixed point p₊): let `n = 2q` and `λ = -ℓ < 0` with the positive fixed point `p`. All critical values have the form `ω^j p` exactly if `λ = λ_*`. -/
theorem prop_8_5_block2 {q : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) {p : ℝ} (hl : 0 < l) (hp : 0 < p) (hfix : R (-l : ℂ) (2 * q) m p = p) :
    (∀ c ∈ Crit (-l : ℂ) (2 * q) m, ∃ j : ℕ, R (-l : ℂ) (2 * q) m c = omega (2 * q + m) ^ j * p) ↔ -l = lamstar (2 * q) m (by omega) hm :=
  all_critical_values_iff hq hm hl hp (by rw [R_real] at hfix; exact_mod_cast hfix)

/-- the number `y_*`: the equation `m y^N = N y^m + n` has exactly one positive solution -/
theorem prop_8_5_block2_ystar (hn : 1 ≤ n) (hm : 1 ≤ m) : ∃! y : ℝ, 0 < y ∧ (m : ℝ) * y ^ (n + m) = (n + m) * y ^ m + n := by
  obtain ⟨y, h1, -, h2⟩ := exists_unique_ystar hn hm
  exact ⟨y, h1, fun z hz => h2 z hz.1 hz.2⟩

/-- **Proposition 8.5, Block 3** (At most one parameter): a real parameter with (G) is `λ_*`, and `n` is even. -/
theorem prop_8_5_block3 (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hl : l ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG (l : ℂ) n m) :
    Even n ∧ l = lamstar n m (by omega) hm := by
  obtain ⟨hneg, he⟩ := excluded hB hC hS hl hn hm h
  refine ⟨he, ?_⟩
  obtain ⟨q, rfl⟩ := he.two_dvd
  obtain ⟨k, rfl⟩ : ∃ k, l = -k := ⟨-l, by ring⟩
  have hk : 0 < k := by linarith
  have hN : 2 * q + m ≠ 0 := by omega
  have hNr : (0 : ℝ) < (2 * q + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlam : ((-k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  have e : ((-k : ℝ) : ℂ) = (-k : ℂ) := by push_cast; rfl
  obtain ⟨Φ, D⟩ := exists_coord hB hC hlam hn hm h
  obtain ⟨p, hp, h1, -⟩ := posfix (m := m) hn hm hk
  obtain ⟨-, h2⟩ := rayzero hS hn hm (even_two_mul q) hk D (p := p) (by linarith) (by rw [e]; exact h1)
  refine (prop_8_5_block2 (by omega) hm hk (by linarith) h1).1 fun c hc => ?_
  rw [← e] at hc ⊢
  obtain ⟨j, rfl⟩ := ((prop_8_5_block1 hS hl hn hm D h.crit).2 c).1 hc
  refine ⟨2 * q * j + q, ?_⟩
  rw [D.toDiscCoord.R_gam hlam hn hm, ← h2]; congr 1
  rw [← AddCircle.coe_nsmul]; congr 1
  rw [nsmul_eq_mul]; push_cast; field_simp

/-! ### The real map exists -/

/-- **Proposition 8.5, Block 4** (R_{λ_*} is an MS map): if all critical values have the form `ω^j p` with the positive fixed point `p`, the map is an MS map. In particular `R_{λ_*}` is an MS map. -/
theorem prop_8_5_block4 (hn : 2 ≤ n) (hm : 1 ≤ m) {p : ℝ} (hl : 0 < l) (hp : 0 < p) (hfix : R (-l : ℂ) n m p = p)
    (h : ∀ c ∈ Crit (-l : ℂ) n m, ∃ j : ℕ, R (-l : ℂ) n m c = omega (n + m) ^ j * p) : IsMS (-l : ℂ) n m := by
  obtain ⟨p', h1, -, h2, -⟩ := posfix (m := m) hn hm hl
  obtain rfl := h2 p hp hfix
  exact isMS_of_values hn hm hl h1 (by rw [R_real] at hfix; exact_mod_cast hfix) h

theorem prop_8_5_block4_lamstar (hn : 2 ≤ n) (he : Even n) (hm : 1 ≤ m) : IsMS (lamstar n m (by omega) hm : ℂ) n m := isMS_lamstar hn he hm

/-- **Proposition 8.5, Block 5** (Critical angles and critical points): Proposition 8.5(a), all formulas. -/
theorem prop_8_5_block5 {q : ℕ} (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    let lam : ℂ := lamstar (2 * q) m (by omega) hm
    IsMS lam (2 * q) m ∧ IsKappa lam (2 * q) m ((1 / 2 : ℝ) : UnitAddCircle) ∧
    ∃ (Φ : ℂ → Sph) (p : ℝ), HolCoord lam (2 * q) m Φ ∧ 1 < p ∧ R lam (2 * q) m p = p ∧ (∀ x : ℝ, 0 < x → R lam (2 * q) m x = x → x = p) ∧
      (∀ j : ℕ, gam Φ ((j / (2 * q + m : ℕ) : ℝ) : UnitAddCircle) = omega (2 * q + m) ^ j * p) ∧
      (∀ z, z ∈ Crit lam (2 * q) m ↔ ∃ j : ℕ, z = gam Φ (((2 * j + 1) / (2 * (2 * q + m : ℕ)) : ℝ) : UnitAddCircle)) ∧
      (∀ j : ℕ, gam Φ (((2 * j + 1) / (2 * (2 * q + m : ℕ)) : ℝ) : UnitAddCircle) =
        ((‖(m : ℂ) * lam / (2 * q : ℕ)‖ ^ (1 / ((2 * q + m : ℕ) : ℝ)) : ℝ) : ℂ) * exp (I * Real.pi * (2 * j + 1) / (2 * q + m : ℕ))) ∧
      ∀ j : ℕ, R lam (2 * q) m (gam Φ (((2 * j + 1) / (2 * (2 * q + m : ℕ)) : ℝ) : UnitAddCircle)) = omega (2 * q + m) ^ (2 * q * j + q) * p := by
  intro lam
  have hn : 2 ≤ 2 * q := by omega
  have hneg := lamstar_neg hn hm
  have hN : 2 * q + m ≠ 0 := by omega
  have : NeZero (2 * q + m) := ⟨hN⟩
  have hNr : (0 : ℝ) < (2 * q + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlam : lam ≠ 0 := by simp only [lam]; exact_mod_cast hneg.ne
  have hMS : IsMS lam (2 * q) m := isMS_lamstar hn (even_two_mul q) hm
  obtain ⟨Φ, E⟩ := exists_holCoord_ms hB hM hNI hlam hn hm hMS.crit hMS.fin
  obtain ⟨k, hk⟩ : ∃ k, lamstar (2 * q) m (by omega) hm = -k := ⟨-lamstar (2 * q) m (by omega) hm, by ring⟩
  have hk0 : 0 < k := by linarith
  have ek : lam = (-k : ℂ) := by simp only [lam, hk]; push_cast; rfl
  have ek' : lam = ((-k : ℝ) : ℂ) := by simp only [lam, hk]
  obtain ⟨p, hp, hRp, -⟩ := posfix (m := m) hn hm hk0
  rw [← ek] at hRp
  have hγ0 : gam Φ 0 = p := (rayzero hS hn hm (even_two_mul q) hk0 (ek' ▸ E) (p := p) (by linarith) (by rw [← ek']; exact hRp)).1
  have hsym := (mirror_symmetry hS hneg.ne hn hm E).1
  have hc := (prop_8_5_block1 hS hneg.ne hn hm E hMS.crit).1
  have D := E.toDiscCoord
  set N : ℕ := 2 * q + m with hNdef
  have hp0 : 0 < p := by linarith
  have hω : omega N = exp (I * Real.pi / N) ^ 2 := by rw [omega, ← exp_nat_mul]; congr 1; push_cast; ring
  -- the points `γ(θ + j/N)`
  have hrot : ∀ (j : ℕ) θ, gam Φ (θ + ((j / N : ℝ) : UnitAddCircle)) = omega N ^ j * gam Φ θ := rot_iterate (D.rot_gam hlam hn hm)
  have hγj : ∀ j : ℕ, gam Φ ((j / N : ℝ) : UnitAddCircle) = omega N ^ j * p := fun j => by have := hrot j 0; rwa [zero_add, hγ0] at this
  set c := gam Φ ((1 / (2 * N) : ℝ) : UnitAddCircle) with hcdef
  have hcj : ∀ j : ℕ, gam Φ (((2 * j + 1) / (2 * N) : ℝ) : UnitAddCircle) = omega N ^ j * c := fun j => by
    rw [hcdef, ← hrot, ← AddCircle.coe_add]; congr 2; field_simp; ring
  have hcp : c ^ N = m * lam / (2 * q : ℕ) := hc
  have hc0 : c ≠ 0 := crit_ne_zero hlam (by omega) hm hc
  -- the argument of `c`
  have h1 : omega N * conj c = c := by
    rw [← hsym, ← pow_one (omega N), ← hrot 1, ← AddCircle.coe_neg, ← AddCircle.coe_add, hcdef]; congr 2; push_cast; field_simp; norm_num
  have him : 0 < c.im := by
    have hc1 : Continuous fun x : ℝ => (gam Φ (x : UnitAddCircle)).im :=
      continuous_im.comp ((D.gam_cont hlam hn hm).comp continuous_quotient_mk')
    have hne : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), (gam Φ (x : UnitAddCircle)).im ≠ 0 := by
      intro x hx h0
      have h2 := D.gam_inj hlam hn hm hS ((hsym x).trans (conj_eq_iff_im.2 h0))
      rw [← AddCircle.coe_neg, coe_eq_iff] at h2
      obtain ⟨z, hz⟩ := h2
      have h3 : (z : ℝ) < 0 := by linarith [hx.1]
      have h4 : (-1 : ℝ) < z := by linarith [hx.2]
      have h3' : z < 0 := by exact_mod_cast h3
      have h4' : -1 < z := by exact_mod_cast h4
      omega
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
    have a1 : (1 / N : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by positivity, by rw [one_div_lt_one_div hNr (by norm_num)]; linarith⟩
    have a2 : (1 / (2 * N) : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by positivity, by rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith⟩
    have h5 : 0 < (gam Φ ((1 / N : ℝ) : UnitAddCircle)).im := by
      have := hγj 1
      rw [Nat.cast_one, pow_one] at this
      rw [this, im_mul_ofReal, omega, show (2 * Real.pi * I / N : ℂ) = ((2 * Real.pi / N : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im]
      refine mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) hp0
      rw [div_lt_iff₀ hNr]; nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hN3 Real.pi_pos.le]
    by_contra h6
    have h7 : (0 : ℝ) ∈ (fun x : ℝ => (gam Φ (x : UnitAddCircle)).im) '' Ioo (0 : ℝ) (1 / 2) :=
      (isPreconnected_Ioo.image _ hc1.continuousOn).ordConnected.out ⟨_, a2, rfl⟩ ⟨_, a1, rfl⟩ ⟨not_lt.1 h6, h5.le⟩
    obtain ⟨x, hx, hx0⟩ := h7
    exact hne x hx hx0
  set e := exp (I * Real.pi / N) with he
  have he0 : e ≠ 0 := exp_ne_zero _
  have hee : e = exp (((Real.pi / N : ℝ) : ℂ) * I) := by rw [he]; congr 1; push_cast; ring
  have heim : 0 < e.im := by
    rw [hee, exp_ofReal_mul_I_im]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hNr]; nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 3 ≤ N) : (3 : ℝ) ≤ N) Real.pi_pos.le]
  have h2 : c = (‖c‖ : ℂ) * e := by
    have h3 : c * c = ((‖c‖ : ℂ) * e) * ((‖c‖ : ℂ) * e) := by
      have h4 : c * conj c = (‖c‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
      calc c * c = (omega N * conj c) * c := by rw [h1]
        _ = omega N * (c * conj c) := by ring
        _ = _ := by rw [h4, hω]; ring
    rcases mul_self_eq_mul_self_iff.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, neg_im, im_ofReal_mul] at him
      have := mul_nonneg (norm_nonneg c) heim.le
      linarith
  have hnorm : ‖c‖ = ‖(m : ℂ) * lam / (2 * q : ℕ)‖ ^ (1 / (N : ℝ)) := by
    rw [← hcp, norm_pow, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hN]
  have hMS : IsMS lam (2 * q) m := isMS_lamstar hn (even_two_mul q) hm
  refine ⟨hMS, ⟨Φ, _, D, hc, ?_⟩, Φ, p, E, hp, hRp, ?_, hγj, fun z => ?_, fun j => ?_, fun j => ?_⟩
  · rw [← AddCircle.coe_nsmul, coe_eq_iff]
    refine ⟨-((q : ℤ) - 1), ?_⟩
    rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    change (1 / 2 : ℝ) = (N : ℝ) * _ * (1 / (2 * (N : ℝ))) + _
    push_cast; field_simp; ring
  · intro x hx hRx
    obtain ⟨p', -, -, h4⟩ := exists_unique_fixed (n := 2 * q) (m := m) hn (l := -lamstar (2 * q) m (by omega) hm) (by linarith)
    have hreal : ∀ y : ℝ, R lam (2 * q) m y = y → y ^ (2 * q) - -lamstar (2 * q) m (by omega) hm / y ^ m = y := by
      intro y hy
      have : lam = -((-lamstar (2 * q) m (by omega) hm : ℝ) : ℂ) := by simp only [lam]; push_cast; ring
      rw [this, R_real] at hy
      exact_mod_cast hy
    rw [h4 x hx (hreal x hRx), h4 p hp0 (hreal p hRp)]
  · constructor
    · intro hz
      obtain ⟨j, hj⟩ := (D.crit_iff hlam hn hm hc z).1 hz
      refine ⟨j.val, ?_⟩
      rw [hj, hcj, D.gam_add_ang hlam hn hm]
    · rintro ⟨j, rfl⟩
      change _ ^ N = _
      rw [hcj, mul_pow, ← pow_mul, mul_comm j, pow_mul, omega_pow_self hN, one_pow, one_mul]; exact hcp
  · rw [hcj, h2, hnorm, hω, ← pow_mul, mul_left_comm, he, ← exp_nat_mul, ← exp_add]
    congr 2; push_cast; ring
  · rw [D.R_gam hlam hn hm, ← hγj]
    congr 1
    rw [← AddCircle.coe_nsmul]; congr 1
    rw [nsmul_eq_mul]; push_cast; field_simp

/-- **Proposition 8.5, Block 6** (Closed forms) -/
theorem prop_8_5_block6 : (∀ {m : ℕ} (hm : 1 ≤ m), lamstar (2 * m) m (by omega) hm = -2 * ((2 : ℝ) ^ (1 / (m : ℝ)) / 3) ^ (3 * (m : ℝ) / (2 * m - 1))) ∧
    (∀ {n : ℕ} (hn : 2 ≤ n), lamstar n n (by omega) (by omega) = -((1 + √2) / 2 ^ n) ^ (2 / ((n : ℝ) - 1))) ∧
    lamstar 2 1 (by norm_num) (by norm_num) = -16 / 27 ∧ lamstar 4 2 (by norm_num) (by norm_num) = -4 / 9 ∧
    lamstar 2 2 (by norm_num) (by norm_num) = -(3 + 2 * √2) / 16 :=
  ⟨fun hm => lamstar_two_mul hm, fun hn => lamstar_self hn, lamstar_2_1, lamstar_4_2, lamstar_2_2⟩

end Gasket.BlocksReal
