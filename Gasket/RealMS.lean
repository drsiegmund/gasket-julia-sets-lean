import Gasket.Final
import Gasket.RealParam

/-!
# Proposition 8.5: the real MS maps

For every even `n` and every `m ≥ 1` the map `R_{λ_*,n,m}` is an MS map, and `λ_*` is the only real parameter with (G). The first part uses
no theorem from a textbook. So the hypothesis `IsMS` of the theorems in `Gasket/Final.lean` can be satisfied;
that `HypG` holds for this map follows with `lemma_2_7`, which uses theorems from textbooks.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

variable {n m : ℕ}

/-- a half-line in the basin, ending at `∞`, lies in `B` -/
theorem ray_Bas {lam z : ℂ} (hz : z ≠ 0) {p : ℝ} (h : ∀ t : ℝ, p < t → ((t * z : ℂ) : Sph) ∈ basin lam n m) {t : ℝ} (ht : p < t) :
    ((t * z : ℂ) : Sph) ∈ Bas lam n m := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  let f : ℝ → Sph := fun t => ((t * z : ℂ) : Sph)
  have hf : Continuous f := continuous_coe.comp (by fun_prop)
  have h1 : IsPreconnected (f '' Ioi p) := isPreconnected_Ioi.image _ hf.continuousOn
  have h2 : Tendsto f atTop (𝓝 ∞) := by
    refine tendsto_coe_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    have : (fun t : ℝ => ‖(t * z : ℂ)‖) = fun t => |t| * ‖z‖ := by ext t; rw [norm_mul, norm_real, Real.norm_eq_abs]
    rw [this]; exact tendsto_abs_atTop_atTop.atTop_mul_const hz'
  have h3 : ∞ ∈ closure (f '' Ioi p) :=
    mem_closure_of_tendsto h2 ((eventually_gt_atTop p).mono fun t ht => ⟨t, ht, rfl⟩)
  have h4 : IsPreconnected (insert ∞ (f '' Ioi p)) :=
    h1.subset_closure (subset_insert _ _) (insert_subset h3 subset_closure)
  exact h4.subset_connectedComponentIn (mem_insert _ _) (insert_subset infty_mem_basin (by rintro _ ⟨t, ht, rfl⟩; exact h t ht))
    (Or.inr ⟨t, ht, rfl⟩)

/-- the real map -/
noncomputable def hr (l : ℝ) (n m : ℕ) (x : ℝ) : ℝ := x ^ n - l / x ^ m

theorem R_real (l : ℝ) (x : ℝ) : R (-l : ℂ) n m x = (hr l n m x : ℂ) := by rw [R, hr]; push_cast; ring

/-- Beyond the fixed point the real map increases. -/
theorem hr_gt (hn : 2 ≤ n) {l p x : ℝ} (hl : 0 < l) (hp : 1 < p) (hfix : p ^ n - l / p ^ m = p) (hx : p < x) : x < hr l n m x := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have e : ∀ y : ℝ, y ^ n = y * y ^ (n - 1) := fun y => by rw [← pow_succ']; congr 1; omega
  have h1 : l / x ^ m ≤ l / p ^ m := by gcongr
  have h2 : p ^ (n - 1) < x ^ (n - 1) := pow_lt_pow_left₀ hx hp0.le (by omega)
  have h3 : 1 < p ^ (n - 1) := one_lt_pow₀ hp (by omega)
  have h4 : p * (p ^ (n - 1) - 1) < x * (x ^ (n - 1) - 1) := by nlinarith
  rw [e] at hfix
  rw [hr, e]
  nlinarith

/-- **Lemma 8.4**: `(p₊,∞) ⊆ B` -/
theorem real_Bas (hn : 2 ≤ n) {l p x : ℝ} (hl : 0 < l) (hp : 1 < p) (hfix : p ^ n - l / p ^ m = p) (hx : p < x) :
    ((x : ℂ) : Sph) ∈ Bas (-l : ℂ) n m := by
  have key : ∀ x : ℝ, p < x → ((x : ℂ) : Sph) ∈ basin (-l : ℂ) n m := by
    intro x hx
    have hit : ∀ k, p < (hr l n m)^[k] x := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hr_gt hn hl hp hfix ih)
    have hmono : Monotone fun k => (hr l n m)^[k] x := monotone_nat_of_le_succ fun k => by
      rw [iterate_succ_apply']; exact (hr_gt hn hl hp hfix (hit k)).le
    have hR : ∀ k, (Rhat (-l : ℂ) n m)^[k] ((x : ℂ) : Sph) = ((((hr l n m)^[k] x : ℝ) : ℂ) : Sph) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h0 : (((hr l n m)^[k] x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hit k] : 0 < (hr l n m)^[k] x).ne'
        rw [iterate_succ_apply', iterate_succ_apply', ih, Rhat_coe h0, R_real]
    have hlim : Tendsto (fun k => (hr l n m)^[k] x) atTop atTop := by
      rcases tendsto_of_monotone hmono with h | ⟨L, h⟩
      · exact h
      · exfalso
        have hL : p < L := hx.trans_le (hmono.ge_of_tendsto h 0)
        have hc : ContinuousAt (hr l n m) L := by
          unfold hr
          exact (continuousAt_id.pow n).sub (continuousAt_const.div (continuousAt_id.pow m) (pow_ne_zero _ (by simp; linarith)))
        have h1 : Tendsto (fun k => (hr l n m)^[k + 1] x) atTop (𝓝 (hr l n m L)) := by
          simp only [iterate_succ_apply']; exact hc.tendsto.comp h
        exact (hr_gt hn hl hp hfix hL).ne (tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 h) h1)
    change Tendsto _ _ _
    simp only [hR]
    refine tendsto_coe_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    simp only [norm_real, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp hlim
  have := ray_Bas (lam := (-l : ℂ)) (n := n) (m := m) (z := 1) one_ne_zero (p := p) (fun t ht => by rw [mul_one]; exact key t ht) hx
  rwa [mul_one] at this

theorem p_fixed (hn : 2 ≤ n) {l p : ℝ} (hp : 0 < p) (hfix : p ^ n - l / p ^ m = p) (j k : ℕ) :
    ∃ i : ℕ, (Rhat (-l : ℂ) n m)^[k] ((omega (n + m) ^ j * p : ℂ) : Sph) = ((omega (n + m) ^ i * p : ℂ) : Sph) := by
  induction k with
  | zero => exact ⟨j, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := ih
    have hN : n + m ≠ 0 := by omega
    have hω := pow_ne_zero i (omega_ne_zero (n + m))
    refine ⟨i * n, ?_⟩
    rw [iterate_succ_apply', hi, Rhat_coe (mul_ne_zero hω (by exact_mod_cast hp.ne')),
      R_rot hω (by rw [← pow_mul, mul_comm i, pow_mul, omega_pow_self hN, one_pow]), R_real, hr, hfix, pow_mul]

/-- the points `ω^j p₊` do not lie in the basin -/
theorem p_notMem (hn : 2 ≤ n) {l p : ℝ} (hp : 0 < p) (hfix : p ^ n - l / p ^ m = p) (j : ℕ) :
    ((omega (n + m) ^ j * p : ℂ) : Sph) ∉ basin (-l : ℂ) n m := by
  intro h
  have hN : n + m ≠ 0 := by omega
  obtain ⟨k, hk⟩ : ∃ k, (Rhat (-l : ℂ) n m)^[k] ((omega (n + m) ^ j * p : ℂ) : Sph) ∈ nbInf p :=
    ((show Tendsto _ _ _ from h).eventually ((isOpen_nbInf p).mem_nhds (infty_mem_nbInf p))).exists
  obtain ⟨i, hi⟩ := p_fixed (n := n) (m := m) hn hp hfix j k
  rw [hi, coe_mem_nbInf, norm_mul, norm_pow, (omega_prim hN).norm'_eq_one hN, one_pow, one_mul, norm_real, Real.norm_of_nonneg hp.le] at hk
  exact lt_irrefl _ hk

/-- the values of `R` on the half-line through a critical point -/
theorem R_ray (hn : 1 ≤ n) (hm : 1 ≤ m) {lam c : ℂ} (hc0 : c ≠ 0) (hc : c ∈ Crit lam n m) {t : ℝ} (ht : 1 < t) :
    ∃ s : ℝ, 1 < s ∧ R lam n m (t * c) = s * R lam n m c := by
  have ht0 : 0 < t := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hmn : (m + n : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < m + n).ne'
  refine ⟨(m * t ^ n + n * t⁻¹ ^ m) / (m + n), ?_, ?_⟩
  · rw [one_lt_div (by positivity)]
    have h1 : 1 + n * (t - 1) ≤ t ^ n := by
      have := one_add_mul_le_pow (a := t - 1) (by linarith) n; rwa [add_sub_cancel] at this
    have h2 : 1 + m * (t⁻¹ - 1) ≤ t⁻¹ ^ m := by
      have := one_add_mul_le_pow (a := t⁻¹ - 1) (by linarith [inv_pos.2 ht0]) m; rwa [add_sub_cancel] at this
    have h3 : 0 < (t - 1) + (t⁻¹ - 1) := by
      have : (t - 1) + (t⁻¹ - 1) = (t - 1) ^ 2 / t := by field_simp; ring
      rw [this]; exact div_pos (pow_pos (by linarith) 2) ht0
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

/-- **Proposition 8.5(a)**, general form: if all critical values are of the form `ω^j p₊`, then `R_{-l}` is an MS map. -/
theorem isMS_of_values (hn : 2 ≤ n) (hm : 1 ≤ m) {l p : ℝ} (hl : 0 < l) (hp : 1 < p) (hfix : p ^ n - l / p ^ m = p)
    (h : ∀ c ∈ Crit (-l : ℂ) n m, ∃ j : ℕ, R (-l : ℂ) n m c = omega (n + m) ^ j * p) : IsMS (-l : ℂ) n m := by
  have hN : n + m ≠ 0 := by omega
  have hlam : (-l : ℂ) ≠ 0 := by simpa using hl.ne'
  have hp0 : 0 < p := by linarith
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hc0 := crit_ne_zero hlam (by omega) hm hc
    obtain ⟨j, hj⟩ := h c hc
    have hωN : (omega (n + m) ^ j) ^ (n + m) = 1 := by rw [← pow_mul, mul_comm j, pow_mul, omega_pow_self hN, one_pow]
    -- the half-line beyond `c`
    have h1 : ∀ t : ℝ, 1 < t → ((t * c : ℂ) : Sph) ∈ Bas (-l : ℂ) n m := fun t ht => by
      refine ray_Bas hc0 (p := 1) (fun t ht => ?_) ht
      obtain ⟨s, hs, h2⟩ := R_ray (by omega) hm hc0 hc ht
      rw [← R_mem_basin, Rhat_coe (mul_ne_zero (by exact_mod_cast (by linarith : 0 < t).ne') hc0), h2, hj]
      have h3 := rot_mem_Bas hN hωN (real_Bas hn hl hp hfix (show p < s * p by nlinarith))
      have h4 : ((s * (omega (n + m) ^ j * p) : ℂ) : Sph) = rot (omega (n + m) ^ j) (((s * p : ℝ) : ℂ) : Sph) := by
        change _ = ((_ : ℂ) : Sph); congr 1; push_cast; ring
      rw [h4]; exact connectedComponentIn_subset _ _ h3
    rw [(isOpen_Bas hlam hn hm).frontier_eq]
    constructor
    · have h5 : Tendsto (fun t : ℝ => ((t * c : ℂ) : Sph)) (𝓝[>] 1) (𝓝 (((1 : ℝ) * c : ℂ) : Sph)) :=
        ((continuous_coe.comp (by fun_prop : Continuous fun t : ℝ => (t * c : ℂ))).tendsto 1).mono_left nhdsWithin_le_nhds
      rw [ofReal_one, one_mul] at h5
      exact mem_closure_of_tendsto h5 (eventually_nhdsWithin_of_forall fun t ht => h1 t ht)
    · intro h6
      have h7 := (R_mem_basin _).2 (connectedComponentIn_subset _ _ h6)
      rw [Rhat_coe hc0, hj] at h7
      exact p_notMem hn hp0 hfix j h7
  · have hc0 := crit_ne_zero hlam (by omega) hm hc
    obtain ⟨j, hj⟩ := h c hc
    have hf : (insert (c : Sph) ((fun i => ((omega (n + m) ^ i * p : ℂ) : Sph)) '' Iio (n + m))).Finite :=
      ((finite_Iio _).image _).insert _
    refine hf.subset ?_
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      obtain ⟨i, hi⟩ := p_fixed (n := n) (m := m) hn hp0 hfix j k
      refine Or.inr ⟨i % (n + m), Nat.mod_lt _ (by omega), ?_⟩
      beta_reduce
      rw [iterate_succ_apply, Rhat_coe hc0, hj, hi]
      congr 2
      conv_rhs => rw [← Nat.mod_add_div i (n + m), pow_add, pow_mul, omega_pow_self hN, one_pow, mul_one]

/-- `λ_* < 0` -/
theorem lamstar_neg (hn : 2 ≤ n) (hm : 1 ≤ m) : lamstar n m (by omega) hm < 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hy := (ystar_spec (n := n) (m := m) (by omega) hm).1
  rw [lamstar, neg_mul, neg_lt_zero]; positivity

/-- **Proposition 8.5(a)**: for even `n` the map `R_{λ_*,n,m}` is an MS map. No theorem from a textbook is assumed. -/
theorem isMS_lamstar (hn : 2 ≤ n) (he : Even n) (hm : 1 ≤ m) : IsMS (lamstar n m (by omega) hm : ℂ) n m := by
  obtain ⟨q, rfl⟩ := he.two_dvd
  have hneg := lamstar_neg hn hm
  set l := -lamstar (2 * q) m (by omega) hm with hl
  have hl0 : 0 < l := by linarith
  obtain ⟨p, hp, hfix, -⟩ := exists_unique_fixed (n := 2 * q) (m := m) hn hl0
  have h1 := (all_critical_values_iff (q := q) (by omega) hm hl0 (by linarith) hfix).2 (by rw [hl, neg_neg])
  have h2 := isMS_of_values hn hm hl0 hp hfix h1
  have e : (lamstar (2 * q) m (by omega) hm : ℂ) = (-l : ℂ) := by rw [hl]; push_cast; ring
  rw [e]; exact h2

/-- **Proposition 8.5(b)**: a real parameter with (G) is `λ_*`, and `n` is even. -/
theorem real_unique (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) {r : ℝ} (hr0 : r ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (h : HypG (r : ℂ) n m) : Even n ∧ r = lamstar n m (by omega) hm := by
  have hN : n + m ≠ 0 := by omega
  have h82 := fun hs => lemma_8_3_b_G hB hC hS hr0 hn hm hs h
  have heven : Even n := by by_contra he; exact h82 (Or.inr (Nat.not_even_iff_odd.1 he))
  have hneg : r < 0 := lt_of_le_of_ne (not_lt.1 fun h => h82 (Or.inl h)) hr0
  refine ⟨heven, ?_⟩
  obtain ⟨q, rfl⟩ := heven.two_dvd
  obtain ⟨l, rfl⟩ : ∃ l, r = -l := ⟨-r, by ring⟩
  have hl : 0 < l := by linarith
  have : NeZero (2 * q + m) := ⟨hN⟩
  have hlam : ((-l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  obtain ⟨p, hp, hfix, -⟩ := exists_unique_fixed (n := 2 * q) (m := m) hn hl
  have hp0 : 0 < p := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : ((-l : ℝ) : ℂ) = (-l : ℂ) := by push_cast; rfl
  have hBas : ∀ x : ℝ, p < x → ((x : ℂ) : Sph) ∈ Bas ((-l : ℝ) : ℂ) (2 * q) m := fun x hx => by rw [hcast]; exact real_Bas hn hl hp hfix hx
  -- `p` lies on `β`
  have hBo := isOpen_Bas (lam := ((-l : ℝ) : ℂ)) hlam hn hm
  have hpβ : ((p : ℂ) : Sph) ∈ frontier (Bas ((-l : ℝ) : ℂ) (2 * q) m) := by
    rw [hBo.frontier_eq]
    refine ⟨?_, fun h1 => ?_⟩
    · have h5 : Tendsto (fun t : ℝ => ((t : ℂ) : Sph)) (𝓝[>] p) (𝓝 ((p : ℂ) : Sph)) :=
        ((continuous_coe.comp continuous_ofReal).tendsto p).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto h5 (eventually_nhdsWithin_of_forall fun t ht => hBas t ht)
    · have h2 := p_notMem (n := 2 * q) (m := m) hn hp0 hfix 0
      rw [pow_zero, one_mul, ← hcast] at h2
      exact h2 (connectedComponentIn_subset _ _ h1)
  -- a point of `β` on the negative half-line
  have h0B := zero_notMem_Bas hlam hn hm I.rays I.range_γ I.range_δ h.crit
  obtain ⟨r', hr', hr'β⟩ := ray_meets hlam hn hm h0B (z := -1) (by norm_num)
  -- a critical value, up to rotation a positive number `x`
  obtain ⟨s, hs, hsl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ (2 * q + m) = m * l / (2 * q : ℕ) := by
    refine ⟨(m * l / (2 * q : ℕ)) ^ ((2 * q + m : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
    exact Real.rpow_inv_natCast_pow (by positivity) hN
  obtain ⟨hc1, hc2⟩ := crit_value_real (q := q) (by omega) hm hs hsl 0
  set c₀ : ℂ := s * Complex.exp (Real.pi * Complex.I * (2 * (0 : ℕ) + 1) / (2 * q + m : ℕ)) with hc₀
  set x : ℝ := ((2 * q + m : ℕ) : ℝ) / m * s ^ (2 * q) with hx
  have hx0 : 0 < x := by positivity
  have hiff : ∀ z : ℂ, (z : Sph) ∈ frontier (Bas ((-l : ℝ) : ℂ) (2 * q) m) ↔ z ∈ range I.γ := by
    intro z; rw [← I.range_γ]
    exact ⟨fun ⟨θ, e⟩ => ⟨θ, coe_injective e⟩, fun ⟨θ, e⟩ => ⟨θ, congrArg _ e⟩⟩
  have hxβ : (x : ℂ) ∈ range I.γ := by
    obtain ⟨θ, hθ⟩ := (hiff c₀).1 (h.crit c₀ (by rw [hcast]; exact hc1))
    have h1 : R ((-l : ℝ) : ℂ) (2 * q) m c₀ ∈ range I.γ := ⟨_, by rw [← I.rays.R_γ, hθ]⟩
    rw [show R ((-l : ℝ) : ℂ) (2 * q) m c₀ = R (-l : ℂ) (2 * q) m c₀ by rw [hcast], hc2] at h1
    have hω := pow_ne_zero ((2 * 0 + 1) * q) (omega_ne_zero (2 * q + m))
    have h2 := rot_mem_range I.rays hN (w := (omega (2 * q + m) ^ ((2 * 0 + 1) * q))⁻¹)
      (by rw [inv_pow, ← pow_mul, mul_comm _ (2 * q + m), pow_mul, omega_pow_self hN, one_pow, inv_one]) h1
    rwa [inv_mul_cancel_left₀ hω] at h2
  -- the reflection in the real line, on the angles
  have hbas := refl_mem_basin (lam := ((-l : ℝ) : ℂ)) (n := 2 * q) (m := m) (conj_ofReal _) (u := 1) (by simp) (one_pow _)
  have hF : ∀ z : ℂ, z ∈ range I.γ → 1 * conj z ∈ range I.γ := by
    intro z hz
    rw [← hiff] at hz ⊢
    exact (homeo_component hbas infty_mem_basin (z : Sph)).2 hz
  have emb := (theoremA hn hm I.rays).1
  choose f hf using fun θ => hF (I.γ θ) ⟨θ, rfl⟩
  have hfc : Continuous f := by
    rw [emb.isEmbedding.continuous_iff]
    have : I.γ ∘ f = fun θ => 1 * conj (I.γ θ) := funext hf
    rw [this]; exact continuous_const.mul (continuous_conj.comp I.rays.cont_γ)
  have hfi : Injective f := by
    intro a b hab
    have h1 : 1 * conj (I.γ a) = 1 * conj (I.γ b) := by rw [← hf, ← hf, hab]
    exact emb.injective ((starRingEnd ℂ).injective (mul_left_cancel₀ one_ne_zero h1))
  have hω0 := omega_ne_zero (2 * q + m)
  have hωn : ‖omega (2 * q + m)‖ = 1 := (omega_prim hN).norm'_eq_one hN
  have hωc : omega (2 * q + m) * conj (omega (2 * q + m)) = 1 := by rw [mul_conj, normSq_eq_norm_sq, hωn]; simp
  have hfr : ∀ θ, f (θ + ((1 / (2 * q + m : ℕ) : ℝ) : UnitAddCircle)) = f θ - ((1 / (2 * q + m : ℕ) : ℝ) : UnitAddCircle) := by
    intro θ
    apply emb.injective
    have h1 := I.rays.rot_γ (f θ - ((1 / (2 * q + m : ℕ) : ℝ) : UnitAddCircle))
    rw [sub_add_cancel, hf] at h1
    apply mul_left_cancel₀ hω0
    rw [← h1, hf, I.rays.rot_γ, map_mul]
    linear_combination (conj (I.γ θ)) * hωc
  have hfixp : ∀ θ (r : ℝ), I.γ θ = r → f θ = θ := by
    intro θ r e
    apply emb.injective
    rw [hf, e, one_mul, conj_ofReal]
  obtain ⟨a, ha⟩ := (hiff _).1 hpβ
  obtain ⟨b, hb⟩ := hxβ
  obtain ⟨e, he⟩ := (hiff _).1 hr'β
  have he' : I.γ e = ((-r' : ℝ) : ℂ) := by rw [he]; push_cast; ring
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective e
  have hab := reflection_fixed (N := 2 * q + m) (by omega) hfc hfi hfr (x := y) (hfixp _ _ he') (hfixp a p ha) (hfixp b x hb)
    (by rintro rfl
        have : p = -r' := by exact_mod_cast ha.symm.trans he'
        linarith)
    (by rintro rfl
        have : x = -r' := by exact_mod_cast hb.symm.trans he'
        linarith)
  have hxp : x = p := by exact_mod_cast hb.symm.trans (hab ▸ ha)
  refine (fixed_iff_lamstar (n := 2 * q) (m := m) (by omega) hm hs hsl).1 ?_
  have hxe : (((2 * q : ℕ) : ℝ) + m) / m * s ^ (2 * q) = x := by rw [hx]; push_cast; ring
  rw [hxe, hxp]; exact hfix

/-- **Example 6.6** for the MS map with `n = m` even: uncountably many homeomorphisms of `J` onto itself do not extend to the sphere. -/
theorem example_6_6_lamstar (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hn : 2 ≤ n) (he : Even n) :
    let lam : ℂ := lamstar n n (by omega) (by omega)
    ¬ {f : Julia lam n n ≃ₜ Julia lam n n | ¬ ∃ H : Sph ≃ₜ Sph, ∀ x : Julia lam n n, H (x : Sph) = f x}.Countable := by
  intro lam
  have hneg := lamstar_neg (n := n) (m := n) hn (by omega)
  have ha : 0 < (-lamstar n n (by omega) (by omega)) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos (by linarith) _
  refine example_6_6_MS hB hS hM hNI (a := (-lamstar n n (by omega) (by omega)) ^ ((n : ℝ)⁻¹)) ?_ hn he ha (isMS_lamstar hn he (by omega))
  rw [lamA, Real.rpow_inv_natCast_pow (by linarith) (by omega)]
  push_cast; ring

/-- **Proposition 8.5**: for real `λ ≠ 0` the map `R_{λ,n,m}` is an MS map if and only if `n` is even and `λ = λ_*`. -/
theorem real_MS_iff (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) {r : ℝ} (hr0 : r ≠ 0)
    (hn : 2 ≤ n) (hm : 1 ≤ m) : IsMS (r : ℂ) n m ↔ Even n ∧ r = lamstar n m (by omega) hm := by
  constructor
  · intro h
    exact real_unique hB hC hS hr0 hn hm (lemma_2_7 (by exact_mod_cast hr0) hn hm hB hS hM hNI h).1
  · rintro ⟨he, rfl⟩; exact isMS_lamstar hn he hm

/-- The map `z² - (16/27)/z`. -/
theorem isMS_2_1 : IsMS (-16 / 27) 2 1 := by
  have h := isMS_lamstar (n := 2) (m := 1) le_rfl even_two le_rfl
  rw [lamstar_2_1] at h
  norm_num at h ⊢; exact h

end Gasket
