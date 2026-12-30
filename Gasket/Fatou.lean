import Gasket.Sphere
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Fatou theory for `R_{λ,n,m}`: what can be proved directly

* the Riemann sphere is locally connected;
* `R` is continuous and open on the sphere (`Rhat_continuous`, `Rhat_isOpenMap`);
* the basin of `∞`, `B` and `T` are open (`isOpen_basin`, `isOpen_Bas`, `isOpen_Trap`);
* `R⁻¹(J) = J` (`R_mem_Julia`), `β, τ ⊆ J` (`frontier_Bas_subset`, `frontier_Trap_subset`);
* `R⁻¹(B) = B ∪ T` and `R⁻¹(β) = β ∪ τ` (`preimage_Bas`, `preimage_frontier_Bas`; Proposition 4.2(a)).
-/

namespace Gasket

open Complex Function Set Filter Topology OnePoint

variable {lam : ℂ} {n m : ℕ}

/-! ### The sphere -/

/-- The neighbourhood `{|z| > ρ} ∪ {∞}` of `∞`. -/
def nbInf (ρ : ℝ) : Set Sph := ((↑) '' Metric.closedBall (0 : ℂ) ρ)ᶜ

theorem isOpen_nbInf (ρ : ℝ) : IsOpen (nbInf ρ) :=
  isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩

theorem infty_mem_nbInf (ρ : ℝ) : ∞ ∈ nbInf ρ := infty_notMem_image_coe

theorem coe_mem_nbInf {ρ : ℝ} {z : ℂ} : (z : Sph) ∈ nbInf ρ ↔ ρ < ‖z‖ := by
  rw [nbInf, mem_compl_iff, coe_injective.mem_set_image, mem_closedBall_zero_iff, not_le]

theorem exists_nbInf_subset {U : Set Sph} (hU : IsOpen U) (h : ∞ ∈ U) : ∃ ρ : ℝ, 0 < ρ ∧ nbInf ρ ⊆ U := by
  obtain ⟨-, hc⟩ := (isOpen_iff_of_mem h).1 hU
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max r 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  induction x using OnePoint.rec with
  | infty => exact h
  | coe z =>
    by_contra hz
    have h1 : z ∈ Metric.closedBall (0 : ℂ) r := hr hz
    rw [mem_closedBall_zero_iff] at h1
    exact absurd (coe_mem_nbInf.1 hx) (not_lt.2 (h1.trans (le_max_left _ _)))

theorem tendsto_coe_cobounded : Tendsto (fun w : ℂ => (w : Sph)) (Bornology.cobounded ℂ) (𝓝 ∞) := by
  have := tendsto_coe_infty (X := ℂ)
  rwa [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this

theorem isPreconnected_nbInf {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected (nbInf ρ) := by
  have h1 : IsPreconnected {z : ℂ | ρ < ‖z‖} := by
    have : {z : ℂ | ρ < ‖z‖} = Complex.exp '' {w : ℂ | Real.log ρ < w.re} := by
      ext z; constructor
      · intro hz
        have hz' : ρ < ‖z‖ := hz
        have h0 : z ≠ 0 := norm_pos_iff.1 (hρ.trans hz')
        exact ⟨Complex.log z, by rw [mem_ofPred_eq, Complex.log_re]; exact Real.log_lt_log hρ hz', Complex.exp_log h0⟩
      · rintro ⟨w, hw, rfl⟩
        rw [mem_ofPred_eq, Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp hρ).1 hw
    rw [this]
    exact ((convex_halfSpace_gt (f := Complex.re) ⟨Complex.add_re, fun c x => by simp⟩ (Real.log ρ)).isPreconnected).image _ Complex.continuous_exp.continuousOn
  have h2 := h1.image (fun z : ℂ => (z : Sph)) continuous_coe.continuousOn
  refine h2.subset_closure ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact coe_mem_nbInf.2 hz
  · intro x hx
    induction x using OnePoint.rec with
    | coe z => exact subset_closure ⟨z, coe_mem_nbInf.1 hx, rfl⟩
    | infty =>
      refine mem_closure_of_tendsto tendsto_coe_cobounded ?_
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop ρ] with z hz using ⟨z, hz, rfl⟩

instance : LocallyConnectedSpace Sph := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.1 hU
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨ρ, hρ, h⟩ := exists_nbInf_subset hV hx
    exact ⟨nbInf ρ, h.trans hVU, isOpen_nbInf ρ, infty_mem_nbInf ρ, ⟨∞, infty_mem_nbInf ρ⟩, isPreconnected_nbInf hρ⟩
  | coe z =>
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hV.preimage continuous_coe) z hx
    refine ⟨(↑) '' Metric.ball z ε, (image_subset_iff.2 h).trans hVU, isOpen_image_coe.2 Metric.isOpen_ball,
      ⟨z, Metric.mem_ball_self hε, rfl⟩, ⟨_, z, Metric.mem_ball_self hε, rfl⟩, ?_⟩
    exact (convex_ball z ε).isPreconnected.image _ continuous_coe.continuousOn

/-! ### `R` is continuous and open -/

/-- `R` is continuous on the Riemann sphere. -/
theorem Rhat_continuous (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) : Continuous (Rhat lam n m) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hinf : Tendsto (fun w : ℂ => (w : Sph)) (Bornology.cobounded ℂ) (𝓝 ∞) := by
    have := tendsto_coe_infty (X := ℂ)
    rwa [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
  -- a bounded perturbation of a function tending to infinity
  have pert : ∀ {l : Filter ℂ} {f g : ℂ → ℂ} {a : ℂ}, Tendsto f l (Bornology.cobounded ℂ) → Tendsto g l (𝓝 a) →
      Tendsto (fun z => f z + g z) l (Bornology.cobounded ℂ) := by
    intro l f g a hf hg
    rw [← tendsto_norm_atTop_iff_cobounded] at hf ⊢
    have h1 : Tendsto (fun z => ‖f z‖ + -‖g z‖) l atTop := hf.atTop_add hg.norm.neg
    refine tendsto_atTop_mono (fun z => ?_) h1
    have := norm_sub_norm_le (f z) (-g z)
    rw [norm_neg, sub_neg_eq_add] at this; linarith
  have powcob : ∀ {l : Filter ℂ} {f : ℂ → ℂ} {k : ℕ}, 1 ≤ k → Tendsto f l (Bornology.cobounded ℂ) →
      Tendsto (fun z => f z ^ k) l (Bornology.cobounded ℂ) := by
    intro l f k hk hf
    rw [← tendsto_norm_atTop_iff_cobounded] at hf ⊢
    simp only [norm_pow]
    exact (tendsto_pow_atTop (by omega)).comp hf
  have mulcob : ∀ {l : Filter ℂ} {f : ℂ → ℂ}, Tendsto f l (Bornology.cobounded ℂ) →
      Tendsto (fun z => lam * f z) l (Bornology.cobounded ℂ) := by
    intro l f hf
    rw [← tendsto_norm_atTop_iff_cobounded] at hf ⊢
    simp only [norm_mul]
    exact hf.const_mul_atTop (norm_pos_iff.2 hlam)
  induction x using OnePoint.rec with
  | infty =>
    rw [continuousAt_infty', Rhat_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => z ^ n + lam * (z⁻¹) ^ m) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
      pert (a := lam * 0 ^ m) (powcob hn tendsto_id) ((tendsto_inv₀_cobounded.pow m).const_mul lam)
    refine (hinf.comp h1).congr' ?_
    have h0 : ∀ᶠ z in Bornology.cobounded ℂ, z ≠ 0 := by
      have := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0
      filter_upwards [this] with z hz using norm_pos_iff.1 hz
    filter_upwards [h0] with z hz
    simp only [comp_apply]
    rw [Rhat_coe hz, R, div_eq_mul_inv, inv_pow]
  | coe z =>
    rw [continuousAt_coe]
    by_cases hz : z = 0
    · subst hz
      rw [continuousAt_iff_punctured_nhds]
      simp only [comp_apply, Rhat_zero]
      have h1 : Tendsto (fun z : ℂ => lam * (z⁻¹) ^ m + z ^ n) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
        pert (a := 0 ^ n) (mulcob (powcob hm hinv))
          (((continuous_pow n).tendsto 0).mono_left nhdsWithin_le_nhds)
      refine (hinf.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 0 := hw
      simp only [comp_apply]
      rw [Rhat_coe hw', R, div_eq_mul_inv, inv_pow, add_comm]
    · have h1 : ContinuousAt (fun w : ℂ => ((R lam n m w : ℂ) : Sph)) z :=
        continuous_coe.continuousAt.comp (hasDerivAt_R hz).continuousAt
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (Rhat_coe hw).symm


/-- An analytic function which vanishes at `0` but at no other point near `0` is open at `0`. -/
theorem open_at_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (hne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w ≠ 0) :
    𝓝 (0 : ℂ) ≤ map g (𝓝 0) := by
  rcases hg.eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds] with w hw
      rw [hw, h0]
    obtain ⟨w, h2, h3⟩ := (hne.and h1).exists
    exact h2 h3
  · rwa [h0] at h

theorem Rhat_isOpenMap (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) : IsOpenMap (Rhat lam n m) := by
  have aux : ∀ (g : ℂ → ℂ), 𝓝 (0 : ℂ) ≤ map g (𝓝 0) → ∀ (φ : ℂ → Sph) (x : Sph), Tendsto φ (𝓝 0) (𝓝 x) → φ 0 = x →
      Rhat lam n m x = ∞ → g 0 = 0 → (∀ᶠ w in 𝓝 (0 : ℂ), g w ≠ 0 → Rhat lam n m (φ w) = (((g w)⁻¹ : ℂ) : Sph)) →
      𝓝 (∞ : Sph) ≤ map (Rhat lam n m) (𝓝 x) := by
    intro g hg φ x hφ hφ0 hx hg0 heq S hS
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), φ w ∈ Rhat lam n m ⁻¹' S := hφ hS
    have h2 : g '' {w | φ w ∈ Rhat lam n m ⁻¹' S ∧ (g w ≠ 0 → Rhat lam n m (φ w) = (((g w)⁻¹ : ℂ) : Sph))} ∈ 𝓝 (0 : ℂ) :=
      hg (image_mem_map (h1.and heq))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h2
    refine mem_of_superset ((isOpen_nbInf ε⁻¹).mem_nhds (infty_mem_nbInf _)) fun y hy => ?_
    induction y using OnePoint.rec with
    | infty =>
      have : x ∈ Rhat lam n m ⁻¹' S := mem_of_mem_nhds hS
      rwa [mem_preimage, hx] at this
    | coe y =>
      have hy1 := coe_mem_nbInf.1 hy
      have hy0 : 0 < ‖y‖ := (inv_pos.2 hε).trans hy1
      obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := hball (show y⁻¹ ∈ Metric.ball (0 : ℂ) ε by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hε hy1)
      have h3 := hw2 (by rw [hw3]; exact inv_ne_zero (norm_pos_iff.1 hy0))
      rw [hw3, inv_inv] at h3
      rwa [mem_preimage, h3] at hw1
  rw [isOpenMap_iff_nhds_le]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [Rhat_infty]
    -- the coordinate `1/z` at `∞`
    have hden : (1 : ℂ) + lam * 0 ^ (n + m) ≠ 0 := by rw [zero_pow (by omega)]; simp
    have hdc : ContinuousAt (fun w : ℂ => 1 + lam * w ^ (n + m)) 0 := by fun_prop
    have han : AnalyticAt ℂ (fun w : ℂ => w ^ n / (1 + lam * w ^ (n + m))) 0 := by
      refine AnalyticAt.div (by fun_prop) (by fun_prop) hden
    refine aux (fun w : ℂ => w ^ n / (1 + lam * w ^ (n + m))) (open_at_zero han (by simp [zero_pow (show n ≠ 0 by omega)]) ?_)
      (fun w => if w = 0 then ∞ else ((w⁻¹ : ℂ) : Sph)) ∞ ?_ (by simp) Rhat_infty
      (by simp [zero_pow (show n ≠ 0 by omega)]) ?_
    · filter_upwards [self_mem_nhdsWithin, (hdc.eventually_ne hden).filter_mono nhdsWithin_le_nhds] with w hw hw2
      exact div_ne_zero (pow_ne_zero _ hw) hw2
    · have h1 : ContinuousAt (fun w : ℂ => if w = 0 then (∞ : Sph) else ((w⁻¹ : ℂ) : Sph)) 0 := by
        rw [continuousAt_iff_punctured_nhds]
        simp only [if_true]
        refine (tendsto_coe_cobounded.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w ≠ 0 := hw
        rw [if_neg hw']; rfl
      have h2 := h1.tendsto
      simpa only [if_true] using h2
    · filter_upwards [hdc.eventually_ne hden] with w hw2 hw
      have hw0 : w ≠ 0 := by
        rintro rfl; exact hw (by simp [zero_pow (show n ≠ 0 by omega)])
      rw [if_neg hw0, Rhat_coe (inv_ne_zero hw0), R, inv_div, inv_pow, inv_pow, div_inv_eq_mul]
      congr 1
      have h1 := pow_ne_zero n hw0
      rw [eq_div_iff h1, add_mul, inv_mul_cancel₀ h1]
      ring
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [Rhat_zero]
      have hden : (0 : ℂ) ^ (n + m) + lam ≠ 0 := by rw [zero_pow (by omega), zero_add]; exact hlam
      have hdc : ContinuousAt (fun w : ℂ => w ^ (n + m) + lam) 0 := by fun_prop
      have han : AnalyticAt ℂ (fun w : ℂ => w ^ m / (w ^ (n + m) + lam)) 0 :=
        AnalyticAt.div (by fun_prop) (by fun_prop) hden
      refine aux (fun w : ℂ => w ^ m / (w ^ (n + m) + lam)) (open_at_zero han (by simp [zero_pow (show m ≠ 0 by omega)]) ?_)
        (fun w => (w : Sph)) _ continuous_coe.continuousAt rfl Rhat_zero (by simp [zero_pow (show m ≠ 0 by omega)]) ?_
      · filter_upwards [self_mem_nhdsWithin, (hdc.eventually_ne hden).filter_mono nhdsWithin_le_nhds] with w hw hw2
        exact div_ne_zero (pow_ne_zero _ hw) hw2
      · filter_upwards [hdc.eventually_ne hden] with w hw2 hw
        have hw0 : w ≠ 0 := by
          rintro rfl; exact hw (by simp [zero_pow (show m ≠ 0 by omega)])
        rw [Rhat_coe hw0, R]
        congr 1
        field_simp
        try ring
    · have han : AnalyticAt ℂ (R lam n m) z := by
        unfold R
        exact AnalyticAt.add (by fun_prop) (AnalyticAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hz))
      have hopen : 𝓝 (R lam n m z) ≤ map (R lam n m) (𝓝 z) := by
        rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
        · exfalso
          -- a constant `R` would give `w^N = const` near `z`
          have h1 : ∀ᶠ w in 𝓝 z, w ^ (n + m) = m * lam / n := by
            filter_upwards [h.eventually_nhds, isOpen_ne.mem_nhds hz] with w hw hw0
            refine (deriv_eq_zero_iff (lam := lam) (n := n) (m := m) hn hw0).1 ?_
            rw [Filter.EventuallyEq.deriv_eq (f := fun _ => R lam n m z) hw, deriv_const]
          have h2 : HasDerivAt (fun w : ℂ => w ^ (n + m)) 0 z :=
            (hasDerivAt_const z _).congr_of_eventuallyEq h1
          have h3 := (hasDerivAt_pow (n + m) z).unique h2
          have h4 : ((n + m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact mul_ne_zero h4 (pow_ne_zero _ hz) h3
        · exact h
      rw [Rhat_coe hz, ← isOpenEmbedding_coe.map_nhds_eq, ← isOpenEmbedding_coe.map_nhds_eq, map_map]
      have h5 : (Rhat lam n m ∘ fun w : ℂ => (w : Sph)) =ᶠ[𝓝 z] fun w => ((R lam n m w : ℂ) : Sph) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw using Rhat_coe hw
      rw [Filter.map_congr h5]
      exact (Filter.map_mono hopen).trans_eq map_map

/-! ### The basin of `∞` -/

/-- Escape: outside a large disc `|R(z)| ≥ 2|z|`. -/
theorem escape (hn : 2 ≤ n) {z : ℂ} (h1 : 3 + ‖lam‖ < ‖z‖) : 2 * ‖z‖ ≤ ‖R lam n m z‖ := by
  have h0 := norm_nonneg lam
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have h2 : ‖lam / z ^ m‖ ≤ ‖lam‖ := by
    rw [norm_div, norm_pow]; exact div_le_self h0 (one_le_pow₀ hz1)
  have h3 : ‖z‖ ^ 2 ≤ ‖z ^ n‖ := by rw [norm_pow]; exact pow_le_pow_right₀ hz1 hn
  have h4 : ‖z ^ n‖ - ‖lam / z ^ m‖ ≤ ‖R lam n m z‖ := by
    have := norm_sub_norm_le (z ^ n) (-(lam / z ^ m))
    rwa [norm_neg, sub_neg_eq_add] at this
  nlinarith

theorem nbInf_subset_basin (hn : 2 ≤ n) : nbInf (3 + ‖lam‖) ⊆ basin lam n m := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    change Tendsto _ _ _
    simp only [Rhat_iter_infty]; exact tendsto_const_nhds
  | coe z =>
    have hz := coe_mem_nbInf.1 hx
    have key : ∀ k : ℕ, ∃ w : ℂ, (Rhat lam n m)^[k] (z : Sph) = (w : Sph) ∧ 3 + ‖lam‖ < ‖w‖ ∧ (k : ℝ) ≤ ‖w‖ := by
      intro k
      induction k with
      | zero => exact ⟨z, rfl, hz, by simp⟩
      | succ k ih =>
        obtain ⟨w, h1, h2, h3⟩ := ih
        have h0 := norm_nonneg lam
        have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
        have := escape (m := m) hn h2
        refine ⟨R lam n m w, by rw [iterate_succ_apply', h1, Rhat_coe hw0], by linarith, by push_cast; linarith⟩
    choose w hw1 hw2 hw3 using key
    change Tendsto _ _ _
    simp only [hw1]
    refine tendsto_coe_cobounded.comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono hw3 tendsto_natCast_atTop_atTop

theorem R_mem_basin (x : Sph) : Rhat lam n m x ∈ basin lam n m ↔ x ∈ basin lam n m := by
  change Tendsto (fun k => (Rhat lam n m)^[k] (Rhat lam n m x)) atTop (𝓝 ∞) ↔ Tendsto _ _ _
  simp only [← iterate_succ_apply]
  exact tendsto_add_atTop_iff_nat (f := fun k => (Rhat lam n m)^[k] x) 1

theorem R_iter_mem_basin (k : ℕ) (x : Sph) : (Rhat lam n m)^[k] x ∈ basin lam n m ↔ x ∈ basin lam n m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', R_mem_basin, ih]

theorem isOpen_basin (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : IsOpen (basin lam n m) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx' : Tendsto (fun k => (Rhat lam n m)^[k] x) atTop (𝓝 ∞) := hx
  obtain ⟨k, hk⟩ := (hx'.eventually ((isOpen_nbInf (3 + ‖lam‖)).mem_nhds (infty_mem_nbInf _))).exists
  have hc := (Rhat_continuous hlam (show 1 ≤ n by omega) hm).iterate k
  refine mem_of_superset (((isOpen_nbInf _).preimage hc).mem_nhds hk) fun y hy => ?_
  exact (R_iter_mem_basin k y).1 (nbInf_subset_basin hn hy)

theorem infty_mem_basin : ∞ ∈ basin lam n m := by
  change Tendsto _ _ _
  simp only [Rhat_iter_infty]; exact tendsto_const_nhds

theorem zero_mem_basin : ((0 : ℂ) : Sph) ∈ basin lam n m := by
  rw [← R_mem_basin, Rhat_zero]; exact infty_mem_basin

theorem isOpen_Bas (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : IsOpen (Bas lam n m) :=
  (isOpen_basin hlam hn hm).connectedComponentIn

theorem isOpen_Trap (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : IsOpen (Trap lam n m) :=
  (isOpen_basin hlam hn hm).connectedComponentIn

/-- **`R⁻¹(J) = J`.** -/
theorem R_mem_Julia (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (x : Sph) :
    Rhat lam n m x ∈ Julia lam n m ↔ x ∈ Julia lam n m := by
  have h := (Rhat_isOpenMap hlam (show 1 ≤ n by omega) hm).preimage_frontier_eq_frontier_preimage
    (Rhat_continuous hlam (by omega) hm) (basin lam n m)
  have h2 : Rhat lam n m ⁻¹' basin lam n m = basin lam n m := ext R_mem_basin
  rw [h2] at h
  exact Set.ext_iff.1 h x

/-- The boundary of a component of an open set `F` is disjoint from `F`. -/
theorem frontier_component_disjoint {F : Set Sph} (hF : IsOpen F) (a : Sph) {x : Sph}
    (hx : x ∈ frontier (connectedComponentIn F a)) : x ∉ F := by
  intro hxF
  have ho : IsOpen (connectedComponentIn F x) := hF.connectedComponentIn
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _ ho (mem_connectedComponentIn hxF)
  have h : connectedComponentIn F a = connectedComponentIn F x :=
    (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm
  rw [(hF.connectedComponentIn).frontier_eq] at hx
  exact hx.2 (h ▸ mem_connectedComponentIn hxF)

theorem frontier_component_subset {F : Set Sph} (hF : IsOpen F) (a : Sph) :
    frontier (connectedComponentIn F a) ⊆ frontier F := fun x hx => by
  rw [hF.frontier_eq]
  exact ⟨closure_mono (connectedComponentIn_subset F a) (frontier_subset_closure hx), frontier_component_disjoint hF a hx⟩

/-- **`β ⊆ J`** -/
theorem frontier_Bas_subset (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : frontier (Bas lam n m) ⊆ Julia lam n m :=
  frontier_component_subset (isOpen_basin hlam hn hm) _

/-- **`τ ⊆ J`** -/
theorem frontier_Trap_subset (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : frontier (Trap lam n m) ⊆ Julia lam n m :=
  frontier_component_subset (isOpen_basin hlam hn hm) _

/-- `0 ∉ β ∪ τ`: the fields `ne_γ`, `ne_δ` of `RayData` follow from `range γ = β`, `range δ = τ`. -/
theorem ne_zero_of_range (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {γ : UnitAddCircle → ℂ} {a : Sph}
    (hγ : range (fun θ => (γ θ : Sph)) = frontier (connectedComponentIn (basin lam n m) a)) (θ : UnitAddCircle) : γ θ ≠ 0 := by
  intro h0
  refine frontier_component_disjoint (isOpen_basin hlam hn hm) a (x := ((0 : ℂ) : Sph)) ?_ zero_mem_basin
  rw [← hγ]; exact ⟨θ, congrArg _ h0⟩

theorem Rhat_eq_infty {x : Sph} (h : Rhat lam n m x = ∞) : x = ∞ ∨ x = ((0 : ℂ) : Sph) := by
  induction x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    right
    by_contra hz
    have hz' : z ≠ 0 := fun h0 => hz (by rw [h0])
    rw [Rhat_coe hz'] at h; exact coe_ne_infty _ h

/-- **Proposition 4.2(a), first part: `R⁻¹(B) = B ∪ T`.** No counting of preimages is needed: a component of `R⁻¹(B)` is
mapped onto `B`, so it contains `∞` or `0`. -/
theorem preimage_Bas (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Rhat lam n m ⁻¹' Bas lam n m = Bas lam n m ∪ Trap lam n m := by
  have hc := Rhat_continuous hlam (show 1 ≤ n by omega) hm
  have hop := Rhat_isOpenMap hlam (show 1 ≤ n by omega) hm
  have hB : ∞ ∈ Bas lam n m := mem_connectedComponentIn infty_mem_basin
  have hsub : Rhat lam n m ⁻¹' Bas lam n m ⊆ basin lam n m := fun x hx =>
    (R_mem_basin x).1 (connectedComponentIn_subset _ _ hx)
  have himg : ∀ a : Sph, a ∈ basin lam n m → Rhat lam n m a = ∞ →
      connectedComponentIn (basin lam n m) a ⊆ Rhat lam n m ⁻¹' Bas lam n m := by
    intro a ha h0
    rw [← image_subset_iff]
    refine (isPreconnected_connectedComponentIn.image _ hc.continuousOn).subset_connectedComponentIn
      ⟨a, mem_connectedComponentIn ha, h0⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (R_mem_basin y).2 (connectedComponentIn_subset _ _ hy)
  apply subset_antisymm
  · intro x hx
    set P := Rhat lam n m ⁻¹' Bas lam n m with hP
    have hPo : IsOpen P := (isOpen_Bas hlam hn hm).preimage hc
    set W := connectedComponentIn P x with hW
    have hWo : IsOpen W := hPo.connectedComponentIn
    have hWP : W ⊆ P := connectedComponentIn_subset _ _
    -- `R(W)` is open, and closed in `B`
    have hsubB : Bas lam n m ⊆ Rhat lam n m '' W := by
      have hBc : IsPreconnected (Bas lam n m) := isPreconnected_connectedComponentIn
      refine hBc.subset_of_closure_inter_subset (hop _ hWo) ⟨_, hx, x, mem_connectedComponentIn hx, rfl⟩ ?_
      rintro y ⟨hy1, hy2⟩
      have h1 : closure (Rhat lam n m '' W) ⊆ Rhat lam n m '' closure W :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image hc).isClosed
      obtain ⟨z, hz, rfl⟩ := h1 hy1
      refine ⟨z, ?_, rfl⟩
      by_contra hzW
      exact frontier_component_disjoint hPo x (by rw [← hW, hWo.frontier_eq]; exact ⟨hz, hzW⟩) hy2
    obtain ⟨a, haW, ha⟩ := hsubB hB
    have hWb : W ⊆ basin lam n m := hWP.trans hsub
    have h2 : W ⊆ connectedComponentIn (basin lam n m) a :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn haW hWb
    rcases Rhat_eq_infty ha with rfl | rfl
    · exact Or.inl (h2 (mem_connectedComponentIn hx))
    · exact Or.inr (h2 (mem_connectedComponentIn hx))
  · exact union_subset (himg _ infty_mem_basin Rhat_infty) (himg _ zero_mem_basin Rhat_zero)

/-- **`R⁻¹(β) = β ∪ τ`** (proof of Proposition 4.2(a)). -/
theorem preimage_frontier_Bas (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (x : Sph) :
    Rhat lam n m x ∈ frontier (Bas lam n m) ↔ x ∈ frontier (Bas lam n m) ∨ x ∈ frontier (Trap lam n m) := by
  have h := (Rhat_isOpenMap hlam (show 1 ≤ n by omega) hm).preimage_frontier_eq_frontier_preimage
    (Rhat_continuous hlam (by omega) hm) (Bas lam n m)
  rw [preimage_Bas hlam hn hm] at h
  have hb := isOpen_basin hlam hn hm
  have hBo := isOpen_Bas hlam hn hm
  have hTo := isOpen_Trap hlam hn hm
  rw [← mem_preimage, h, (hBo.union hTo).frontier_eq, closure_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · left; rw [hBo.frontier_eq]; exact ⟨h1, fun h => h2 (Or.inl h)⟩
    · right; rw [hTo.frontier_eq]; exact ⟨h1, fun h => h2 (Or.inr h)⟩
  · have hd : ∀ a, x ∈ frontier (connectedComponentIn (basin lam n m) a) → x ∉ Bas lam n m ∪ Trap lam n m := by
      intro a ha hx
      exact frontier_component_disjoint hb a ha (hx.elim (fun h => connectedComponentIn_subset _ _ h)
        fun h => connectedComponentIn_subset _ _ h)
    rintro (h1 | h1)
    · exact ⟨Or.inl (frontier_subset_closure h1), hd _ h1⟩
    · exact ⟨Or.inr (frontier_subset_closure h1), hd _ h1⟩

end Gasket
