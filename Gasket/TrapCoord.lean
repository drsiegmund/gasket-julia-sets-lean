import Gasket.Components
import Gasket.Landing
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Analysis.Complex.Convex

/-!
# Theorem A(b) for the trap door: the coordinate `χ` with `χ^m = φ ∘ R`

`trap_coord` gives the inverse `X = χ⁻¹` on the closed disc: a homeomorphism onto `T̄` with `R(X(v)) = φ⁻¹(v^m)` and `X(e(-t)) = δ(t)`.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology Polynomial
open OnePoint hiding some

/-- a continuous injective map on a compact set has a continuous inverse -/
theorem inv_cont {X Y : Type*} [Nonempty X] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) (hi : InjOn f K) :
    ∃ g : Y → X, ContinuousOn g (f '' K) ∧ ∀ x ∈ K, g (f x) = x := by
  refine ⟨invFunOn f K, ?_, fun x hx => hi.leftInvOn_invFunOn hx⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y; constructor
  · rintro ⟨h, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at h
    exact ⟨⟨x, ⟨hx, h⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hc⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hx]; exact hc, x, hx, rfl⟩

/-- a continuous function without zeros on the closed disc has a continuous logarithm -/
theorem cont_log {F : ℂ → ℂ} (hF : ContinuousOn F (Metric.closedBall 0 1)) (h0 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, F z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (Metric.closedBall 0 1) ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, exp (L z) = F z := by
  let r : ℂ → ℂ := fun z => ((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ * z
  have hpos : ∀ z : ℂ, (0 : ℝ) < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  have hr : Continuous r := by
    refine Continuous.mul (Continuous.inv₀ (continuous_ofReal.comp (continuous_const.max continuous_norm)) fun z => ?_) continuous_id
    exact ofReal_ne_zero.2 (hpos z).ne'
  have hrm : ∀ z, r z ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (hpos z).le, inv_mul_le_iff₀ (hpos z), mul_one]
    exact le_max_right _ _
  have hrf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    change ((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ * z = z
    rw [max_eq_left (mem_closedBall_zero_iff.1 hz), ofReal_one, inv_one, one_mul]
  let k : C(ℂ, ℂ) := ⟨fun z => F (r z), hF.comp_continuous hr hrm⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts k (a₀ := 0) (e₀ := log (F (r 0)))
    (exp_log (h0 _ (hrm 0))) fun z => h0 _ (hrm z)
  refine ⟨L, L.continuous.continuousOn, fun z hz => ?_⟩
  have := congrFun hL z
  change exp (L z) = F (r z) at this
  rw [this, hrf z hz]

/-- the punctured disc is connected -/
theorem isPreconnected_punctured : IsPreconnected (Metric.ball (0 : ℂ) 1 \ {0}) := by
  have h : Metric.ball (0 : ℂ) 1 \ {0} = exp '' {w | w.re < 0} := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      have h2 : z ≠ 0 := h2
      exact ⟨log z, by change (log z).re < 0; rw [log_re]; exact Real.log_neg (norm_pos_iff.2 h2) (mem_ball_zero_iff.1 h1), exp_log h2⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by rw [mem_ball_zero_iff, norm_exp]; exact Real.exp_lt_one_iff.2 hw, exp_ne_zero w⟩
  rw [h]
  exact ((convex_halfSpace_re_lt 0).isPreconnected).image _ continuous_exp.continuousOn

/-- if `f` is continuous near `z`, `f(z) ≠ 0`, and `f^m` is open at `z`, then `f` is open at `z` -/
theorem open_of_pow {α : Type*} [TopologicalSpace α] {m : ℕ} (hm : 1 ≤ m) {f : α → ℂ} {z : α} (hf : ContinuousAt f z) (h0 : f z ≠ 0) (ho : 𝓝 (f z ^ m) ≤ map (fun x => f x ^ m) (𝓝 z)) :
    𝓝 (f z) ≤ map f (𝓝 z) := by
  have hd : HasStrictDerivAt (fun x : ℂ => x ^ m) ((m : ℂ) * f z ^ (m - 1)) (f z) := hasStrictDerivAt_pow m (f z)
  have hd0 : (m : ℂ) * f z ^ (m - 1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ h0)
  let e := (hd.hasStrictFDerivAt_equiv hd0).toOpenPartialHomeomorph _
  have he : f z ∈ e.source := (hd.hasStrictFDerivAt_equiv hd0).mem_toOpenPartialHomeomorph_source
  have hinj : InjOn (fun x : ℂ => x ^ m) e.source := e.injOn
  have hs : e.source ∈ 𝓝 (f z) := e.open_source.mem_nhds he
  intro U hU
  have h1 : f ⁻¹' e.source ∩ f ⁻¹' U ∈ 𝓝 z := inter_mem (hf hs) hU
  have h2 : (fun x => f x ^ m) '' (f ⁻¹' e.source ∩ f ⁻¹' U) ∈ 𝓝 (f z ^ m) := ho (image_mem_map h1)
  filter_upwards [hs, (continuous_pow m).continuousAt h2] with v hv1 hv2
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hv2
  have := hinj hx1 hv1 hx3
  exact this ▸ hx2

/-- a continuous function on a connected space with values in the `m`-th roots of unity is constant -/
theorem root_const {α : Type*} [TopologicalSpace α] [PreconnectedSpace α] {m : ℕ} (hm : 1 ≤ m) {f : α → ℂ} (hf : Continuous f) (h : ∀ x, f x ^ m = 1) (x y : α) : f x = f y := by
  have hfin : (range f).Finite := by
    refine (Polynomial.nthRoots m (1 : ℂ)).toFinset.finite_toSet.subset ?_
    rintro _ ⟨x, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots (by omega)]; exact h x
  exact hfin.countable.isTotallyDisconnected _ subset_rfl (isPreconnected_range hf) ⟨x, rfl⟩ ⟨y, rfl⟩

/-- the `k`-th roots of `v^k` -/
noncomputable def rts (k : ℕ) (v : ℂ) : Finset ℂ := (Finset.range k).image fun i => omega k ^ i * v

theorem card_rts {k : ℕ} (hk : 1 ≤ k) {v : ℂ} (hv : v ≠ 0) : (rts k v).card = k := by
  rw [rts, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact (omega_prim (by omega : k ≠ 0)).pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) (mul_right_cancel₀ hv h)

theorem mem_rts {k : ℕ} (hk : 1 ≤ k) {v w : ℂ} (hv : v ≠ 0) : w ∈ rts k v ↔ w ^ k = v ^ k := by
  have hp := omega_prim (by omega : k ≠ 0)
  rw [rts, Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm i k, pow_mul, hp.pow_eq_one, one_pow, one_mul]
  · intro h
    have : NeZero k := ⟨by omega⟩
    obtain ⟨i, hi, h1⟩ := hp.eq_pow_of_pow_eq_one (ξ := w / v) (by rw [div_pow, h, div_self (pow_ne_zero _ hv)])
    exact ⟨i, Finset.mem_range.2 hi, by rw [h1, div_mul_cancel₀ _ hv]⟩

theorem low_rcp (z : ℂ) : low (rcp (z : Sph)) = z⁻¹ := by
  by_cases h : z = 0
  · subst h; rw [rcp_zero, inv_zero]; rfl
  · rw [rcp_coe h, low_coe]

variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ}
  (D : HolCoord lam n m Φ) (T : Sectors lam n m Φ b θ₀) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
include D T hlam hn hm hS

/-- the closed trap door is a closed disc -/
theorem trap_param : ∃ H : Sph ≃ₜ Sph, Trap lam n m = H ⁻¹' nbInf 1 ∧ closure (Trap lam n m) = {x | rcp (H x) ≠ ∞ ∧ low (rcp (H x)) ∈ Metric.closedBall (0 : ℂ) 1} := by
  let hc := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  let f : Circle → Sph := fun z => (Sectors.del Φ b θ₀ (hc.symm z) : Sph)
  have hr : range f = frontier (Trap lam n m) := by
    rw [← T.range_del D.toDiscCoord hlam hn hm hS]; exact hc.symm.surjective.range_comp (fun θ => (Sectors.del Φ b θ₀ θ : Sph))
  obtain ⟨H, hH, hB⟩ := straighten hS (f := f) (continuous_coe.comp ((T.del_cont D.toDiscCoord hlam hn hm).comp hc.symm.continuous))
    (coe_injective.comp ((T.del_inj D.toDiscCoord hlam hn hm hS).comp hc.symm.injective)) (isOpen_Trap hlam hn hm)
    isPreconnected_connectedComponentIn ⟨_, mem_connectedComponentIn zero_mem_basin⟩ hr.symm
  refine ⟨H, hB, ?_⟩
  have key : ∀ x, x ∈ closure (Trap lam n m) ↔ x ∈ Trap lam n m ∨ ∃ z : Circle, x = f z := fun x => by
    rw [closure_eq_self_union_frontier, ← hr]
    exact or_congr Iff.rfl ⟨fun ⟨z, h⟩ => ⟨z, h.symm⟩, fun ⟨z, h⟩ => ⟨z, h.symm⟩⟩
  ext x
  rw [key, hB]
  constructor
  · rintro (h | ⟨z, rfl⟩)
    · have h : H x ∈ nbInf 1 := h
      change rcp (H x) ≠ ∞ ∧ low (rcp (H x)) ∈ _
      induction hy : H x using OnePoint.rec with
      | infty => rw [rcp_infty]; exact ⟨coe_ne_infty _, by rw [low_coe]; exact Metric.mem_closedBall_self zero_le_one⟩
      | coe y =>
        rw [hy, coe_mem_nbInf] at h
        have h0 : y ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
        rw [rcp_coe h0]
        refine ⟨coe_ne_infty _, ?_⟩
        rw [low_coe, mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ h.le
    · change rcp (H (f z)) ≠ ∞ ∧ low (rcp (H (f z))) ∈ _
      rw [hH, rcp_coe (Circle.coe_ne_zero z)]
      refine ⟨coe_ne_infty _, ?_⟩
      rw [low_coe, mem_closedBall_zero_iff, norm_inv, Circle.norm_coe, inv_one]
  · rintro ⟨h1, h2⟩
    change H x ∈ nbInf 1 ∨ _
    induction hy : H x using OnePoint.rec with
    | infty => exact Or.inl (infty_mem_nbInf 1)
    | coe y =>
      rw [hy] at h1 h2
      by_cases h0 : y = 0
      · subst h0; exact absurd rcp_zero h1
      · rw [rcp_coe h0, low_coe, mem_closedBall_zero_iff, norm_inv] at h2
        have h3 : 1 ≤ ‖y‖ := by
          rw [inv_le_one₀ (norm_pos_iff.2 h0)] at h2; exact h2
        rcases h3.lt_or_eq with h4 | h4
        · exact Or.inl (coe_mem_nbInf.2 h4)
        · let z : Circle := ⟨y, mem_sphere_zero_iff_norm.2 h4.symm⟩
          exact Or.inr ⟨z, H.injective (hy.trans (hH z).symm)⟩

/-- a continuous function without zeros on `T̄` has a continuous logarithm -/
theorem trap_log {F : ℂ → ℂ} (hF : ContinuousOn F {z : ℂ | (z : Sph) ∈ closure (Trap lam n m)}) (h0 : ∀ z : ℂ, (z : Sph) ∈ closure (Trap lam n m) → F z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L {z : ℂ | (z : Sph) ∈ closure (Trap lam n m)} ∧ ∀ z : ℂ, (z : Sph) ∈ closure (Trap lam n m) → exp (L z) = F z := by
  obtain ⟨H, hB, hcl⟩ := trap_param D T hlam hn hm hS
  have h1 : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, H.symm (rcp (u : Sph)) ∈ closure (Trap lam n m) := fun u hu => by
    rw [hcl]; change rcp (H (H.symm _)) ≠ ∞ ∧ low (rcp (H (H.symm _))) ∈ Metric.closedBall (0 : ℂ) 1
    rw [H.apply_symm_apply, rcp_rcp]; exact ⟨coe_ne_infty _, hu⟩
  have h2 : ∀ x ∈ closure (Trap lam n m), x ≠ ∞ := fun x hx h =>
    trap_off T.toBranches hlam hn hm hx (D.toDiscCoord.zero_mem_KC hn) (h ▸ mem_connectedComponentIn infty_mem_basin)
  have h3 : ContinuousOn (fun u : ℂ => low (H.symm (rcp (u : Sph)))) (Metric.closedBall 0 1) :=
    low_continuousOn (H.symm.continuous.comp (rcp.continuous.comp continuous_coe)).continuousOn fun u hu => h2 _ (h1 u hu)
  have h4 : MapsTo (fun u : ℂ => low (H.symm (rcp (u : Sph)))) (Metric.closedBall 0 1) {z : ℂ | (z : Sph) ∈ closure (Trap lam n m)} := fun u hu => by
    change ((low _ : ℂ) : Sph) ∈ closure (Trap lam n m); rw [coe_low (h2 _ (h1 u hu))]; exact h1 u hu
  obtain ⟨L, hL, hLe⟩ := cont_log (hF.comp h3 h4) fun u hu => h0 _ (h4 hu)
  have h5 : ∀ z : ℂ, (z : Sph) ∈ closure (Trap lam n m) → rcp (H z) ≠ ∞ ∧ low (rcp (H z)) ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
    rw [hcl] at hz; exact hz
  refine ⟨fun z => L (low (rcp (H z))), hL.comp (low_continuousOn (rcp.continuous.comp (H.continuous.comp continuous_coe)).continuousOn fun z hz => (h5 z hz).1)
    fun z hz => (h5 z hz).2, fun z hz => ?_⟩
  rw [hLe _ (h5 z hz).2]
  change F (low (H.symm (rcp (low (rcp (H z)) : Sph)))) = _
  rw [coe_low (h5 z hz).1, rcp_rcp, H.symm_apply_apply, low_coe]

/-- **Theorem A(b)** for `T`: the inverse `X` of the coordinate `χ : T̄ → 𝔻̄` with `χ^m = φ ∘ R`, normalised by `X(e(-t)) = δ(t)`. -/
theorem trap_coord : ∃ X : ℂ → Sph, ContinuousOn X (Metric.closedBall 0 1) ∧ InjOn X (Metric.closedBall 0 1) ∧ X '' Metric.closedBall 0 1 = closure (Trap lam n m) ∧
    (∀ v ∈ Metric.closedBall (0 : ℂ) 1, Rhat lam n m (X v) = Φ (v ^ m)) ∧ ∀ t, X (ee (-t)) = (Sectors.del Φ b θ₀ t : Sph) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hD := D.toDiscCoord
  have hBo := isOpen_Bas (lam := lam) hlam hn hm
  have hTo := isOpen_Trap (lam := lam) hlam hn hm
  have hRc := Rhat_continuous (lam := lam) hlam hn1 hm
  have hinf : (∞ : Sph) ∈ Bas lam n m := mem_connectedComponentIn infty_mem_basin
  have h0T : ((0 : ℂ) : Sph) ∈ Trap lam n m := mem_connectedComponentIn zero_mem_basin
  have hoff : ∀ x ∈ closure (Trap lam n m), x ∉ Bas lam n m := fun x hx => trap_off T.toBranches hlam hn hm hx (hD.zero_mem_KC hn)
  have hne : ∀ x ∈ closure (Trap lam n m), x ≠ ∞ := fun x hx h => hoff x hx (h ▸ hinf)
  have hTcl : ∀ x, x ∈ closure (Trap lam n m) → x ∈ Trap lam n m ∨ x ∈ frontier (Trap lam n m) := fun x hx => by
    rwa [closure_eq_self_union_frontier] at hx
  have hTB : ∀ x ∈ Trap lam n m, Rhat lam n m x ∈ Bas lam n m := fun x hx => by
    have : x ∈ Rhat lam n m ⁻¹' Bas lam n m := by rw [preimage_Bas hlam hn hm]; exact Or.inr hx
    exact this
  have hFB : ∀ x ∈ frontier (Trap lam n m), Rhat lam n m x ∈ frontier (Bas lam n m) := fun x hx => (preimage_frontier_Bas hlam hn hm x).2 (Or.inr hx)
  -- the inverse of `Φ`
  have himg : Φ '' Metric.closedBall 0 1 = closure (Bas lam n m) := by
    rw [← Metric.ball_union_sphere, image_union, hD.img, hD.bdry, closure_eq_self_union_frontier]
  have hΦi := hD.inj_closed hlam hn hm hS
  obtain ⟨k, hkc, hk⟩ := inv_cont (isCompact_closedBall (0 : ℂ) 1) hD.cont hΦi
  rw [himg] at hkc
  have hk' : ∀ x ∈ closure (Bas lam n m), k x ∈ Metric.closedBall (0 : ℂ) 1 ∧ Φ (k x) = x := fun x hx => by
    rw [← himg] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [hk u hu]; exact ⟨hu, rfl⟩
  have hkB : ∀ x ∈ Bas lam n m, ‖k x‖ < 1 := fun x hx => by
    have hx' := hx
    rw [← hD.img] at hx; obtain ⟨u, hu, rfl⟩ := hx
    rw [hk u (Metric.ball_subset_closedBall hu)]; exact mem_b.1 hu
  have hkF : ∀ x ∈ frontier (Bas lam n m), ‖k x‖ = 1 := fun x hx => by
    rw [← hD.bdry] at hx; obtain ⟨u, hu, rfl⟩ := hx
    rw [hk u (Metric.sphere_subset_closedBall hu)]; exact mem_s.1 hu
  let KT : Set ℂ := {z : ℂ | (z : Sph) ∈ closure (Trap lam n m)}
  let G : ℂ → ℂ := fun z => k (Rhat lam n m z)
  have hRcl : ∀ z ∈ KT, Rhat lam n m (z : Sph) ∈ closure (Bas lam n m) := fun z hz => by
    rcases hTcl _ hz with h | h
    · exact subset_closure (hTB _ h)
    · exact frontier_subset_closure (hFB _ h)
  have hGc : ContinuousOn G KT := hkc.comp (hRc.comp continuous_coe).continuousOn hRcl
  have hGΦ : ∀ z ∈ KT, Φ (G z) = Rhat lam n m (z : Sph) := fun z hz => (hk' _ (hRcl z hz)).2
  have hGcb : ∀ z ∈ KT, ‖G z‖ ≤ 1 := fun z hz => mem_cb.1 (hk' _ (hRcl z hz)).1
  have hG0 : ∀ z ∈ KT, z ≠ 0 → G z ≠ 0 := fun z hz h0 h => by
    have h1 := hGΦ z hz
    rw [h, hD.zero, Rhat_coe h0] at h1; exact infty_ne_coe _ h1
  have h0K : (0 : ℂ) ∈ KT := subset_closure h0T
  have hG00 : G 0 = 0 := by
    change k (Rhat lam n m ((0 : ℂ) : Sph)) = 0
    rw [Rhat_zero, ← hD.zero, hk 0 (Metric.mem_closedBall_self zero_le_one)]
  have hTn : {z : ℂ | (z : Sph) ∈ Trap lam n m} ∈ 𝓝 (0 : ℂ) := (hTo.preimage continuous_coe).mem_nhds h0T
  have hKn : KT ∈ 𝓝 (0 : ℂ) := mem_of_superset hTn fun z hz => subset_closure hz
  -- `F(z) = G(z)/z^m`
  have hlim : Tendsto (fun z => G z / z ^ m) (𝓝[≠] 0) (𝓝 lam⁻¹) := by
    have h1 : Tendsto G (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hGc.continuousAt hKn).tendsto
        rw [hG00] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hKn] with z hz hzK using hG0 z hzK hz
    have h2 : Tendsto (fun z => (low (rcp (Φ (G z))) / G z)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (D.norm.comp h1).inv₀ one_ne_zero
    have h3 : Tendsto (fun z : ℂ => (z ^ (n + m) + lam)⁻¹) (𝓝[≠] 0) (𝓝 lam⁻¹) := by
      have : ContinuousAt (fun z : ℂ => (z ^ (n + m) + lam)⁻¹) 0 :=
        ((continuous_pow (n + m)).add continuous_const).continuousAt.inv₀ (by change (0 : ℂ) ^ (n + m) + lam ≠ 0; rw [zero_pow (by omega), zero_add]; exact hlam)
      have h4 := this.tendsto
      rw [zero_pow (by omega), zero_add] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h4 := h2.mul h3
    rw [one_mul] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hKn] with z hz hzK
    have hz : z ≠ 0 := hz
    have hzm := pow_ne_zero m hz
    have e1 : R lam n m z = (z ^ (n + m) + lam) / z ^ m := by rw [R, pow_add]; field_simp
    rw [hGΦ z hzK, Rhat_coe hz, low_rcp, e1, inv_div, inv_div, mul_comm]
    by_cases h5 : z ^ (n + m) + lam = 0
    · exfalso
      have h6 : Rhat lam n m (z : Sph) = ((0 : ℂ) : Sph) := by rw [Rhat_coe hz, e1, h5, zero_div]
      have h7 := hRcl z hzK
      rw [h6] at h7
      rcases (closure_eq_self_union_frontier (Bas lam n m) ▸ h7 : _ ∈ Bas lam n m ∪ frontier (Bas lam n m)) with h | h
      · exact hD.zero_mem_KC hn h
      · exact zero_notMem_frontier hlam hn hm h
    · field_simp
  let F : ℂ → ℂ := update (fun z => G z / z ^ m) 0 lam⁻¹
  have hFz : ∀ z, z ≠ 0 → F z = G z / z ^ m := fun z hz => update_of_ne hz _ _
  have hFc : ContinuousOn F KT := fun z hz => by
    by_cases h : z = 0
    · subst h; exact (continuousAt_update_same.2 hlim).continuousWithinAt
    · exact (continuousWithinAt_update_of_ne h).2 ((hGc z hz).div (continuous_pow m).continuousWithinAt (pow_ne_zero _ h))
  have hF0 : ∀ z : ℂ, (z : Sph) ∈ closure (Trap lam n m) → F z ≠ 0 := fun z hz => by
    by_cases h : z = 0
    · subst h; rw [show F 0 = lam⁻¹ from update_self ..]; exact inv_ne_zero hlam
    · rw [hFz z h]; exact div_ne_zero (hG0 z hz h) (pow_ne_zero _ h)
  obtain ⟨L, hLc, hLe⟩ := trap_log D T hlam hn hm hS hFc hF0
  let χ : ℂ → ℂ := fun z => z * exp (L z / m)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hχc : ContinuousOn χ KT := continuousOn_id.mul (continuous_exp.comp_continuousOn (hLc.div_const _))
  have hχm : ∀ z ∈ KT, χ z ^ m = G z := fun z hz => by
    change (z * exp (L z / m)) ^ m = _
    rw [mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ hm0, hLe z hz]
    by_cases h : z = 0
    · subst h; rw [zero_pow (by omega), zero_mul, hG00]
    · rw [hFz z h, mul_div_cancel₀ _ (pow_ne_zero _ h)]
  have hχ0 : ∀ z, χ z = 0 ↔ z = 0 := fun z => by
    change z * _ = 0 ↔ _; rw [mul_eq_zero, or_iff_left (exp_ne_zero _)]
  have hχle : ∀ z ∈ KT, ‖χ z‖ ≤ 1 := fun z hz => by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (show m ≠ 0 by omega), ← norm_pow, hχm z hz]; exact hGcb z hz
  have hχT : ∀ z ∈ KT, ‖χ z‖ < 1 ↔ (z : Sph) ∈ Trap lam n m := fun z hz => by
    rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (show m ≠ 0 by omega), ← norm_pow, hχm z hz]
    constructor
    · intro h
      rcases hTcl _ hz with h1 | h1
      · exact h1
      · exact absurd (hkF _ (hFB _ h1)) h.ne
    · exact fun h => hkB _ (hTB _ h)
  have hKc : IsCompact KT := by
    have h1 : KT = low '' closure (Trap lam n m) := by
      ext z; constructor
      · exact fun h => ⟨z, h, rfl⟩
      · rintro ⟨x, hx, rfl⟩; change ((low x : ℂ) : Sph) ∈ closure (Trap lam n m); rw [coe_low (hne x hx)]; exact hx
    rw [h1]
    exact isClosed_closure.isCompact.image_of_continuousOn (low_continuousOn continuousOn_id hne)
  have hχK : IsClosed (χ '' KT) := (hKc.image_of_continuousOn hχc).isClosed
  -- `χ` is onto
  have hsurj : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, ∃ z ∈ KT, χ z = v := by
    have h1 : Metric.ball (0 : ℂ) 1 \ {0} ⊆ χ '' ({z : ℂ | (z : Sph) ∈ Trap lam n m} \ {0}) := by
      refine isPreconnected_punctured.subset_of_closure_inter_subset ?_ ?_ ?_
      · rw [isOpen_iff_mem_nhds]
        rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
        have hzT : (z : Sph) ∈ Trap lam n m := hz
        have hz0 : z ≠ 0 := hz0
        have hN : ({z : ℂ | (z : Sph) ∈ Trap lam n m} \ {0}) ∈ 𝓝 z :=
          ((hTo.preimage continuous_coe).sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩
        have hNK : KT ∈ 𝓝 z := mem_of_superset hN fun w hw => subset_closure hw.1
        have hzK : z ∈ KT := mem_of_mem_nhds hNK
        refine open_of_pow hm (hχc.continuousAt hNK) (fun h => hz0 ((hχ0 z).1 h)) ?_ (image_mem_map hN)
        intro W hW
        have hW' : (fun x => χ x ^ m) ⁻¹' W ∩ {z : ℂ | (z : Sph) ∈ Trap lam n m} ∈ 𝓝 z := inter_mem hW (mem_of_superset hN fun w hw => hw.1)
        have h2 : Rhat lam n m '' ((↑) '' ((fun x => χ x ^ m) ⁻¹' W ∩ {z : ℂ | (z : Sph) ∈ Trap lam n m})) ∈ 𝓝 (Rhat lam n m (z : Sph)) :=
          (Rhat_isOpenMap hlam hn1 hm).image_mem_nhds (isOpenEmbedding_coe.isOpenMap.image_mem_nhds hW')
        rw [hχm z hzK]
        have hb : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (G z) := Metric.isOpen_ball.mem_nhds (mem_b.2 (hkB _ (hTB _ hzT)))
        have h3 : ContinuousAt Φ (G z) := hD.cont.continuousAt (mem_of_superset hb Metric.ball_subset_closedBall)
        rw [← hGΦ z hzK] at h2
        filter_upwards [hb, h3 h2] with u hu1 hu2
        obtain ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, hw3⟩ := hu2
        have h4 : χ w ^ m = u := by
          rw [hχm w (subset_closure hw2)]; change k (Rhat lam n m w) = u
          rw [hw3, hk u (Metric.ball_subset_closedBall hu1)]
        rw [← h4]; exact hw1
      · obtain ⟨z, hz1, hz2⟩ := ((mem_nhdsWithin_of_mem_nhds hTn : _ ∈ 𝓝[≠] (0 : ℂ)) |> fun h => (Filter.inter_mem h self_mem_nhdsWithin) |> Filter.nonempty_of_mem)
        have hzK : z ∈ KT := subset_closure hz1
        exact ⟨χ z, ⟨mem_b.2 ((hχT z hzK).2 hz1), fun h => hz2 ((hχ0 z).1 h)⟩, z, ⟨hz1, hz2⟩, rfl⟩
      · rintro v ⟨hv1, hv2, hv3⟩
        have h2 : v ∈ χ '' KT := closure_minimal (image_mono (show {z : ℂ | (z : Sph) ∈ Trap lam n m} \ {0} ⊆ KT from fun z hz => subset_closure hz.1)) hχK hv1
        obtain ⟨z, hz, rfl⟩ := h2
        exact ⟨z, ⟨(hχT z hz).1 (mem_b.1 hv2), fun h => hv3 ((hχ0 z).2 h)⟩, rfl⟩
    have h2 : Metric.ball (0 : ℂ) 1 ⊆ χ '' KT := fun v hv => by
      by_cases h : v = 0
      · exact ⟨0, h0K, h ▸ (hχ0 0).2 rfl⟩
      · obtain ⟨z, hz, h3⟩ := h1 ⟨hv, h⟩; exact ⟨z, subset_closure hz.1, h3⟩
    intro v hv
    rw [← closure_ball _ one_ne_zero] at hv
    exact closure_minimal h2 hχK hv
  -- `χ` is injective
  have hinj : InjOn χ KT := by
    intro z₁ hz₁ z₂ hz₂ he
    by_cases h0 : z₁ = 0
    · rw [h0, (hχ0 0).2 rfl] at he; rw [h0, (hχ0 z₂).1 he.symm]
    set v := χ z₁ with hv
    have hv0 : v ≠ 0 := fun h => h0 ((hχ0 z₁).1 h)
    set y := R lam n m z₁ with hy
    have hyv : Φ (v ^ m) = (y : Sph) := by rw [hχm z₁ hz₁, hGΦ z₁ hz₁, Rhat_coe h0]
    have hvm : v ^ m ∈ Metric.closedBall (0 : ℂ) 1 := by rw [hχm z₁ hz₁]; exact mem_cb.2 (hGcb _ hz₁)
    have hPy := (monic_P (lam := lam) (m := m) hn1 y).ne_zero
    let Q : Finset ℂ := (P lam n m y).roots.toFinset
    have hQ : ∀ z, z ∈ Q ↔ z ≠ 0 ∧ R lam n m z = y := fun z => by
      rw [Multiset.mem_toFinset, mem_roots hPy]; exact root_iff hlam hn1 hm
    have hQc : Q.card ≤ n + m := by
      rw [← natDegree_P (lam := lam) (m := m) hn1 y]
      exact (Multiset.toFinset_card_le _).trans (card_roots' _)
    let S : Finset ℂ := Q.filter (· ∈ KT)
    have hS1 : ∀ z, z ∈ S ↔ (z ≠ 0 ∧ R lam n m z = y) ∧ z ∈ KT := fun z => by rw [Finset.mem_filter, hQ]
    have hSv : ∀ z ∈ S, χ z ^ m = v ^ m := fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := (hS1 z).1 hz
      rw [hχm z h3]; change k _ = _; rw [Rhat_coe h1, h2, ← hyv, hk _ hvm]
    have hScard : S.card ≤ m := by
      rcases (hχle z₁ hz₁).lt_or_eq with hlt | heq
      · have hvm1 : ‖v ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
        obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (v ^ m) (show 0 < n by omega)
        have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hu; exact pow_ne_zero m hv0 hu.symm
        have hA : ∀ w ∈ rts n u, ‖w‖ < 1 ∧ w ≠ 0 ∧ w ^ n = v ^ m := fun w hw => by
          have h1 := (mem_rts hn1 hu0).1 hw
          rw [hu] at h1
          refine ⟨?_, ?_, h1⟩
          · rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow, h1]; exact hvm1
          · rintro rfl; rw [zero_pow (by omega)] at h1; exact pow_ne_zero m hv0 h1.symm
        have hAi : ∀ w ∈ rts n u, Φ w ≠ ∞ := fun w hw h => (hA w hw).2.1 (hΦi (mem_cb.2 (hA w hw).1.le) (Metric.mem_closedBall_self zero_le_one) (h.trans hD.zero.symm))
        let A : Finset ℂ := (rts n u).image fun w => low (Φ w)
        have hAc : A.card = n := by
          rw [Finset.card_image_of_injOn, card_rts hn1 hu0]
          intro w hw w' hw' h
          have h1 := congrArg ((↑) : ℂ → Sph) h
          simp only [coe_low (hAi w hw), coe_low (hAi w' hw')] at h1
          exact hΦi (mem_cb.2 (hA w hw).1.le) (mem_cb.2 (hA w' hw').1.le) h1
        have hAB : ∀ a ∈ A, (a : Sph) ∈ Bas lam n m ∧ a ∈ Q := fun a ha => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
          have h1 : (low (Φ w) : Sph) ∈ Bas lam n m := by rw [coe_low (hAi w hw)]; exact hD.mem_Bas (hA w hw).1
          refine ⟨h1, (hQ _).2 ?_⟩
          have h2 : low (Φ w) ≠ 0 := fun h => hD.zero_mem_KC hn (h ▸ h1)
          refine ⟨h2, coe_injective ?_⟩
          rw [← Rhat_coe h2, coe_low (hAi w hw), hD.conj w (mem_cb.2 (hA w hw).1.le), (hA w hw).2.2, hyv]
        have hd : Disjoint A S := Finset.disjoint_left.2 fun a h1 h2 => hoff _ ((hS1 a).1 h2).2 (hAB a h1).1
        have h1 : (A ∪ S).card ≤ n + m := (Finset.card_le_card (Finset.union_subset (fun a h => (hAB a h).2) (Finset.filter_subset _ _))).trans hQc
        rw [Finset.card_union_of_disjoint hd, hAc] at h1; omega
      · have h1 : ∀ z ∈ S, ∃ t, z = Sectors.del Φ b θ₀ t ∧ ee (-t) ∈ rts m v := fun z hz => by
          obtain ⟨⟨h1, h2⟩, h3⟩ := (hS1 z).1 hz
          have h4 : ‖χ z‖ = 1 := by
            rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show m ≠ 0 by omega), ← norm_pow, hSv z hz, norm_pow, heq, one_pow]
          have h5 : (z : Sph) ∈ frontier (Trap lam n m) := by
            rcases hTcl _ h3 with h | h
            · exact absurd h4 ((hχT z h3).2 h).ne
            · exact h
          rw [← T.range_del hD hlam hn hm hS] at h5
          obtain ⟨t, ht⟩ := h5
          have ht : z = Sectors.del Φ b θ₀ t := (coe_injective ht).symm
          refine ⟨t, ht, (mem_rts hm hv0).2 ?_⟩
          refine hΦi (mem_cb.2 (by rw [norm_pow, ee_norm, one_pow])) hvm ?_
          rw [hyv, ← h2, ht, (T.rays hD hlam hn hm hS).R_δ, hD.coe_gam hlam hn hm, ← ee_nsmul, smul_neg]
        choose! t ht1 ht2 using h1
        rw [← card_rts hm hv0]
        refine Finset.card_le_card_of_injOn (fun z => ee (-t z)) ht2 fun z hz w hw h => ?_
        rw [ht1 z hz, ht1 w hw, neg_injective (ee_inj h)]
    have hSu : SurjOn χ S (rts m v) := fun w hw => by
      have h1 := (mem_rts hm hv0).1 hw
      have h2 : ‖w‖ ≤ 1 := by
        rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (show m ≠ 0 by omega), ← norm_pow, h1, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hχle z₁ hz₁)
      obtain ⟨z, hz, rfl⟩ := hsurj w (mem_cb.2 h2)
      have h3 : z ≠ 0 := fun h => by
        rw [(hχ0 z).2 h, zero_pow (by omega)] at h1; exact pow_ne_zero m hv0 h1.symm
      refine ⟨z, (hS1 z).2 ⟨⟨h3, coe_injective ?_⟩, hz⟩, rfl⟩
      rw [← Rhat_coe h3, ← hGΦ z hz, ← hχm z hz, h1, hyv]
    refine Finset.injOn_of_surjOn_of_card_le χ (fun z hz => (mem_rts hm hv0).2 (hSv z hz)) hSu (by rw [card_rts hm hv0]; exact hScard) ?_ ?_ he
    · exact (hS1 _).2 ⟨⟨h0, rfl⟩, hz₁⟩
    · have h3 : z₂ ≠ 0 := fun h => hv0 (by rw [he, (hχ0 z₂).2 h])
      refine (hS1 _).2 ⟨⟨h3, coe_injective ?_⟩, hz₂⟩
      rw [← Rhat_coe h3, ← hGΦ z₂ hz₂, ← hχm z₂ hz₂, ← he, hyv]
  have hχimg : χ '' KT = Metric.closedBall 0 1 := subset_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact mem_cb.2 (hχle z hz)) fun v hv => hsurj v hv
  obtain ⟨X₀, hXc, hX⟩ := inv_cont hKc hχc hinj
  rw [hχimg] at hXc
  have hX' : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, X₀ v ∈ KT ∧ χ (X₀ v) = v := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hsurj v hv; rw [hX z hz]; exact ⟨hz, rfl⟩
  -- the normalisation
  have hdK : ∀ t, Sectors.del Φ b θ₀ t ∈ KT := fun t => frontier_subset_closure (T.del_mem hD hlam hn hm hS t)
  have hR := (T.rays hD hlam hn hm hS)
  have hdm : ∀ t, χ (Sectors.del Φ b θ₀ t) ^ m = ee (-t) ^ m := fun t => by
    rw [hχm _ (hdK t)]; change k _ = _
    rw [Rhat_coe (hR.ne_δ t), hR.R_δ, hD.coe_gam hlam hn hm, hk _ (mem_cb.2 (ee_norm _).le), ← ee_nsmul, smul_neg]
  let c : UnitAddCircle → ℂ := fun t => χ (Sectors.del Φ b θ₀ t) * ee t
  have hcm : ∀ t, c t ^ m = 1 := fun t => by
    change (_ * _) ^ m = 1
    rw [mul_pow, hdm, ← mul_pow, ← ee_add, neg_add_cancel]
    simp [ee]
  have hcc : Continuous c := (hχc.comp_continuous hR.cont_δ hdK).mul ee_cont
  have hc : ∀ t, χ (Sectors.del Φ b θ₀ t) = c 0 * ee (-t) := fun t => by
    rw [← root_const hm hcc hcm t 0]
    change _ = χ (Sectors.del Φ b θ₀ t) * ee t * ee (-t)
    rw [mul_assoc, ← ee_add, add_neg_cancel]; simp [ee]
  have hc1 : ‖c 0‖ = 1 := norm_eq_one_of_pow_eq_one (hcm 0) (by omega)
  have hc0 : c 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hcb : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, c 0 * v ∈ Metric.closedBall (0 : ℂ) 1 := fun v hv => by
    rw [mem_cb, norm_mul, hc1, one_mul]; exact mem_cb.1 hv
  refine ⟨fun v => (X₀ (c 0 * v) : Sph), continuous_coe.comp_continuousOn (hXc.comp (continuous_const.mul continuous_id).continuousOn hcb), ?_, ?_, ?_, ?_⟩
  · intro v hv w hw h
    have h1 := congrArg χ (coe_injective h)
    rw [(hX' _ (hcb v hv)).2, (hX' _ (hcb w hw)).2] at h1
    exact mul_left_cancel₀ hc0 h1
  · ext x; constructor
    · rintro ⟨v, hv, rfl⟩; exact (hX' _ (hcb v hv)).1
    · intro hx
      have hx' : low x ∈ KT := by change ((low x : ℂ) : Sph) ∈ closure (Trap lam n m); rw [coe_low (hne x hx)]; exact hx
      refine ⟨(c 0)⁻¹ * χ (low x), ?_, ?_⟩
      · rw [mem_cb, norm_mul, norm_inv, hc1, inv_one, one_mul]; exact hχle _ hx'
      · beta_reduce; rw [mul_inv_cancel_left₀ hc0, hX _ hx', coe_low (hne x hx)]
  · intro v hv
    beta_reduce
    rw [← hGΦ _ (hX' _ (hcb v hv)).1, ← hχm _ (hX' _ (hcb v hv)).1, (hX' _ (hcb v hv)).2, mul_pow, hcm, one_mul]
  · intro t
    beta_reduce; rw [← hc t, hX _ (hdK t)]

end Gasket
