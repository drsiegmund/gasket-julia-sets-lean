import Gasket.CellsFull
import Gasket.Conformal
import Gasket.Periodic
import Gasket.TheoremC
import Mathlib.Analysis.Convex.Contractible

/-!
# No periodic Fatou components outside the basin

For a map with (G) no component of the complement of `J` outside the basin of `∞` is mapped into itself by an iterate of `R`
(`Sectors.no_periodic_comp`). This replaces, for the maps of the article, the classification of the periodic Fatou components.
-/

namespace Gasket

open Complex Function Set Filter Topology
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-! ### Iterates of `R` in the plane -/

section iterates

variable (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include hlam hn hm

theorem iter_cont (p : ℕ) : Continuous (Rhat lam n m)^[p] := (Rhat_continuous hlam (by omega) hm).iterate p

/-- the iterate `R^p` in the coordinate `z` -/
theorem iter_analytic (p : ℕ) {z : ℂ} (h : (Rhat lam n m)^[p] (z : Sph) ≠ ∞) :
    AnalyticAt ℂ (fun w : ℂ => low ((Rhat lam n m)^[p] (w : Sph))) z := by
  induction p with
  | zero => exact analyticAt_id
  | succ p ih =>
    rw [iterate_succ_apply'] at h
    have h1 : (Rhat lam n m)^[p] (z : Sph) ≠ ∞ := fun e => h (by rw [e, Rhat_infty])
    have h2 : (Rhat lam n m)^[p] (z : Sph) ≠ ((0 : ℂ) : Sph) := fun e => h (by rw [e, Rhat_zero])
    have h3 : low ((Rhat lam n m)^[p] (z : Sph)) ≠ 0 := fun e => h2 (by rw [← coe_low h1, e])
    have hd : DifferentiableOn ℂ (R lam n m) {z | z ≠ 0} := fun w hw => (hasDerivAt_R hw).differentiableAt.differentiableWithinAt
    have h4 : AnalyticAt ℂ (R lam n m) (low ((Rhat lam n m)^[p] (z : Sph))) := hd.analyticAt (isOpen_ne.mem_nhds h3)
    refine (AnalyticAt.comp (g := R lam n m) (f := fun w : ℂ => low ((Rhat lam n m)^[p] (w : Sph))) h4 (ih h1)).congr ?_
    have hc : ContinuousAt (fun w : ℂ => (Rhat lam n m)^[p] (w : Sph)) z := ((iter_cont hlam hn hm p).comp continuous_coe).continuousAt
    filter_upwards [hc.eventually (isOpen_ne.mem_nhds h1), hc.eventually (isOpen_ne.mem_nhds h2)] with w hw1 hw2
    have h5 : low ((Rhat lam n m)^[p] (w : Sph)) ≠ 0 := fun e => hw2 (by rw [← coe_low hw1, e])
    simp only [comp_apply]
    rw [iterate_succ_apply', ← coe_low hw1, Rhat_coe h5, low_coe, low_coe]

omit hlam hm in
/-- large points stay large -/
theorem nbInf_maps {ρ : ℝ} (hρ : 3 + ‖lam‖ ≤ ρ) (j : ℕ) {x : Sph} (hx : x ∈ nbInf ρ) : (Rhat lam n m)^[j] x ∈ nbInf ρ := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [iterate_succ_apply']
    generalize (Rhat lam n m)^[j] x = y at ih
    induction y using OnePoint.rec with
    | infty => rw [Rhat_infty]; exact infty_mem_nbInf ρ
    | coe z =>
      have h1 := coe_mem_nbInf.1 ih
      have h0 := norm_nonneg lam
      have h2 := escape (m := m) hn (lt_of_le_of_lt hρ h1)
      rw [Rhat_coe (norm_pos_iff.1 (by linarith)), coe_mem_nbInf]
      linarith

/-- near a point of the basin the late iterates are large -/
theorem late_large {x : Sph} (hx : x ∈ basin lam n m) {ρ : ℝ} (hρ : 3 + ‖lam‖ ≤ ρ) :
    ∃ j₀, ∀ᶠ y in 𝓝 x, ∀ j ≥ j₀, (Rhat lam n m)^[j] y ∈ nbInf ρ := by
  have h1 : ∀ᶠ k in atTop, (Rhat lam n m)^[k] x ∈ nbInf ρ :=
    (show Tendsto _ _ _ from hx).eventually ((isOpen_nbInf ρ).mem_nhds (infty_mem_nbInf ρ))
  obtain ⟨j₀, hj⟩ := h1.exists
  refine ⟨j₀, ?_⟩
  filter_upwards [(iter_cont hlam hn hm j₀).continuousAt.eventually ((isOpen_nbInf ρ).mem_nhds hj)] with y hy j hjj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjj
  rw [add_comm, iterate_add_apply]
  exact nbInf_maps hn hρ i hy

/-- fixed points of iterates are isolated -/
theorem fixed_isolated {p : ℕ} (hp : 0 < p) {a : ℂ} (ha : (Rhat lam n m)^[p] (a : Sph) = a) :
    ∀ᶠ z : ℂ in 𝓝[≠] a, low ((Rhat lam n m)^[p] (z : Sph)) ≠ z := by
  have han : ∀ {a : ℂ}, (Rhat lam n m)^[p] (a : Sph) = a → AnalyticAt ℂ (fun w : ℂ => low ((Rhat lam n m)^[p] (w : Sph))) a := fun ha =>
    iter_analytic hlam hn hm p (by rw [ha]; exact coe_ne_infty _)
  refine ((han ha).eventually_eq_or_eventually_ne analyticAt_id).resolve_left fun h => ?_
  -- the points near which `R^p` is the identity form an open and closed set
  set S : Set Sph := {x | ∀ᶠ y in 𝓝 x, (Rhat lam n m)^[p] y = y} with hS
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => (eventually_eventually_nhds.2 hx)
  have hfc : IsClosed {x : Sph | (Rhat lam n m)^[p] x = x} := isClosed_eq (iter_cont hlam hn hm p) continuous_id
  have hSf : S ⊆ {x : Sph | (Rhat lam n m)^[p] x = x} := fun x hx => Eventually.self_of_nhds hx
  -- `R^p` as a map of the plane near a fixed point
  have hloc : ∀ {a : ℂ}, (Rhat lam n m)^[p] (a : Sph) = a → (∀ᶠ z : ℂ in 𝓝 a, low ((Rhat lam n m)^[p] (z : Sph)) = z) → (a : Sph) ∈ S := by
    intro a ha h
    have hc : ContinuousAt (fun w : ℂ => (Rhat lam n m)^[p] (w : Sph)) a := ((iter_cont hlam hn hm p).comp continuous_coe).continuousAt
    have h1 : ∀ᶠ z : ℂ in 𝓝 a, (Rhat lam n m)^[p] (z : Sph) = z := by
      filter_upwards [h, hc.eventually (isOpen_ne.mem_nhds (by rw [ha]; exact coe_ne_infty _ : (Rhat lam n m)^[p] (a : Sph) ≠ ∞))] with z hz hz'
      rw [← coe_low hz', hz]
    change ∀ᶠ y in 𝓝 (a : Sph), _
    rw [nhds_coe_eq, eventually_map]
    exact h1
  have hSc : IsClosed S := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxf : (Rhat lam n m)^[p] x = x := closure_minimal hSf hfc hx
    induction x using OnePoint.rec with
    | infty =>
      exfalso
      -- finite fixed points are not large
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ (isOpen_nbInf (3 + ‖lam‖)) (infty_mem_nbInf _)
      obtain ⟨y', ⟨hy1', hy2'⟩, hy3⟩ : ∃ y' ∈ nbInf (3 + ‖lam‖) ∩ S, y' ≠ ∞ := by
        by_contra hcon
        push Not at hcon
        have h1 : nbInf (3 + ‖lam‖) ∩ S ⊆ {∞} := fun y hy => hcon y hy
        have h2 : IsOpen ({∞} : Set Sph) := by
          have h3 : nbInf (3 + ‖lam‖) ∩ S = {∞} := subset_antisymm h1 (singleton_subset_iff.2 ((hcon y ⟨hy1, hy2⟩) ▸ ⟨hy1, hy2⟩))
          rw [← h3]
          exact (isOpen_nbInf _).inter hSo
        obtain ⟨ρ, -, h4⟩ := exists_nbInf_subset h2 rfl
        have h5 : (((|ρ| + 1 : ℝ) : ℂ) : Sph) ∈ nbInf ρ := by
          rw [coe_mem_nbInf, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          linarith [le_abs_self ρ]
        exact coe_ne_infty _ (h4 h5)
      have hyb := nbInf_subset_basin (m := m) hn hy1'
      have h2 : ∀ k, (Rhat lam n m)^[p * k] y' = y' := fun k => by rw [iterate_mul]; exact iterate_fixed (hSf hy2') k
      have h3 : Tendsto (fun k => (Rhat lam n m)^[p * k] y') atTop (𝓝 ∞) :=
        (show Tendsto _ _ _ from hyb).comp (tendsto_id.const_mul_atTop' hp)
      simp only [h2] at h3
      exact hy3 (tendsto_nhds_unique tendsto_const_nhds h3)
    | coe a =>
      refine hloc hxf (((han hxf).eventually_eq_or_eventually_ne analyticAt_id).resolve_right fun h1 => ?_)
      obtain ⟨O, hO, hOo, haO⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
      obtain ⟨y, ⟨y, hyO, rfl⟩, hyS⟩ := mem_closure_iff.1 hx _ (isOpen_image_coe.2 hOo) ⟨a, haO, rfl⟩
      have hO' : IsOpen (O ∩ ((↑) : ℂ → Sph) ⁻¹' S) := hOo.inter (hSo.preimage continuous_coe)
      obtain ⟨z, hz, hza⟩ : ∃ z ∈ O ∩ ((↑) : ℂ → Sph) ⁻¹' S, z ≠ a := by
        by_contra hcon
        push Not at hcon
        have h2 : O ∩ ((↑) : ℂ → Sph) ⁻¹' S = {a} := subset_antisymm (fun z hz => hcon z hz)
          (singleton_subset_iff.2 (hcon y ⟨hyO, hyS⟩ ▸ ⟨hyO, hyS⟩))
        exact not_isOpen_singleton a (h2 ▸ hO')
      exact hO hz.1 hza (by rw [hSf hz.2, low_coe]; rfl)
  have hSu : S = univ := by
    rcases isClopen_iff.1 ⟨hSc, hSo⟩ with h1 | h1
    · exact absurd (hloc ha h) (by rw [h1]; exact notMem_empty _)
    · exact h1
  have h1 : (Rhat lam n m)^[p] ((0 : ℂ) : Sph) = ((0 : ℂ) : Sph) := hSf (hSu ▸ mem_univ _)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty] at h1
  exact coe_ne_infty _ h1.symm

theorem fixed_finite {p : ℕ} (hp : 0 < p) : {z : ℂ | (Rhat lam n m)^[p] (z : Sph) = z}.Finite := by
  have hcl : IsClosed {z : ℂ | (Rhat lam n m)^[p] (z : Sph) = z} := isClosed_eq ((iter_cont hlam hn hm p).comp continuous_coe) continuous_coe
  have hsub : {z : ℂ | (Rhat lam n m)^[p] (z : Sph) = z} ⊆ Metric.closedBall 0 (3 + ‖lam‖) := by
    intro z hz
    by_contra h1
    rw [mem_closedBall_zero_iff, not_le] at h1
    have hyb := nbInf_subset_basin (lam := lam) (m := m) hn (coe_mem_nbInf.2 h1)
    have h2 : ∀ k, (Rhat lam n m)^[p * k] (z : Sph) = z := fun k => by rw [iterate_mul]; exact iterate_fixed hz k
    have h3 : Tendsto (fun k => (Rhat lam n m)^[p * k] (z : Sph)) atTop (𝓝 ∞) :=
      (show Tendsto _ _ _ from hyb).comp (tendsto_id.const_mul_atTop' hp)
    simp only [h2] at h3
    exact coe_ne_infty _ (tendsto_nhds_unique tendsto_const_nhds h3)
  by_contra hinf
  obtain ⟨a, -, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall _ _) hsub
  have haf : a ∈ {z : ℂ | (Rhat lam n m)^[p] (z : Sph) = z} := hcl.closure_eq ▸ (mem_closure_iff_clusterPt.2 ha.clusterPt)
  obtain ⟨z, hz1, hz2⟩ := ((accPt_iff_frequently_nhdsNE.1 ha).and_eventually (fixed_isolated hlam hn hm hp haf)).exists
  exact hz2 (by rw [show (Rhat lam n m)^[p] (z : Sph) = z from hz1, low_coe])

end iterates

/-! ### The periodic components -/

namespace Sectors

variable [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
include D hlam hn hm hS

omit [NeZero (n + m)] in
/-- `log (z - ζ)` in the domain outside `β`, for `ζ` not in this domain -/
theorem log_exists {ζ : ℂ} (hζ : (ζ : Sph) ∉ Om lam n m) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ {z : ℂ | (z : Sph) ∈ Om lam n m} ∧ ∀ z ∈ {z : ℂ | (z : Sph) ∈ Om lam n m}, exp (ℓ z) = z - ζ := by
  obtain ⟨κ, hκ, hκi, hκim, hκb, k', hk', hk'm, hκk, hkκ⟩ := D.disc_param hlam hn hm hS
  have hfr : ∀ z, ‖z‖ = 1 → (κ z : Sph) ∈ frontier (Bas lam n m) := by
    intro z hz
    obtain ⟨θ, rfl⟩ := ee_surj hz
    rw [hκb, ← D.range_gam hlam hn hm]
    exact ⟨θ, rfl⟩
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, κ z - ζ ≠ 0 := by
    intro z hz e
    have hzζ : κ z = ζ := sub_eq_zero.1 e
    have h1 : (κ z : Sph) ∉ Bas lam n m := by
      have : (κ z : Sph) ∈ (Bas lam n m)ᶜ := hκim ▸ ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
      exact this
    have h2 : (κ z : Sph) ∈ closure (Bas lam n m) := by
      rw [hzζ]
      exact not_not.1 hζ
    have h3 : (κ z : Sph) ∈ frontier (Bas lam n m) := by
      rw [(isOpen_Bas hlam hn hm).frontier_eq]
      exact ⟨h2, h1⟩
    rw [← D.range_gam hlam hn hm] at h3
    obtain ⟨θ, h3⟩ := h3
    have h4 : κ (ee θ) = κ z := by rw [hκb]; exact coe_injective h3
    have h5 := hκi (mem_cb.2 (ee_norm θ).le) (Metric.ball_subset_closedBall hz) h4
    rw [← h5, mem_b, ee_norm] at hz
    exact lt_irrefl _ hz
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
    change SimplyConnectedSpace (Metric.ball (0 : ℂ) 1)
    infer_instance
  obtain ⟨L, hL, hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc Metric.isOpen_ball
    ((hκ.mono Metric.ball_subset_closedBall).sub continuousOn_const) (by
      rintro ⟨z, hz, h⟩
      exact hne z hz h)
  have hmem : ∀ z ∈ {z : ℂ | (z : Sph) ∈ Om lam n m}, k' (z : Sph) ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h1 := hk'm (Om_sub hz)
    rw [mem_b]
    refine lt_of_le_of_ne (mem_cb.1 h1) fun h2 => ?_
    have h3 := hfr _ h2
    rw [hκk _ (Om_sub hz)] at h3
    exact hz (frontier_subset_closure h3)
  refine ⟨fun z => L (k' (z : Sph)), hL.comp (hk'.comp continuous_coe.continuousOn fun z hz => Om_sub hz) hmem, fun z hz => ?_⟩
  have h1 := hLe (hmem z hz)
  have h2 : κ (k' (z : Sph)) = z := coe_injective (hκk _ (Om_sub hz))
  change exp (L (k' (z : Sph))) = κ (k' (z : Sph)) - ζ at h1
  rw [h1, h2]

include T hG

/-- **For a map with (G) no Fatou component outside the basin is periodic.** -/
theorem no_periodic_comp {W₀ : Set Sph} (hW : W₀ ∈ Comps (Julia lam n m)) (hWb : Disjoint W₀ (basin lam n m)) {p : ℕ} (hp : 0 < p)
    (hmap : MapsTo (Rhat lam n m)^[p] W₀ W₀) : False := by
  obtain ⟨x₀, hx₀, hW₀⟩ := hW
  have hbo := isOpen_basin (lam := lam) hlam hn hm
  have hBo := isOpen_Bas (lam := lam) hlam hn hm
  have hJc : IsClosed (Julia lam n m) := isClosed_frontier
  have hWo : IsOpen W₀ := hW₀ ▸ hJc.isOpen_compl.connectedComponentIn
  have hWc : IsPreconnected W₀ := hW₀ ▸ isPreconnected_connectedComponentIn
  have hx₀W : x₀ ∈ W₀ := hW₀ ▸ mem_connectedComponentIn hx₀
  have hBb : Bas lam n m ⊆ basin lam n m := connectedComponentIn_subset _ _
  have hWΩ : W₀ ⊆ Om lam n m := fun x hx h =>
    Set.disjoint_left.1 ((hWb.mono_right hBb).closure_right hWo) hx h
  -- the inverse branch
  obtain ⟨w, hw, hWw⟩ : ∃ w : List (ZMod (n + m)), w.length = p ∧ W₀ ⊆ interior (cell lam n m b w) := by
    have h1 : W₀ ⊆ (Rhat lam n m)^[p] ⁻¹' (closure (Bas lam n m))ᶜ := fun x hx => hWΩ (hmap hx)
    obtain ⟨w, hw, h2⟩ := (T.cells_G D hlam hn hm hS hG p _).1 ⟨x₀, h1 hx₀W, rfl⟩
    exact ⟨w, hw, h2 ▸ hWc.subset_connectedComponentIn hx₀W h1⟩
  have hBrR : ∀ x ∈ W₀, BrS b w ((Rhat lam n m)^[p] x) = x := by
    intro x hx
    have h1 := hWw hx
    rw [T.interior_cell D hlam hn hm hG] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    rw [← hw, T.R_BrS D hlam hn hm w (Om_sub hy)]
  have hRBr : ∀ x ∈ Om lam n m, (Rhat lam n m)^[p] (BrS b w x) = x := fun x hx => by
    rw [← hw]
    exact T.R_BrS D hlam hn hm w (Om_sub hx)
  have hBrΩ : ∀ x ∈ Om lam n m, BrS b w x ∈ Om lam n m := by
    intro x hx
    have : ∀ w : List (ZMod (n + m)), BrS b w x ∈ Om lam n m := by
      intro w
      induction w with
      | nil => exact hx
      | cons j w ih => exact (T.brS_Om D hlam hn hm j ⟨_, ih, rfl⟩).1
    exact this w
  have hinf : ∀ x ∈ Om lam n m, x ≠ ∞ := fun x hx h => Om_sub hx (h ▸ mem_connectedComponentIn infty_mem_basin)
  -- in the plane
  set Ω : Set ℂ := {z : ℂ | (z : Sph) ∈ Om lam n m} with hΩ
  set W : Set ℂ := {z : ℂ | (z : Sph) ∈ W₀} with hWdef
  set f : ℂ → ℂ := fun z => low ((Rhat lam n m)^[p] (z : Sph)) with hf
  set g : ℂ → ℂ := fun z => low (BrS b w (z : Sph)) with hg
  have hcf : ∀ z ∈ W, ((f z : ℂ) : Sph) = (Rhat lam n m)^[p] (z : Sph) := fun z hz => coe_low (hinf _ (hWΩ (hmap hz)))
  have hcg : ∀ z ∈ Ω, ((g z : ℂ) : Sph) = BrS b w (z : Sph) := fun z hz => coe_low (hinf _ (hBrΩ _ hz))
  have hBrW : ∀ x ∈ W₀, BrS b w x ∈ W₀ := by
    have h1 : IsPreconnected (BrS b w '' W₀) := hWc.image _ ((BrS_cont T.toBranches hlam hn hm w).mono fun x hx => Om_sub (hWΩ hx))
    have h2 : BrS b w '' W₀ ⊆ (Julia lam n m)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ h3
      have h4 : (Rhat lam n m)^[p] (BrS b w x) ∈ Julia lam n m := by
        have : ∀ k, (Rhat lam n m)^[k] (BrS b w x) ∈ Julia lam n m := by
          intro k
          induction k with
          | zero => exact h3
          | succ k ih => rw [iterate_succ_apply']; exact (R_mem_Julia hlam hn hm _).2 ih
        exact this p
      rw [hRBr x (hWΩ hx)] at h4
      exact connectedComponentIn_subset (Julia lam n m)ᶜ x₀ (hW₀ ▸ hx) h4
    have h3 : x₀ ∈ BrS b w '' W₀ := ⟨_, hmap hx₀W, hBrR x₀ hx₀W⟩
    intro x hx
    have h4 := h1.subset_connectedComponentIn h3 h2 ⟨x, hx, rfl⟩
    rwa [← hW₀] at h4
  have hcoeo : IsOpenMap ((↑) : ℂ → Sph) := isOpenEmbedding_coe.isOpenMap
  have hpre : ∀ X : Set Sph, IsPreconnected X → (∀ x ∈ X, x ≠ ∞) → IsPreconnected {z : ℂ | (z : Sph) ∈ X} := fun X hX h =>
    hX.preimage_of_isOpenMap coe_injective hcoeo fun x hx => ⟨low x, coe_low (h x hx)⟩
  have P : Per Ω W f g := by
    refine ⟨isClosed_closure.isOpen_compl.preimage continuous_coe, hpre _ (Omega_conn D hlam hn hm hS) hinf, ?_, hWo.preimage continuous_coe,
      hpre _ hWc (fun x hx => hinf x (hWΩ hx)), fun z hz => hWΩ hz, ?_, ?_, T.BrS_diff D hlam hn hm hG w, ?_, ?_, ?_, ?_⟩
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3 + ‖lam‖)).subset fun z hz => ?_
      by_contra h1
      rw [mem_closedBall_zero_iff, not_le] at h1
      refine Om_sub hz ((isPreconnected_nbInf (by positivity : (0 : ℝ) < 3 + ‖lam‖)).subset_connectedComponentIn (infty_mem_nbInf _)
        (nbInf_subset_basin hn) (coe_mem_nbInf.2 h1))
    · intro z hz
      exact (iter_analytic hlam hn hm p (hinf _ (hWΩ (hmap hz)))).differentiableAt.differentiableWithinAt
    · intro z hz
      change ((f z : ℂ) : Sph) ∈ W₀
      rw [hcf z hz]
      exact hmap hz
    · intro z hz
      change ((g z : ℂ) : Sph) ∈ Om lam n m
      rw [hcg z hz]
      exact hBrΩ _ hz
    · intro z hz
      change ((g z : ℂ) : Sph) ∈ W₀
      rw [hcg z (hWΩ hz)]
      exact hBrW _ hz
    · intro z hz
      change low (BrS b w ((f z : ℂ) : Sph)) = z
      rw [hcf z hz, hBrR _ hz, low_coe]
    · intro z hz
      change low ((Rhat lam n m)^[p] ((g z : ℂ) : Sph)) = z
      rw [hcg z (hWΩ hz), hRBr _ (hWΩ hz), low_coe]
  -- iterates
  have hciter : ∀ k, ∀ z ∈ W, ((f^[k] z : ℂ) : Sph) = (Rhat lam n m)^[p * k] (z : Sph) := by
    intro k z hz
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hcf _ (P.iter_W k hz), ih, Nat.mul_succ, add_comm, iterate_add_apply]
  have hgiter : ∀ k, ∀ z ∈ Ω, (Rhat lam n m)^[p * k] ((g^[k] z : ℂ) : Sph) = z := by
    intro k z hz
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', hcg _ (P.giter_Ω k hz), Nat.mul_succ, iterate_add_apply, hRBr _ (P.giter_Ω k hz), ih]
  -- the open set
  set V : Set ℂ := {z : ℂ | (z : Sph) ∈ Trap lam n m} with hV
  have hVo : IsOpen V := (isOpen_Trap hlam hn hm).preimage continuous_coe
  have hVΩ : V ⊆ Ω := by
    intro z hz h
    have h1 : Disjoint (Trap lam n m) (Bas lam n m) := Set.disjoint_left.2 fun x hx hx' => T.Trap_off D hlam hn hm hx hx'
    exact Set.disjoint_left.1 (h1.closure_right (isOpen_Trap hlam hn hm)) hz h
  have hVb : ∀ z ∈ V, (z : Sph) ∈ basin lam n m := fun z hz => connectedComponentIn_subset _ _ hz
  set B : Set ℂ := {z : ℂ | (z : Sph) ∈ basin lam n m} with hB
  have hclB : ∀ z : ℂ, (z : Sph) ∈ closure (basin lam n m) → z ∈ closure B := fun z hz => by
    have h1 := hcoeo.preimage_closure_eq_closure_preimage continuous_coe (basin lam n m)
    exact h1 ▸ hz
  have hJi : interior {z : ℂ | (z : Sph) ∈ Julia lam n m} = ∅ := by
    rw [← subset_empty_iff]
    intro z hz
    have h1 : ((↑) : ℂ → Sph) '' interior {z : ℂ | (z : Sph) ∈ Julia lam n m} ⊆ interior (Julia lam n m) :=
      interior_maximal (by rintro _ ⟨y, hy, rfl⟩; exact interior_subset (s := {z : ℂ | (z : Sph) ∈ Julia lam n m}) hy) (hcoeo _ isOpen_interior)
    have h2 := h1 ⟨z, hz, rfl⟩
    rw [Julia, ← frontier_compl, interior_frontier hbo.isClosed_compl] at h2
    exact h2
  have hlim : ∀ v ∈ V, ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ z, Tendsto (fun k => g^[k] v) U (𝓝 z) →
      z ∈ {z : ℂ | (z : Sph) ∈ Julia lam n m} := by
    intro v hv U hU z hz
    have hz' : Tendsto (fun k => ((g^[k] v : ℂ) : Sph)) U (𝓝 (z : Sph)) := (continuous_coe.tendsto z).comp hz
    change (z : Sph) ∈ frontier (basin lam n m)
    rw [hbo.frontier_eq]
    refine ⟨mem_closure_of_tendsto hz' (Eventually.of_forall fun k => ?_), fun hzb => ?_⟩
    · rw [← R_iter_mem_basin (p * k), hgiter k v (hVΩ hv)]
      exact hVb v hv
    · obtain ⟨j₀, hj₀⟩ := late_large hlam hn hm hzb (le_max_left (3 + ‖lam‖) ‖v‖)
      obtain ⟨k, hk1, hk2⟩ := ((hz'.eventually hj₀).and (hU (eventually_ge_atTop j₀))).exists
      have h1 := hk1 (p * k) (le_trans hk2 (Nat.le_mul_of_pos_left k hp))
      rw [hgiter k v (hVΩ hv), coe_mem_nbInf] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
  have h1 := fun x (hx : x ∈ W) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) y hy =>
    P.limit_notMem hVo ⟨0, mem_connectedComponentIn zero_mem_basin⟩ hVΩ hJi hlim hU hx (y := y) hy
  have hW0 : x₀ ≠ ∞ := hinf _ (hWΩ hx₀W)
  refine P.no_periodic ⟨low x₀, by change ((low x₀ : ℂ) : Sph) ∈ W₀; rwa [coe_low hW0]⟩ h1 (fixed_finite hlam hn hm hp) ?_ (B := B)
    (Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 hWb hz' hz) ?_ ?_
  · intro x hx U y hy hy'
    have h2 : Tendsto (fun k => ((f^[k] x : ℂ) : Sph)) U (𝓝 (y : Sph)) := (continuous_coe.tendsto y).comp hy
    have h3 : Tendsto (fun k => ((f^[k] (f x) : ℂ) : Sph)) U (𝓝 (y : Sph)) := (continuous_coe.tendsto y).comp hy'
    have h4 : Tendsto (fun k => (Rhat lam n m)^[p] ((f^[k] x : ℂ) : Sph)) U (𝓝 ((Rhat lam n m)^[p] (y : Sph))) :=
      ((iter_cont hlam hn hm p).tendsto _).comp h2
    refine tendsto_nhds_unique h4 (h3.congr fun k => ?_)
    rw [← iterate_succ_apply, iterate_succ_apply', hcf _ (P.iter_W k hx)]
  · intro X hXo hXc hXW hXB z hz
    obtain ⟨y, hyX, hyW⟩ := hXW
    have h2 : ((↑) : ℂ → Sph) '' X ⊆ (Julia lam n m)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ h3
      have h4 : v ∈ closure B := hclB v (frontier_subset_closure h3)
      exact Set.disjoint_left.1 (hXB.closure_right hXo) hv h4
    have h3 := (hXc.image _ continuous_coe.continuousOn).subset_connectedComponentIn ⟨y, hyX, rfl⟩ h2 ⟨z, hz, rfl⟩
    have h4 : connectedComponentIn (Julia lam n m)ᶜ (y : Sph) = W₀ := by
      rw [hW₀]
      exact (connectedComponentIn_eq (hW₀ ▸ hyW)).symm
    change (z : Sph) ∈ W₀
    rwa [h4] at h3
  · intro ζ hζ hζΩ
    have hζ' : (Rhat lam n m)^[p] (ζ : Sph) = ζ := hζ
    have hζn : (Rhat lam n m)^[p] (ζ : Sph) ≠ ∞ := by rw [hζ']; exact coe_ne_infty _
    refine ⟨hclB ζ (closure_mono hBb (not_not.1 hζΩ)), log_exists D hlam hn hm hS hζΩ, f, iter_analytic hlam hn hm p hζn, ?_, ?_,
      Eventually.of_forall fun z _ => rfl, Metric.ball ζ 1 ∩ {z : ℂ | (Rhat lam n m)^[p] (z : Sph) ≠ ∞}, ?_, ?_⟩
    · change low _ = ζ
      rw [hζ', low_coe]
    · intro h2
      obtain ⟨z, hz1, hz2⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (fixed_isolated hlam hn hm hp hζ')).exists
      exact hz2 hz1
    · refine inter_mem (Metric.ball_mem_nhds _ one_pos) ?_
      exact ((iter_cont hlam hn hm p).comp continuous_coe).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hζn)
    · intro N hN hNm
      refine Set.disjoint_left.2 fun z hz hzB => ?_
      have h2 : ∀ k, f^[k] z ∈ N ∧ ((f^[k] z : ℂ) : Sph) = (Rhat lam n m)^[p * k] (z : Sph) := by
        intro k
        induction k with
        | zero => exact ⟨hz, rfl⟩
        | succ k ih =>
          rw [iterate_succ_apply']
          refine ⟨hNm ih.1, ?_⟩
          change ((low _ : ℂ) : Sph) = _
          rw [coe_low (hN ih.1).2, ih.2, Nat.mul_succ, add_comm, iterate_add_apply]
      obtain ⟨j₀, hj₀⟩ := late_large hlam hn hm hzB (le_max_left (3 + ‖lam‖) (‖ζ‖ + 1))
      have h3 := hj₀.self_of_nhds (p * j₀) (Nat.le_mul_of_pos_left j₀ hp)
      rw [← (h2 j₀).2, coe_mem_nbInf] at h3
      have h4 := (hN (h2 j₀).1).1
      rw [Metric.mem_ball, dist_eq_norm] at h4
      have h5 := norm_le_norm_add_norm_sub' (f^[j₀] z) ζ
      linarith [le_max_right (3 + ‖lam‖) (‖ζ‖ + 1)]

end Sectors

end Gasket
