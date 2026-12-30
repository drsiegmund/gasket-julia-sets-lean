import Gasket.TrapCoord

/-!
# Proposition 7.5(a): equal critical angles give a conjugacy of the sphere

Two maps `R_λ`, `R_μ` with the same exponents, small pieces and the same angle `θ₀` of a free critical point are conjugate by a homeomorphism `Ψ` of the sphere, which is
`φ'⁻¹ ∘ φ` on `B`. The map `Ψ` is the pointwise limit of the pull-backs in Block 3 of the proof in the article; its continuity follows from the smallness of the pieces.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open OnePoint hiding some

/-- the inverse `X` of the coordinate `χ` on `T̄` (`trap_coord`) -/
structure TCoord (lam : ℂ) (n m : ℕ) [NeZero (n + m)] (Φ : ℂ → Sph) (b : ZMod (n + m) → ℂ → ℂ) (θ₀ : ℝ) (X : ℂ → Sph) : Prop where
  cont : ContinuousOn X (Metric.closedBall 0 1)
  inj : InjOn X (Metric.closedBall 0 1)
  img : X '' Metric.closedBall 0 1 = closure (Trap lam n m)
  R_X : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, Rhat lam n m (X v) = Φ (v ^ m)
  bdry : ∀ t, X (ee (-t)) = (Sectors.del Φ b θ₀ t : Sph)

/-- the pieces of a given level are small -/
def SmallP (lam : ℂ) (n m : ℕ) [NeZero (n + m)] (b : ZMod (n + m) → ℂ → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ k, ∀ w : List (ZMod (n + m)), w.length = k → ∃ p : ℂ, ∀ y ∉ Bas lam n m, ‖low (BrS b w y) - p‖ ≤ ε / 3

variable {lam mu : ℂ} {n m : ℕ} [NeZero (n + m)] {Φ Φ' X X' : ℂ → Sph} {b b' : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ}
  (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)

section one
variable (hlam : lam ≠ 0) (D : HolCoord lam n m Φ) (T : Sectors lam n m Φ b θ₀) (C : TCoord lam n m Φ b θ₀ X)
include D

omit [NeZero (n + m)] in
theorem closure_Bas_eq : Φ '' Metric.closedBall 0 1 = closure (Bas lam n m) := by
  rw [← Metric.ball_union_sphere, image_union, D.img, D.bdry, closure_eq_self_union_frontier]

include hn hm hS hlam T C

/-- `B̄ ∩ T̄ = Crit`, in the parameters -/
theorem inter_closures {x : Sph} (h1 : x ∈ closure (Bas lam n m)) (h2 : x ∈ closure (Trap lam n m)) :
    ∃ j : ZMod (n + m), x = Φ (ee (-((θ₀ : UnitAddCircle) + ang (n + m) j))) ∧ x = X (ee (-Sectors.pa n m θ₀ j 0)) := by
  have hD := D.toDiscCoord
  have h3 : x ∉ Bas lam n m := trap_off T.toBranches hlam hn hm h2 (hD.zero_mem_KC hn)
  have h4 : x ∈ frontier (Bas lam n m) := by rw [(isOpen_Bas hlam hn hm).frontier_eq]; exact ⟨h1, h3⟩
  have h5 : x ∉ Trap lam n m := fun h => by
    have h6 : Rhat lam n m x ∈ Bas lam n m := by
      have : x ∈ Rhat lam n m ⁻¹' Bas lam n m := by rw [preimage_Bas hlam hn hm]; exact Or.inr h
      exact this
    have h7 := (preimage_frontier_Bas hlam hn hm x).2 (Or.inl h4)
    rw [(isOpen_Bas hlam hn hm).frontier_eq] at h7; exact h7.2 h6
  have h6 : x ∈ frontier (Trap lam n m) := by rw [(isOpen_Trap hlam hn hm).frontier_eq]; exact ⟨h2, h5⟩
  rw [← hD.range_gam hlam hn hm] at h4
  obtain ⟨θ, rfl⟩ := h4
  obtain ⟨j, hj⟩ := (hD.crit_iff hlam hn hm T.crit₀ _).1 (Sectors.inter_subset_crit hD hlam hn hm hS h6)
  refine ⟨j, ?_, ?_⟩
  · rw [← hD.coe_gam hlam hn hm]; exact congrArg _ hj
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)) := ⟨le_rfl, by positivity⟩
    rw [C.bdry, T.del_pa hm j h0, T.dl_zero hm]; exact congrArg _ hj

omit hS C in
/-- the images `BrS w (z)` determine a point: a map which commutes with the branches and fixes `B̄ ∪ T̄` is the identity -/
theorem unique_of_branches (hsm : SmallP lam n m b) {Θ : Sph → Sph} (h1 : ∀ x ∈ closure (Bas lam n m) ∪ closure (Trap lam n m), Θ x = x)
    (h2 : ∀ x ∉ Bas lam n m, Θ x ∉ Bas lam n m) (h3 : ∀ j, ∀ x ∉ Bas lam n m, Θ (brS b j x) = brS b j (Θ x)) (x : Sph) : Θ x = x := by
  have hD := D.toDiscCoord
  have hw : ∀ w : List (ZMod (n + m)), ∀ x ∉ Bas lam n m, Θ (BrS b w x) = BrS b w (Θ x) := fun w x hx => by
    induction w with
    | nil => rfl
    | cons j w ih => rw [BrS, h3 j _ (BrS_off T.toBranches hlam hn hm w hx), ih, BrS]
  have key : ∀ k, ∀ x, (Rhat lam n m)^[k] x ∈ closure (Bas lam n m) ∪ closure (Trap lam n m) → Θ x = x := by
    intro k
    induction k with
    | zero => exact fun x hx => h1 x hx
    | succ k ih =>
      intro x hx
      by_cases hE : x ∈ closure (Bas lam n m) ∪ closure (Trap lam n m)
      · exact h1 x hE
      · have h4 : Rhat lam n m x ∉ Bas lam n m := fun h => by
          have h5 : x ∈ Rhat lam n m ⁻¹' Bas lam n m := h
          rw [preimage_Bas hlam hn hm] at h5
          exact hE (h5.imp (fun h => subset_closure h) fun h => subset_closure h)
        have h0 : x ≠ ((0 : ℂ) : Sph) := fun h => hE (Or.inr (subset_closure (h ▸ mem_connectedComponentIn zero_mem_basin)))
        obtain ⟨j, hj⟩ := T.brS_surj hD hlam hn hm h0 h4
        rw [← hj, h3 j _ h4, ih _ hx]
  by_cases hx : ∃ k, (Rhat lam n m)^[k] x ∈ Bas lam n m
  · obtain ⟨k, hk⟩ := hx; exact key k x (Or.inl (subset_closure hk))
  · push Not at hx
    have hx0 : x ∉ Bas lam n m := hx 0
    have h5 : low (Θ x) = low x := by
      refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨k, hk⟩ := hsm ε hε
      obtain ⟨w, hwl, hwx⟩ := T.BrS_surj hD hlam hn hm k (x := x) fun i _ => hx i
      obtain ⟨p, hp⟩ := hk w hwl
      have e1 := hp _ (hx k)
      have e2 := hp _ (h2 _ (hx k))
      rw [← hw w _ (hx k), hwx] at e2
      rw [hwx] at e1
      rw [dist_eq_norm]
      calc _ = ‖(low (Θ x) - p) - (low x - p)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
        _ ≤ ε := by linarith
    rw [← (low_KC (h2 x hx0)).2, h5, (low_KC hx0).2]
end one

variable (hlam : lam ≠ 0) (D : HolCoord lam n m Φ) (T : Sectors lam n m Φ b θ₀) (C : TCoord lam n m Φ b θ₀ X)
  (hmu : mu ≠ 0) (D' : HolCoord mu n m Φ') (T' : Sectors mu n m Φ' b' θ₀) (C' : TCoord mu n m Φ' b' θ₀ X')
include hn hm hS hlam D T C hmu D' T' C'

/-- the map `ψ` on `B̄ ∪ T̄` (Block 1) -/
theorem exists_psi : ∃ ψ : Sph → Sph, ContinuousOn ψ (closure (Bas lam n m) ∪ closure (Trap lam n m)) ∧ (∀ u ∈ Metric.closedBall (0 : ℂ) 1, ψ (Φ u) = Φ' u) ∧
    ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ψ (X u) = X' u := by
  classical
  have hD := D.toDiscCoord
  have hD' := D'.toDiscCoord
  have himg := closure_Bas_eq D
  obtain ⟨k, hkc, hk⟩ := inv_cont (isCompact_closedBall (0 : ℂ) 1) hD.cont (hD.inj_closed hlam hn hm hS)
  obtain ⟨l, hlc, hl⟩ := inv_cont (isCompact_closedBall (0 : ℂ) 1) C.cont C.inj
  rw [himg] at hkc; rw [C.img] at hlc
  let ψ : Sph → Sph := fun x => if x ∈ closure (Bas lam n m) then Φ' (k x) else X' (l x)
  have e1 : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ψ (Φ u) = Φ' u := fun u hu => by
    have : Φ u ∈ closure (Bas lam n m) := himg ▸ ⟨u, hu, rfl⟩
    change (if _ then _ else _) = _
    rw [if_pos this, hk u hu]
  have e2 : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ψ (X u) = X' u := fun u hu => by
    by_cases h : X u ∈ closure (Bas lam n m)
    · obtain ⟨j, h1, h2⟩ := inter_closures hn hm hS hlam D T C h (C.img ▸ ⟨u, hu, rfl⟩)
      have hcb : ∀ t, ee t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => mem_cb.2 (ee_norm t).le
      have h3 := C.inj hu (hcb _) h2
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)) := ⟨le_rfl, by positivity⟩
      rw [h1, e1 _ (hcb _), h3, C'.bdry, T'.del_pa hm j h0, T'.dl_zero hm, hD'.coe_gam hmu hn hm]
    · change (if _ then _ else _) = _
      rw [if_neg h, hl u hu]
  refine ⟨ψ, ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closure isClosed_closure, e1, e2⟩
  · refine (hD'.cont.comp hkc fun x hx => ?_).congr fun x hx => ?_
    · rw [← himg] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [hk u hu]; exact hu
    · rw [← himg] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [e1 u hu, comp_apply, hk u hu]
  · refine (C'.cont.comp hlc fun x hx => ?_).congr fun x hx => ?_
    · rw [← C.img] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [hl u hu]; exact hu
    · rw [← C.img] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [e2 u hu, comp_apply, hl u hu]

/-- **Block 3**: the extension of `ψ` to the sphere -/
theorem exists_ext (hsm : SmallP mu n m b') : ∃ Ψ : Sph → Sph, Continuous Ψ ∧ (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u) ∧
    (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (X u) = X' u) ∧ (∀ x ∉ Bas lam n m, Ψ x ∉ Bas mu n m) ∧
    ∀ j, ∀ x ∉ Bas lam n m, Ψ (brS b j x) = brS b' j (Ψ x) := by
  classical
  obtain ⟨ψ, hψc, hψΦ, hψX⟩ := exists_psi hn hm hS hlam D T C hmu D' T' C'
  have hD := D.toDiscCoord
  have hD' := D'.toDiscCoord
  have himg := closure_Bas_eq D
  have hBo := isOpen_Bas (lam := lam) hlam hn hm
  have hBo' := isOpen_Bas (lam := mu) hmu hn hm
  have hRc := Rhat_continuous (lam := lam) (n := n) hlam (by omega) hm
  have hcb : ∀ t, ee t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => mem_cb.2 (ee_norm t).le
  set E := closure (Bas lam n m) ∪ closure (Trap lam n m) with hE
  have hEc : IsClosed E := isClosed_closure.union isClosed_closure
  have hγoff : ∀ θ, (gam Φ' θ : Sph) ∉ Bas mu n m := fun θ => hD'.gam_K hmu hn hm θ
  -- `ψ` maps the complement of `B` into the complement of `B'`
  have hψoff : ∀ x ∈ E, x ∉ Bas lam n m → ψ x ∉ Bas mu n m := by
    rintro x (hx | hx) hxB
    · have h1 : x ∈ frontier (Bas lam n m) := by rw [hBo.frontier_eq]; exact ⟨hx, hxB⟩
      rw [← hD.range_gam hlam hn hm] at h1
      obtain ⟨θ, rfl⟩ := h1
      beta_reduce
      rw [hD.coe_gam hlam hn hm, hψΦ _ (hcb _), ← hD'.coe_gam hmu hn hm]; exact hγoff θ
    · rw [← C.img] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [hψX u hu]
      exact trap_off T'.toBranches hmu hn hm (C'.img ▸ ⟨u, hu, rfl⟩) (hD'.zero_mem_KC hn)
  -- the sector of a point off `E`
  have hRoff : ∀ x ∉ E, Rhat lam n m x ∉ Bas lam n m := fun x hx h => by
    have h5 : x ∈ Rhat lam n m ⁻¹' Bas lam n m := h
    rw [preimage_Bas hlam hn hm] at h5
    exact hx (h5.imp (fun h => subset_closure h) fun h => subset_closure h)
  have h0E : ((0 : ℂ) : Sph) ∈ E := Or.inr (subset_closure (mem_connectedComponentIn zero_mem_basin))
  have hsec : ∀ x, ∃ j, x ∉ E → brS b j (Rhat lam n m x) = x := fun x => by
    by_cases hx : x ∈ E
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨j, hj⟩ := T.brS_surj hD hlam hn hm (fun h => hx (by rw [h]; exact h0E)) (hRoff x hx); exact ⟨j, fun _ => hj⟩
  choose J hJ using hsec
  -- the pull-backs
  let st : (Sph → Sph) → Sph → Sph := fun F x => if x ∈ E then ψ x else brS b' (J x) (F (Rhat lam n m x))
  let Ψs : ℕ → Sph → Sph := fun k => st^[k] fun _ => (gam Φ' 0 : Sph)
  have hs1 : ∀ k, ∀ x ∈ E, Ψs (k + 1) x = ψ x := fun k x hx => by
    change st^[k + 1] _ x = _; rw [iterate_succ_apply']; exact if_pos hx
  have hs2 : ∀ k, ∀ x ∉ E, Ψs (k + 1) x = brS b' (J x) (Ψs k (Rhat lam n m x)) := fun k x hx => by
    change st^[k + 1] _ x = _; rw [iterate_succ_apply']; exact if_neg hx
  have hoff : ∀ k, ∀ x ∉ Bas lam n m, Ψs k x ∉ Bas mu n m := by
    intro k
    induction k with
    | zero => exact fun x _ => hγoff 0
    | succ k ih =>
      intro x hx
      by_cases h : x ∈ E
      · rw [hs1 k x h]; exact hψoff x h hx
      · rw [hs2 k x h]; exact brS_off T'.toBranches hmu hn hm _ (ih _ (hRoff x h))
  have halt : ∀ k, ∀ x ∉ Bas lam n m, (∀ l ≥ k, Ψs l x = Ψs k x) ∨ ∃ w : List (ZMod (n + m)), w.length = k ∧ ∀ l ≥ k, ∃ y ∉ Bas mu n m, Ψs l x = BrS b' w y := by
    intro k
    induction k with
    | zero => exact fun x hx => Or.inr ⟨[], rfl, fun l _ => ⟨_, hoff l x hx, rfl⟩⟩
    | succ k ih =>
      intro x hx
      by_cases h : x ∈ E
      · left; intro l hl
        obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
        rw [hs1 l x h, hs1 k x h]
      · rcases ih _ (hRoff x h) with h1 | ⟨w, hw, h1⟩
        · left; intro l hl
          obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
          rw [hs2 l x h, hs2 k x h, h1 l (by omega)]
        · right; refine ⟨J x :: w, by rw [List.length_cons, hw], fun l hl => ?_⟩
          obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
          obtain ⟨y, hy, h2⟩ := h1 l (by omega)
          exact ⟨y, hy, by rw [hs2 l x h, h2, BrS]⟩
  have hlim : ∀ x, ∃ y, x ∉ Bas lam n m → Tendsto (fun k => Ψs k x) atTop (𝓝 y) := fun x => by
    by_cases hx : x ∈ Bas lam n m
    · exact ⟨x, fun h => absurd hx h⟩
    · have hc : CauchySeq fun k => low (Ψs k x) := by
        refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
        obtain ⟨k, hk⟩ := hsm ε hε
        refine ⟨k, fun l hl => ?_⟩
        rcases halt k x hx with h | ⟨w, hw, h⟩
        · rw [h l hl, dist_self]; exact hε
        · obtain ⟨p, hp⟩ := hk w hw
          obtain ⟨y, hy, e1⟩ := h l hl
          obtain ⟨y', hy', e2⟩ := h k le_rfl
          have i1 := hp y hy
          have i2 := hp y' hy'
          rw [← e1] at i1; rw [← e2] at i2
          rw [dist_eq_norm]
          calc _ = ‖(low (Ψs l x) - p) - (low (Ψs k x) - p)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
            _ < ε := by linarith
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨y, fun _ => ((continuous_coe.tendsto y).comp hy).congr fun k => (low_KC (hoff k x hx)).2⟩
  choose L hL using hlim
  let Ψ : Sph → Sph := fun x => if x ∈ E then ψ x else L x
  have hΨE : ∀ x ∈ E, Ψ x = ψ x := fun x hx => if_pos hx
  have hΨL : ∀ x ∉ Bas lam n m, Tendsto (fun k => Ψs k x) atTop (𝓝 (Ψ x)) := fun x hx => by
    by_cases h : x ∈ E
    · rw [hΨE x h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨k, rfl⟩ : ∃ l', k = l' + 1 := ⟨k - 1, by omega⟩
      exact (hs1 k x h).symm
    · rw [show Ψ x = L x from if_neg h]; exact hL x hx
  have hΨoff : ∀ x ∉ Bas lam n m, Ψ x ∉ Bas mu n m := fun x hx =>
    hBo'.isClosed_compl.mem_of_tendsto (hΨL x hx) (Eventually.of_forall fun k => hoff k x hx)
  have hΨR : ∀ x ∉ E, Ψ x = brS b' (J x) (Ψ (Rhat lam n m x)) := fun x hx => by
    have hxB : x ∉ Bas lam n m := fun h => hx (Or.inl (subset_closure h))
    have h1 := (hΨL x hxB).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => brS b' (J x) (Ψs k (Rhat lam n m x))) atTop (𝓝 (brS b' (J x) (Ψ (Rhat lam n m x)))) :=
      (brS_cont T'.toBranches (J x) _ (hΨoff _ (hRoff x hx))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hΨL _ (hRoff x hx), Eventually.of_forall fun k => hoff k _ (hRoff x hx)⟩)
    exact tendsto_nhds_unique h1 (h2.congr fun k => (hs2 k x hx).symm)
  have hψγ : ∀ θ, ψ (gam Φ θ : Sph) = (gam Φ' θ : Sph) := fun θ => by
    rw [hD.coe_gam hlam hn hm, hψΦ _ (hcb _), hD'.coe_gam hmu hn hm]
  have hψδ : ∀ t, ψ (Sectors.del Φ b θ₀ t : Sph) = (Sectors.del Φ' b' θ₀ t : Sph) := fun t => by
    rw [← C.bdry, hψX _ (hcb _), C'.bdry]
  have hγE : ∀ θ, (gam Φ θ : Sph) ∈ E := fun θ => Or.inl (frontier_subset_closure (hD.range_gam hlam hn hm ▸ ⟨θ, rfl⟩))
  have hstar : ∀ j, ∀ x ∉ Bas lam n m, Ψ (brS b j x) = brS b' j (Ψ x) := by
    intro j x hx
    have hRz := R_brS T.toBranches j hx
    obtain ⟨hK, hlx⟩ := low_KC hx
    by_cases hz : brS b j x ∈ E
    · have hzB := brS_off T.toBranches hlam hn hm j hx
      have hzT : brS b j x ∉ Trap lam n m := fun h => by
        have : brS b j x ∈ Rhat lam n m ⁻¹' Bas lam n m := by rw [preimage_Bas hlam hn hm]; exact Or.inr h
        rw [mem_preimage, hRz] at this; exact hx this
      rw [hΨE _ hz]
      by_cases hβ : brS b j x ∈ frontier (Bas lam n m)
      · rw [← hD.range_gam hlam hn hm] at hβ
        obtain ⟨θ, hθ⟩ := hβ
        have h1 : b j (low x) = gam Φ θ := (coe_injective hθ).symm
        obtain ⟨s, hs, rfl⟩ := T.mem_arc hD hlam hn hm hS hK h1
        have h2 : x = (gam Φ (n • ((θ₀ : UnitAddCircle) + ang (n + m) j + (s : UnitAddCircle))) : Sph) := by
          rw [← hlx, ← T.R_b j _ hK, h1, hD.R_gam hlam hn hm]
        rw [← hθ]; beta_reduce
        rw [hψγ, h2, hΨE _ (hγE _), hψγ, brS, low_coe, T'.arc j s hs]
      · have hτ : brS b j x ∈ frontier (Trap lam n m) := by
          rcases hz with h | h
          · exact absurd (by rw [hBo.frontier_eq]; exact ⟨h, hzB⟩) hβ
          · rw [(isOpen_Trap hlam hn hm).frontier_eq]; exact ⟨h, hzT⟩
        have h3 : x ∈ frontier (Bas lam n m) := by rw [← hRz]; exact (preimage_frontier_Bas hlam hn hm _).2 (Or.inr hτ)
        rw [← hD.range_gam hlam hn hm] at h3
        obtain ⟨φ, rfl⟩ := h3
        beta_reduce at hτ ⊢
        obtain ⟨s, hs, rfl⟩ := T.trap_arc hD hlam hn hm hS (j := j) (φ := φ) hτ
        have h4 : brS b j (gam Φ (m • Sectors.pa n m θ₀ j s) : Sph) = (Sectors.del Φ b θ₀ (Sectors.pa n m θ₀ j s) : Sph) := by
          rw [T.del_pa hm j hs]; rfl
        rw [h4, hψδ, hΨE _ (hγE _), hψγ, T'.del_pa hm j hs]; rfl
    · have h1 := hJ _ hz
      rw [hRz] at h1
      have h2 : J (brS b j x) = j := by
        by_contra hne
        have h3 := T.toBranches.common_crit hlam (by omega) hm hK hne (coe_injective h1)
        obtain ⟨i, hi⟩ := (hD.crit_iff hlam hn hm T.crit₀ _).1 h3
        exact hz (h1 ▸ (by change ((b _ (low x) : ℂ) : Sph) ∈ E; rw [hi]; exact hγE _))
      rw [hΨR _ hz, hRz, h2]
  -- continuity
  have hRE : ∀ x ∈ E, Rhat lam n m x ∈ E := by
    rintro x (hx | hx)
    · rw [← himg] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [hD.conj u hu]
      left; rw [← himg]; exact ⟨_, mem_cb.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_cb.1 hu)), rfl⟩
    · rw [← C.img] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [C.R_X u hu]
      left; rw [← himg]; exact ⟨_, mem_cb.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_cb.1 hu)), rfl⟩
  have hΨcE : ContinuousOn Ψ E := hψc.congr hΨE
  have hpc : ∀ j, IsClosed (brS b j '' (Bas lam n m)ᶜ) := fun j =>
    (hBo.isClosed_compl.isCompact.image_of_continuousOn (brS_cont T.toBranches j)).isClosed
  have hΩc : ∀ k, IsClosed ((Rhat lam n m)^[k] ⁻¹' E) := fun k => hEc.preimage (hRc.iterate k)
  have hΨΩ : ∀ k, ContinuousOn Ψ ((Rhat lam n m)^[k] ⁻¹' E) := by
    intro k
    induction k with
    | zero => exact hΨcE
    | succ k ih =>
      let P : ZMod (n + m) → Set Sph := fun j => brS b j '' (Bas lam n m)ᶜ ∩ (Rhat lam n m)^[k + 1] ⁻¹' E
      have h1 : ContinuousOn Ψ (⋃ j, P j) := by
        refine (locallyFinite_of_finite P).continuousOn_iUnion (fun j => (hpc j).inter (hΩc _)) fun j => ?_
        have h2 : MapsTo (Rhat lam n m) (P j) ((Rhat lam n m)^[k] ⁻¹' E ∩ (Bas lam n m)ᶜ) := by
          rintro _ ⟨⟨x, hx, rfl⟩, h⟩
          refine ⟨h, ?_⟩
          rw [R_brS T.toBranches j hx]; exact hx
        refine (((brS_cont T'.toBranches j).comp (ih.mono inter_subset_left) fun x hx => hΨoff x hx.2).comp hRc.continuousOn h2).congr ?_
        rintro _ ⟨⟨x, hx, rfl⟩, -⟩
        rw [hstar j x hx, comp_apply, comp_apply, R_brS T.toBranches j hx]
      refine (hΨcE.union_of_isClosed h1 hEc (isClosed_iUnion_of_finite fun j => (hpc j).inter (hΩc _))).mono fun x hx => ?_
      by_cases h : x ∈ E
      · exact Or.inl h
      · obtain ⟨j, hj⟩ := T.brS_surj hD hlam hn hm (fun h' => h (by rw [h']; exact h0E)) (hRoff x h)
        exact Or.inr (mem_iUnion.2 ⟨j, ⟨_, hRoff x h, hj⟩, hx⟩)
  have hw : ∀ w : List (ZMod (n + m)), ∀ x ∉ Bas lam n m, Ψ (BrS b w x) = BrS b' w (Ψ x) := fun w x hx => by
    induction w with
    | nil => rfl
    | cons j w ih => rw [BrS, hstar j _ (BrS_off T.toBranches hlam hn hm w hx), ih, BrS]
  have hΨc : Continuous Ψ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Bas lam n m
    · exact hΨcE.continuousAt (mem_of_superset (hBo.mem_nhds hx) fun y hy => Or.inl (subset_closure hy))
    · have hx1 := low_KC (hΨoff x hx)
      suffices h : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, Ψ y ≠ ∞ ∧ dist (low (Ψ y)) (low (Ψ x)) < ε by
        have h1 : Tendsto (fun y => low (Ψ y)) (𝓝 x) (𝓝 (low (Ψ x))) := Metric.tendsto_nhds.2 fun ε hε => (h ε hε).mono fun y hy => hy.2
        have h2 := (continuous_coe.tendsto _).comp h1
        change Tendsto Ψ (𝓝 x) (𝓝 (Ψ x))
        rw [hx1.2] at h2
        exact h2.congr' ((h 1 one_pos).mono fun y hy => coe_low hy.1)
      intro ε hε
      obtain ⟨k, hk⟩ := hsm ε hε
      have hfin : {w : List (ZMod (n + m)) | w.length = k}.Finite := List.finite_length_eq _ k
      have e1 : ∀ᶠ y in 𝓝 x, y ∈ (Rhat lam n m)^[k] ⁻¹' E → Ψ y ≠ ∞ ∧ dist (low (Ψ y)) (low (Ψ x)) < ε := by
        by_cases hxk : x ∈ (Rhat lam n m)^[k] ⁻¹' E
        · have h1 : Tendsto Ψ (𝓝[(Rhat lam n m)^[k] ⁻¹' E] x) (𝓝 (Ψ x)) := hΨΩ k x hxk
          have h2 : ContinuousAt low (Ψ x) :=
            (low_continuousOn (f := id) (s := {∞}ᶜ) continuousOn_id fun y hy => hy).continuousAt (isOpen_compl_singleton.mem_nhds fun h => hΨoff x hx (h ▸ mem_connectedComponentIn infty_mem_basin))
          have h3 := (h1.eventually (isOpen_compl_singleton.mem_nhds fun h => hΨoff x hx (h ▸ mem_connectedComponentIn infty_mem_basin) : ({∞}ᶜ : Set Sph) ∈ 𝓝 (Ψ x))).and
            ((h2.tendsto.comp h1).eventually (Metric.ball_mem_nhds _ hε))
          exact (eventually_nhdsWithin_iff.1 h3).mono fun y hy h => ⟨(hy h).1, (hy h).2⟩
        · filter_upwards [(hΩc k).isOpen_compl.mem_nhds hxk] with y hy h using absurd h hy
      have e2 : ∀ᶠ y in 𝓝 x, ∀ w ∈ {w : List (ZMod (n + m)) | w.length = k}, y ∈ BrS b w '' (Bas lam n m)ᶜ → Ψ y ≠ ∞ ∧ dist (low (Ψ y)) (low (Ψ x)) < ε := by
        refine (hfin.eventually_all).2 fun w hwk => ?_
        have hcl : IsClosed (BrS b w '' (Bas lam n m)ᶜ) := (hBo.isClosed_compl.isCompact.image_of_continuousOn (BrS_cont T.toBranches hlam hn hm w)).isClosed
        by_cases hxw : x ∈ BrS b w '' (Bas lam n m)ᶜ
        · refine Eventually.of_forall ?_
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨x', hx', rfl⟩ := hxw
          have hy1 := hΨoff y hy
          have hx2 := hΨoff x' hx'
          obtain ⟨p, hp⟩ := hk w hwk
          rw [hw w y hy, hw w x' hx']
          refine ⟨fun h => BrS_off T'.toBranches hmu hn hm w hy1 (h ▸ mem_connectedComponentIn infty_mem_basin), ?_⟩
          have i1 := hp _ hy1
          have i2 := hp _ hx2
          rw [dist_eq_norm]
          calc _ = ‖(low (BrS b' w (Ψ y)) - p) - (low (BrS b' w (Ψ x')) - p)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
            _ < ε := by linarith
        · filter_upwards [hcl.isOpen_compl.mem_nhds hxw] with y hy h using absurd h hy
      filter_upwards [e1, e2] with y h1 h2
      by_cases hy : ∃ i ≤ k, (Rhat lam n m)^[i] y ∈ Bas lam n m
      · obtain ⟨i, hi, h3⟩ := hy
        refine h1 ?_
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
        have : ∀ d, (Rhat lam n m)^[i + d] y ∈ E := fun d => by
          induction d with
          | zero => exact Or.inl (subset_closure h3)
          | succ d ih => rw [← add_assoc, iterate_succ_apply']; exact hRE _ ih
        exact this d
      · push Not at hy
        obtain ⟨w, hwl, h3⟩ := T.BrS_surj hD hlam hn hm k (x := y) hy
        exact h2 w hwl ⟨_, hy k le_rfl, h3⟩
  refine ⟨Ψ, hΨc, fun u hu => ?_, fun u hu => ?_, hΨoff, hstar⟩
  · rw [hΨE _ (Or.inl (himg ▸ ⟨u, hu, rfl⟩)), hψΦ u hu]
  · rw [hΨE _ (Or.inr (C.img ▸ ⟨u, hu, rfl⟩)), hψX u hu]

/-- **Proposition 7.5(a)**: a homeomorphism of the sphere which conjugates `R_λ` to `R_μ` and is `φ'⁻¹ ∘ φ` on `B̄` -/
theorem exists_sphere_conj (hsm : SmallP lam n m b) (hsm' : SmallP mu n m b') : ∃ Ψ : Sph ≃ₜ Sph, (∀ x, Ψ (Rhat lam n m x) = Rhat mu n m (Ψ x)) ∧
    (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (Φ u) = Φ' u) ∧ (∀ u ∈ Metric.closedBall (0 : ℂ) 1, Ψ (X u) = X' u) ∧
    ∀ j, ∀ x ∉ Bas lam n m, Ψ (brS b j x) = brS b' j (Ψ x) := by
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_ext hn hm hS hlam D T C hmu D' T' C' hsm'
  obtain ⟨Ψ', h1', h2', h3', h4', h5'⟩ := exists_ext hn hm hS hmu D' T' C' hlam D T C hsm
  have himg := closure_Bas_eq D
  have himg' := closure_Bas_eq D'
  have hl : ∀ x, Ψ' (Ψ x) = x := unique_of_branches hn hm hlam D T hsm (Θ := fun x => Ψ' (Ψ x)) (by
    rintro x (hx | hx)
    · rw [← himg] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [h2 u hu, h2' u hu]
    · rw [← C.img] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [h3 u hu, h3' u hu]) (fun x hx => h4' _ (h4 x hx))
    fun j x hx => by rw [h5 j x hx, h5' j _ (h4 x hx)]
  have hr : ∀ x, Ψ (Ψ' x) = x := unique_of_branches hn hm hmu D' T' hsm' (Θ := fun x => Ψ (Ψ' x)) (by
    rintro x (hx | hx)
    · rw [← himg'] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [h2' u hu, h2 u hu]
    · rw [← C'.img] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [h3' u hu, h3 u hu]) (fun x hx => h4 _ (h4' x hx))
    fun j x hx => by rw [h5' j x hx, h5 j _ (h4' x hx)]
  refine ⟨⟨⟨Ψ, Ψ', hl, hr⟩, h1, h1'⟩, fun x => ?_, h2, h3, h5⟩
  change Ψ (Rhat lam n m x) = Rhat mu n m (Ψ x)
  have hpow : ∀ (k : ℕ) {u : ℂ}, u ∈ Metric.closedBall (0 : ℂ) 1 → u ^ k ∈ Metric.closedBall (0 : ℂ) 1 := fun k u hu =>
    mem_cb.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_cb.1 hu))
  by_cases hB : x ∈ closure (Bas lam n m)
  · rw [← himg] at hB; obtain ⟨u, hu, rfl⟩ := hB
    rw [D.conj u hu, h2 _ (hpow n hu), h2 u hu, D'.conj u hu]
  · by_cases hT : x ∈ closure (Trap lam n m)
    · rw [← C.img] at hT; obtain ⟨u, hu, rfl⟩ := hT
      rw [C.R_X u hu, h2 _ (hpow m hu), h3 u hu, C'.R_X u hu]
    · have h6 : Rhat lam n m x ∉ Bas lam n m := fun h => by
        have h7 : x ∈ Rhat lam n m ⁻¹' Bas lam n m := h
        rw [preimage_Bas hlam hn hm] at h7
        exact h7.elim (fun h => hB (subset_closure h)) fun h => hT (subset_closure h)
      obtain ⟨j, hj⟩ := T.brS_surj D.toDiscCoord hlam hn hm (fun h => hT (by rw [h]; exact subset_closure (mem_connectedComponentIn zero_mem_basin))) h6
      conv_rhs => rw [← hj, h5 j _ h6, R_brS T'.toBranches j (h4 _ h6)]

end Gasket
