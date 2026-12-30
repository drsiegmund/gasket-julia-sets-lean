import Gasket.Structure

/-!
# Theorem C, statement and proof

`StructureC` lists Theorem C(a) to (e), read for the actual sets. `theoremC_full_G` and `theoremC_full_MS` are the theorems under textbook
hypotheses only; they contain the final paragraph of Theorem C as well.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open GasketSystem hiding X
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)]

/-- The Fatou components in the numbering of the article: `none` stands for `B`, `some w` for `U_w`. -/
def fam (B : Set Sph) {N : ℕ} (U : List (ZMod N) → Set Sph) : Comp N → Set Sph
  | none => B
  | some w => U w

/-- **Theorem C(a) to (e)** for `R_{λ,n,m}`, with closed cells `S w = S̄_w` and Fatou components `U w = U_w`. For a component `E`, `dep E` is the depth of the
article plus one: `0` for `B` and `|w| + 1` for `U_w`. -/
structure StructureC (lam : ℂ) (n m : ℕ) [NeZero (n + m)] (S U : List (ZMod (n + m)) → Set Sph) : Prop where
  /-- `S̄_∅ = Ω̄` with `Ω = Ĉ \ B̄` -/
  root : S [] = closure (closure (Bas lam n m))ᶜ
  /-- `U_∅ = T` -/
  trap : U [] = Trap lam n m
  /-- the interiors of the `S̄_w`, `|w| = k`, are the components of `R^{-k}(Ω)`; different words give different cells -/
  cells : ∀ k V, (∃ x ∈ (Rhat lam n m)^[k] ⁻¹' (closure (Bas lam n m))ᶜ,
    V = connectedComponentIn ((Rhat lam n m)^[k] ⁻¹' (closure (Bas lam n m))ᶜ) x) ↔ ∃ w, w.length = k ∧ V = interior (S w)
  cells_disj : ∀ w w', w.length = w'.length → w ≠ w' → Disjoint (interior (S w)) (interior (S w'))
  /-- the Fatou components are `B` and the `U_w`; different words give different components, and `R^{|w|}(U_w) = T` -/
  fatou : ∀ V, V ∈ Comps (Julia lam n m) ↔ ∃ E, V = fam (Bas lam n m) U E
  fatou_inj : Injective (fam (Bas lam n m) U)
  depth : ∀ w, (Rhat lam n m)^[w.length] '' U w = Trap lam n m
  /-- every Fatou component is a Jordan domain -/
  jordan : ∀ E, IsJordanDomain (fam (Bas lam n m) U E)
  /-- **(a)** the construction of Definition 5.2, invariant under `z ↦ e^{2πi/N} z`, with the `m`-corners condition -/
  constr : Construction (n + m) m S U (rotH (omega (n + m)) (omega_ne_zero _))
  /-- the corners of `U_w` are the points `x` of `∂U_w` for which `R^{|w|}(x)` is a free critical point, as in the article -/
  corners_crit : ∀ w, corner S U w = frontier (U w) ∩ {x | (Rhat lam n m)^[w.length] x ∈ ((↑) '' Crit lam n m : Set Sph)}
  /-- **(a)** `J` is what remains, formula (5.1) -/
  julia : Julia lam n m = S [] \ ⋃ w, U w
  nested : Julia lam n m = ⋂ k, ⋃ w ∈ {w : List (ZMod (n + m)) | w.length = k}, S w
  /-- **(b)** contacts are corners of the deeper component -/
  contacts : ∀ E w, dep E ≤ w.length → closure (fam (Bas lam n m) U E) ∩ closure (U w) ⊆ corner S U w
  contacts_eq : ∀ E E' : Comp (n + m), E ≠ E' → dep E = dep E' → closure (fam (Bas lam n m) U E) ∩ closure (fam (Bas lam n m) U E') = ∅
  /-- **(c)** -/
  no_three : ∀ E₁ E₂ E₃ : Comp (n + m), E₁ ≠ E₂ → E₁ ≠ E₃ → E₂ ≠ E₃ →
    frontier (fam (Bas lam n m) U E₁) ∩ frontier (fam (Bas lam n m) U E₂) ∩ frontier (fam (Bas lam n m) U E₃) = ∅
  double : ∀ x, (∃ E E' : Comp (n + m), E ≠ E' ∧ x ∈ frontier (fam (Bas lam n m) U E) ∧ x ∈ frontier (fam (Bas lam n m) U E')) ↔
    ∃ k, (Rhat lam n m)^[k] x ∈ ((↑) '' Crit lam n m : Set Sph)
  /-- **(d)** -/
  c_BT : (closure (Bas lam n m) ∩ closure (Trap lam n m)).ncard = n + m
  c_parent : ∀ w l, (closure (U (w ++ [l])) ∩ closure (U w)).ncard = m
  c_others : ∀ w l, (corner S U (w ++ [l]) \ closure (U w)).ncard = n
  c_other : ∀ w l, ∀ x ∈ corner S U (w ++ [l]) \ closure (U w),
    ∃ E, dep E ≤ w.length ∧ x ∈ frontier (fam (Bas lam n m) U E) ∧
      ∀ E', E' ≠ some (w ++ [l]) → x ∈ frontier (fam (Bas lam n m) U E') → E' = E
  c_le : ∀ E E' : Comp (n + m), E ≠ E' → ¬(E = none ∧ E' = some []) → ¬(E = some [] ∧ E' = none) →
    (closure (fam (Bas lam n m) U E) ∩ closure (fam (Bas lam n m) U E')).Finite ∧
    (closure (fam (Bas lam n m) U E) ∩ closure (fam (Bas lam n m) U E')).ncard ≤ max n m ∧ max n m < n + m
  /-- **(e)** -/
  graph : (contactGraph (Julia lam n m)).Connected

namespace Sectors

variable {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))

omit [NeZero (n + m)] in
theorem fam_dom [NeZero (n + m)] (E : Comp (n + m)) : fam (Bas lam n m) (hole lam n m b) E = dom lam n m b E := by cases E <;> rfl

include T D hlam hn hm hS

omit [NeZero (n + m)] T in
/-- `closure Ω = Ĉ \ B` -/
theorem closure_Omega : closure (closure (Bas lam n m))ᶜ = (Bas lam n m)ᶜ := by
  obtain ⟨H, h1, -⟩ := straight D hlam hn hm hS
  apply subset_antisymm
  · exact closure_minimal (compl_subset_compl.2 subset_closure) (isOpen_Bas hlam hn hm).isClosed_compl
  · have h2 : IsOpen (H '' ((↑) '' Metric.ball (0 : ℂ) 1)) := H.isOpenMap _ (isOpen_image_coe.2 Metric.isOpen_ball)
    have h3 : H '' ((↑) '' Metric.ball (0 : ℂ) 1) ⊆ (closure (Bas lam n m))ᶜ := by
      rw [← interior_compl]
      exact interior_maximal (h1 ▸ image_mono (image_mono Metric.ball_subset_closedBall)) h2
    rw [← h1, ← closure_ball (0 : ℂ) one_ne_zero]
    refine Subset.trans ?_ (closure_mono h3)
    rw [image_image, image_image]
    exact image_closure_subset_closure_image (H.continuous.comp continuous_coe)

omit [NeZero (n + m)] T in
theorem Omega_conn : IsPreconnected (closure (Bas lam n m))ᶜ := by
  obtain ⟨H, h1, h2⟩ := straight D hlam hn hm hS
  have h3 : (closure (Bas lam n m))ᶜ = H '' ((↑) '' Metric.ball (0 : ℂ) 1) := by
    have e1 : (closure (Bas lam n m))ᶜ = (Bas lam n m)ᶜ \ frontier (Bas lam n m) := by
      ext x
      rw [closure_eq_self_union_frontier, compl_union]; rfl
    rw [e1, ← h1, ← h2, ← image_sdiff H.injective, ← image_sdiff coe_injective, Metric.closedBall_sdiff_sphere]
  rw [h3]
  exact ((convex_ball (0 : ℂ) 1).isPreconnected.image _ continuous_coe.continuousOn).image _ H.continuous.continuousOn

include hG

theorem cells_G (k : ℕ) (V : Set Sph) : (∃ x ∈ (Rhat lam n m)^[k] ⁻¹' (closure (Bas lam n m))ᶜ,
    V = connectedComponentIn ((Rhat lam n m)^[k] ⁻¹' (closure (Bas lam n m))ᶜ) x) ↔ ∃ w, w.length = k ∧ V = interior (cell lam n m b w) := by
  have hsub : (closure (Bas lam n m))ᶜ ⊆ (Bas lam n m)ᶜ := compl_subset_compl.2 subset_closure
  have hcomp : ∀ w : List (ZMod (n + m)), w.length = k → ∀ x ∈ interior (cell lam n m b w),
      x ∈ (Rhat lam n m)^[k] ⁻¹' (closure (Bas lam n m))ᶜ ∧
      connectedComponentIn ((Rhat lam n m)^[k] ⁻¹' (closure (Bas lam n m))ᶜ) x = interior (cell lam n m b w) := by
    rintro w rfl x hx
    have hs : interior (cell lam n m b w) ⊆ (Rhat lam n m)^[w.length] ⁻¹' (closure (Bas lam n m))ᶜ := by
      rw [T.interior_cell D hlam hn hm hG]
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_preimage, T.R_BrS D hlam hn hm w (hsub hy)]; exact hy
    have hc : IsPreconnected (interior (cell lam n m b w)) := by
      rw [T.interior_cell D hlam hn hm hG]
      exact (Omega_conn D hlam hn hm hS).image _ ((BrS_cont T.toBranches hlam hn hm w).mono hsub)
    refine ⟨hs hx, subset_antisymm ?_ (hc.subset_connectedComponentIn hx hs)⟩
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior ⟨x, mem_connectedComponentIn (hs hx), hx⟩ ?_
    rintro y ⟨h1, h2⟩
    have h3 := connectedComponentIn_subset _ _ h2
    have h4 : y ∈ cell lam n m b w := closure_minimal interior_subset (T.piece_frontier hlam hn hm hG w).1 h1
    obtain ⟨z, hz, rfl⟩ := h4
    rw [mem_preimage, T.R_BrS D hlam hn hm w hz] at h3
    rw [T.interior_cell D hlam hn hm hG]; exact ⟨z, h3, rfl⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hinv : ∀ j, ∀ y ∈ Bas lam n m, (Rhat lam n m)^[j] y ∈ Bas lam n m := by
      intro j y hy
      induction j with
      | zero => exact hy
      | succ j ih =>
        rw [iterate_succ_apply']
        have : (Rhat lam n m)^[j] y ∈ Rhat lam n m ⁻¹' Bas lam n m := preimage_Bas hlam hn hm ▸ Or.inl ih
        exact this
    obtain ⟨w, hw, h⟩ := T.BrS_surj D hlam hn hm k (x := x) fun i hi h => hsub hx (by
      have := hinv (k - i) _ h
      rwa [← iterate_add_apply, Nat.sub_add_cancel hi] at this)
    refine ⟨w, hw, (hcomp w hw x ?_).2⟩
    rw [T.interior_cell D hlam hn hm hG]; exact ⟨_, hx, h⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx⟩ : (interior (cell lam n m b w)).Nonempty := by
      rw [T.interior_cell D hlam hn hm hG]
      have h0 : ((0 : ℂ) : Sph) ∈ (closure (Bas lam n m))ᶜ := fun h => by
        obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 h _ (isOpen_Trap hlam hn hm) (mem_connectedComponentIn zero_mem_basin)
        exact T.Trap_off D hlam hn hm h1 h2
      exact ⟨_, _, h0, rfl⟩
    exact ⟨x, (hcomp w hw x hx).1, (hcomp w hw x hx).2.symm⟩

omit hS in
theorem cells_disj_G {w w' : List (ZMod (n + m))} (hl : w.length = w'.length) (hne : w ≠ w') :
    Disjoint (interior (cell lam n m b w)) (interior (cell lam n m b w')) := by
  rw [Set.disjoint_left, T.interior_cell D hlam hn hm hG, T.interior_cell D hlam hn hm hG]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
  have hsub : (closure (Bas lam n m))ᶜ ⊆ (Bas lam n m)ᶜ := compl_subset_compl.2 subset_closure
  have hxy : x = y := by
    rw [← T.R_BrS D hlam hn hm w (hsub hx), ← h, hl, T.R_BrS D hlam hn hm w' (hsub hy)]
  subst hxy
  -- points of `Ω` stay off `B̄` under the branches; so a common point of two sectors is not critical
  have hoff : ∀ v : List (ZMod (n + m)), BrS b v x ∉ frontier (Bas lam n m) := fun v hv => by
    have h1 : ∀ k, ∀ y ∈ frontier (Bas lam n m), (Rhat lam n m)^[k] y ∈ frontier (Bas lam n m) := by
      intro k y hy
      induction k with
      | zero => exact hy
      | succ k ih => rw [iterate_succ_apply']; exact (preimage_frontier_Bas hlam hn hm _).2 (Or.inl ih)
    have h2 := h1 v.length _ hv
    rw [T.R_BrS D hlam hn hm v (hsub hx)] at h2
    exact hx (frontier_subset_closure h2)
  apply hne
  clear hne
  induction w generalizing w' with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons i u ih =>
    cases w' with
    | nil => simp at hl
    | cons j u' =>
      have hu := BrS_off T.toBranches hlam hn hm u (hsub hx)
      have hu' := BrS_off T.toBranches hlam hn hm u' (hsub hx)
      by_cases hij : i = j
      · subst hij
        have h3 := congrArg (Rhat lam n m) h
        rw [BrS, BrS, R_brS T.toBranches i hu, R_brS T.toBranches i hu'] at h3
        rw [ih (by simpa using hl) h3]
      · exfalso
        obtain ⟨c, hc, h4⟩ := T.meet_one hlam hn hm hij hu hu' h.symm
        exact hoff (i :: u) (by rw [BrS, ← h4]; exact hG c hc)

variable (hc : basin lam n m = (Julia lam n m)ᶜ)
include hc

/-- **Theorem C(a) to (e)** -/
theorem structureC : StructureC lam n m (cell lam n m b) (hole lam n m b) := by
  have C := T.components D hlam hn hm hS hG
  set I := T.input D hlam hn hm hS hG with hI
  set S := I.sys hlam hn hm with hSd
  have hNpos : 0 < n + m := by omega
  have hdom : ∀ E, fam (Bas lam n m) (hole lam n m b) E = dom lam n m b E := fam_dom
  have hdom' : ∀ w, hole lam n m b w = dom lam n m b (some w) := fun _ => rfl
  have hFC : ∀ V, V ∈ Comps (Julia lam n m) ↔ ∃ E, V = dom lam n m b E := fun V => by
    have : Comps (Julia lam n m) = FC lam n m := by unfold Comps FC; rw [← hc]
    rw [this, C.mem_FC]; exact exists_congr fun E => eq_comm
  have hfr : ∀ E, frontier (dom lam n m b E) = Subtype.val '' S.bd E := C.fr
  have hdisj : ∀ {E E' : Comp (n + m)}, E ≠ E' → Disjoint (dom lam n m b E) (dom lam n m b E') := fun {E E'} hne =>
    Set.disjoint_left.2 fun x h1 h2 => hne (C.inj ((C.comp E x h1).symm.trans (C.comp E' x h2)))
  have hcl : ∀ {E E' : Comp (n + m)}, E ≠ E' → closure (dom lam n m b E) ∩ closure (dom lam n m b E') = Subtype.val '' (S.bd E ∩ S.bd E') :=
    fun {E E'} hne => by rw [closure_inter_closure (C.open' E) (C.open' E') (hdisj hne)]; exact C.fr_inter E E'
  have hncard : ∀ X : Set (Julia lam n m), (Subtype.val '' X : Set Sph).ncard = X.ncard := fun X => ncard_image_of_injective _ Subtype.val_injective
  have hcor : ∀ w, corner (cell lam n m b) (hole lam n m b) w = Subtype.val '' S.K w := T.corner_eq D hlam hn hm hS hG
  have hKbd : ∀ w, S.K w ⊆ S.bd (some w) := fun w x hx => (S.mem_K_iff.1 hx).1
  have hne1 : ∀ (w : List (ZMod (n + m))) l, (some w : Comp (n + m)) ≠ some (w ++ [l]) := fun w l h => by
    rw [Option.some.injEq] at h; have := congrArg List.length h; simp at this
  have hcorner_fr : ∀ w l, corner (cell lam n m b) (hole lam n m b) (w ++ [l]) ∩ frontier (hole lam n m b w) =
      Subtype.val '' (S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ}) := fun w l => by
    rw [hcor, hdom', hfr, ← image_inter Subtype.val_injective, ← S.parent_contacts]
    congr 1; ext x; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, hKbd _ h1⟩
    · intro h; exact ⟨(S.parent_contacts w l ▸ h : x ∈ S.K (w ++ [l]) ∩ _).1, h.1⟩
  have hcorner_diff : ∀ w l, corner (cell lam n m b) (hole lam n m b) (w ++ [l]) \ closure (hole lam n m b w) =
      Subtype.val '' (S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ}) := fun w l => by
    rw [hcor]
    ext p; constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      refine ⟨x, ⟨hx, fun h1 => h (frontier_subset_closure ?_)⟩, rfl⟩
      rw [hdom', hfr]
      exact ⟨x, (S.parent_contacts w l ▸ (⟨hx, h1⟩ : x ∈ S.K (w ++ [l]) ∩ _) : x ∈ S.bd (some w) ∩ S.bd (some (w ++ [l]))).1, rfl⟩
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, fun h1 => h ?_⟩
      have h2 : (x : Sph) ∈ closure (dom lam n m b (some w)) ∩ closure (dom lam n m b (some (w ++ [l]))) :=
        ⟨h1, frontier_subset_closure (by rw [hfr]; exact ⟨x, hKbd _ hx, rfl⟩)⟩
      rw [hcl (hne1 w l), S.parent_contacts] at h2
      obtain ⟨y, hy, hyx⟩ := h2
      rw [← Subtype.val_injective hyx]; exact hy.2
  have hjul : Julia lam n m = cell lam n m b [] \ ⋃ w, hole lam n m b w := by
    have e : cell lam n m b [] = (Bas lam n m)ᶜ := by change (fun x => x) '' _ = _; exact image_id' _
    rw [e, ← compl_compl (Julia lam n m), ← hc, ← C.cover]
    ext x
    simp only [mem_compl_iff, mem_iUnion, Set.mem_sdiff, not_exists]
    constructor
    · intro h; exact ⟨h none, fun w => h (some w)⟩
    · rintro ⟨h1, h2⟩ E; cases E with
      | none => exact h1
      | some w => exact h2 w
  refine
    { root := ?_, trap := C.nil, cells := T.cells_G D hlam hn hm hS hG, cells_disj := fun w w' => T.cells_disj_G D hlam hn hm hG
      fatou := fun V => by simp only [hdom]; exact hFC V
      fatou_inj := fun E E' h => C.inj (by rwa [hdom, hdom] at h)
      jordan := fun E => by rw [hdom]; exact ⟨C.open' E, ⟨C.nonempty E, (T.dom_spec D hlam hn hm hS hG E).2.1⟩, C.curve E⟩
      depth := ?_, constr := ?_, corners_crit := ?_, julia := hjul, nested := ?_, contacts := ?_, contacts_eq := ?_, no_three := ?_, double := ?_, c_BT := ?_
      c_parent := ?_, c_others := ?_, c_other := ?_, c_le := ?_, graph := ?_ }
  · rw [closure_Omega D hlam hn hm hS]; change (fun x => x) '' _ = _; exact image_id' _
  · intro w
    rw [hole, image_image]
    exact (image_congr fun x hx => T.R_BrS D hlam hn hm w (T.Trap_off D hlam hn hm hx)).trans (image_id' _)
  · refine
      { disc := T.disc_cell D hlam hn hm hS hG
        jordan := fun w => ⟨C.open' (some w), ⟨C.nonempty (some w), ?_⟩, C.curve (some w)⟩
        sub := fun w => ?_
        corners := fun w => by rw [hcor, hncard, S.ncard_K]
        split := T.split_cell D hlam hn hm
        meet := ?_
        order := orderOf_rotH hNpos
        symm := T.symm_cell D hlam hn hm
        parent := fun w l => by rw [hcorner_fr, hncard, (S.theoremB_b w l).1]
        edge := ?_ }
    · exact (T.dom_spec D hlam hn hm hS hG (some w)).2.1
    · refine closure_minimal (image_mono (T.Trap_off D hlam hn hm)) (T.piece_frontier hlam hn hm hG w).1
    · rintro w i j hij p ⟨h1, h2⟩
      rw [cell_append] at h1 h2
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h1
      obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := h2
      have h3 := T.BrS_injOn D hlam hn hm w (brS_off T.toBranches hlam hn hm j hy) (brS_off T.toBranches hlam hn hm i hx) h
      obtain ⟨c, hcc, h4⟩ := T.meet_one hlam hn hm hij hx hy h3.symm
      have hcJ : (c : Sph) ∈ Julia lam n m := frontier_Bas_subset hlam hn hm (hG c hcc)
      rw [hcor, ← h4]
      exact ⟨S.G w ⟨c, hcJ⟩, ⟨⟨c, hcJ⟩, (I.sys_crit hlam hn hm _).2 ⟨c, hcc, rfl⟩, rfl⟩, T.coe_G D hlam hn hm hS hG w _⟩
    · intro w l
      have hg : ∀ j, Continuous (S.g j) := I.sys_g_continuous hlam hn hm (T.input_cont D hlam hn hm hS hG)
      have hδ : Continuous (I.toAngleData hlam hn hm).δ := Continuous.subtype_mk (continuous_coe.comp I.rays.cont_δ) _
      refine ⟨Subtype.val '' (S.G w '' ((S.τ ∩ range (S.g l)) \ range S.c)), ?_, ?_, ?_⟩
      · have h1 : (S.τ ∩ range (S.g l)) \ range S.c = _ := (I.toAngleData hlam hn hm).edge_eq l
        rw [h1]
        refine ((isPreconnected_Ioo.image _ (Continuous.continuousOn ?_)).image _ (S.G_cont hg w).continuousOn).image _
          continuous_subtype_val.continuousOn
        exact hδ.comp ((continuous_const (y := ((I.toAngleData hlam hn hm).t₀ : UnitAddCircle) - ang (n + m) l)).sub
          (show Continuous fun t : ℝ => (t : UnitAddCircle) from AddCircle.continuous_mk' 1))
      · rintro _ ⟨_, ⟨x, ⟨⟨hx1, -⟩, hx2⟩, rfl⟩, rfl⟩
        refine ⟨by rw [hdom', hfr]; exact ⟨_, ⟨x, hx1, rfl⟩, rfl⟩, ?_⟩
        rw [hcor]
        rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
        exact hx2 (S.G_injective w (Subtype.val_injective h) ▸ hy)
      · rw [hcorner_fr]
        exact image_mono fun x hx => S.corners_interior w l hx.1 ((S.theoremB_b w l).2 hx)
  · intro w
    rw [hcor, hdom', hfr]
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hKbd w hx, rfl⟩, (sys_crit_iter (hlam := hlam) (hn := hn) (hm := hm) I _ x).1 (S.mem_K_iff.1 hx).2⟩
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨x, S.mem_K_iff.2 ⟨hx, (sys_crit_iter (hlam := hlam) (hn := hn) (hm := hm) I _ x).2 h⟩, rfl⟩
  · -- formula (5.1), second part
    ext x
    simp only [mem_iInter, mem_iUnion₂]
    constructor
    · intro hx k
      have h1 : ∀ i, (Rhat lam n m)^[i] x ∉ Bas lam n m := fun i h =>
        basin_J ((R_iter_mem_basin i x).1 (connectedComponentIn_subset _ _ h)) hlam hn hm hx
      obtain ⟨w, hw, h⟩ := T.BrS_surj D hlam hn hm k fun i _ => h1 i
      exact ⟨w, hw, _, h1 k, h⟩
    · intro h
      rw [← compl_compl (Julia lam n m), ← hc]
      intro hx
      obtain ⟨k, hk⟩ := enters_Bas hlam hn hm hx
      obtain ⟨w, hw, y, hy, rfl⟩ := h k
      have hw : w.length = k := hw
      rw [← hw, T.R_BrS D hlam hn hm w hy] at hk
      exact hy hk
  · intro E w h
    have hne : E ≠ some w := by rintro rfl; simp [dep] at h
    rw [hdom, hdom', hcl hne, hcor]
    exact image_mono (S.contacts_corners h)
  · intro E E' hne h
    rw [hdom, hdom, hcl hne, S.contacts_equal hne h, image_empty]
  · intro E₁ E₂ E₃ h1 h2 h3
    rw [hdom, hdom, hdom, hfr, hfr, hfr, ← image_inter Subtype.val_injective, ← image_inter Subtype.val_injective, image_eq_empty,
      eq_empty_iff_forall_notMem]
    rintro x ⟨⟨a1, a2⟩, a3⟩
    exact S.no_three h1 h2 h3 a1 a2 a3
  · intro x
    have h1 := (Model.theoremC ⟨T.planeInput D hlam hn hm hS hG, C⟩).2.2.1 x
    rw [← h1]
    constructor
    · rintro ⟨E, E', hne, a1, a2⟩
      rw [hdom] at a1 a2
      exact ⟨_, C.mem_FC.2 ⟨E, rfl⟩, _, C.mem_FC.2 ⟨E', rfl⟩, fun h => hne (C.inj h), a1, a2⟩
    · rintro ⟨U, hU, V, hV, hne, a1, a2⟩
      obtain ⟨E, rfl⟩ := C.mem_FC.1 hU
      obtain ⟨E', rfl⟩ := C.mem_FC.1 hV
      exact ⟨E, E', fun h => hne (congrArg _ h), by rwa [hdom], by rwa [hdom]⟩
  · have h := hcl (E := none) (E' := some []) (by simp)
    rw [C.none', C.nil] at h
    rw [h, hncard]; exact S.cn_B_T
  · intro w l
    rw [inter_comm, hdom', hdom', hcl (hne1 w l), hncard]; exact S.cn_parent w l
  · intro w l
    rw [hcorner_diff, hncard, (S.theoremB_c w l).1]
  · intro w l p hp
    rw [hcorner_diff] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨E, ⟨h1, h2, h3⟩, -⟩ := S.other_corner_component hx
    refine ⟨E, h3, by rw [hdom, hfr]; exact ⟨x, h2, rfl⟩, fun E' h4 h5 => ?_⟩
    rw [hdom, hfr] at h5
    obtain ⟨y, hy, hyx⟩ := h5
    rw [Subtype.val_injective hyx] at hy
    by_contra hne
    exact S.no_three hne h4 h1 hy h2 (hKbd _ hx.1)
  · intro E E' hne h1 h2
    rw [hdom, hdom, hcl hne, hncard]
    exact ⟨(contacts_finite S hne).image _, S.cn_le hne h1 h2, S.max_lt_N⟩
  · let v : Comp (n + m) → Comps (Julia lam n m) := fun E => ⟨dom lam n m b E, (hFC _).2 ⟨E, rfl⟩⟩
    have hv : ∀ E, (contactGraph (Julia lam n m)).Reachable (v none) (v E) := fun E => by
      have h := S.contact_graph_connected E
      induction h with
      | refl => exact .refl _
      | tail _ h ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ⟨fun h1 => h.1 (C.inj (congrArg Subtype.val h1)), ?_⟩)
        obtain ⟨x, hx⟩ := h.2
        exact ⟨x, (C.fr_inter _ _).symm ▸ ⟨x, hx, rfl⟩⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨v none, ?_⟩
    rintro ⟨V, hV⟩
    obtain ⟨E, rfl⟩ := (hFC V).1 hV
    exact hv E

end Sectors

/-! ### The final paragraph -/

omit [NeZero (n + m)] in
/-- the final paragraph of Theorem C -/
structure FinalC (lam : ℂ) (n m : ℕ) : Prop where
  /-- `J` is a generalized Sierpiński gasket in the sense of Definition 5.2 -/
  drs : IsDRSGasket (n + m) m (Julia lam n m)
  /-- the properties (1) to (4) of Definition 5.3 -/
  props : HXYProps (Julia lam n m)
  /-- the smallest constant in (2) is `M = n + m` -/
  least : IsLeast {M : ℕ | ∀ U ∈ Comps (Julia lam n m), ∀ V ∈ Comps (Julia lam n m), U ≠ V → (frontier U ∩ frontier V).encard ≤ M} (n + m)
  compact : IsCompact (Julia lam n m)
  connected : IsConnected (Julia lam n m)
  interior_empty : interior (Julia lam n m) = ∅
  /-- if `J` is locally connected, it is a generalized Sierpiński gasket in the sense of Definition 5.3 -/
  hxy : LocallyConnectedSpace (Julia lam n m) → IsHXYGasket (Julia lam n m)

theorem comps_disjoint {K U V : Set Sph} (hU : U ∈ Comps K) (hV : V ∈ Comps K) (h : U ≠ V) : Disjoint U V := by
  obtain ⟨x, -, rfl⟩ := hU
  obtain ⟨y, -, rfl⟩ := hV
  exact Set.disjoint_left.2 fun z h1 h2 => h ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)

theorem StructureC.final {S U : List (ZMod (n + m)) → Set Sph} (h : StructureC lam n m S U) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (hconn : IsPreconnected (Julia lam n m)) : FinalC lam n m := by
  have hJo : IsOpen (Julia lam n m)ᶜ := isClosed_frontier.isOpen_compl
  have hop : ∀ V ∈ Comps (Julia lam n m), IsOpen V := by rintro _ ⟨x, -, rfl⟩; exact hJo.connectedComponentIn
  have hfc : ∀ V ∈ Comps (Julia lam n m), ∀ W ∈ Comps (Julia lam n m), V ≠ W → closure V ∩ closure W = frontier V ∩ frontier W :=
    fun V hV W hW hne => closure_inter_closure (hop V hV) (hop W hW) (comps_disjoint hV hW hne)
  have hB : Bas lam n m ∈ Comps (Julia lam n m) := (h.fatou _).2 ⟨none, rfl⟩
  have hT : Trap lam n m ∈ Comps (Julia lam n m) := (h.fatou _).2 ⟨some [], h.trap.symm⟩
  have hBT : Bas lam n m ≠ Trap lam n m := fun he => by
    have h1 : (none : Comp (n + m)) = some [] := h.fatou_inj (he.trans h.trap.symm)
    simp at h1
  have hBTn : (frontier (Bas lam n m) ∩ frontier (Trap lam n m)).encard = ((n + m : ℕ) : ℕ∞) := by
    rw [← hfc _ hB _ hT hBT, ← h.c_BT]
    exact (Set.Finite.cast_ncard_eq (finite_of_ncard_ne_zero (by rw [h.c_BT]; omega))).symm
  have hbound : ∀ V ∈ Comps (Julia lam n m), ∀ W ∈ Comps (Julia lam n m), V ≠ W →
      (frontier V ∩ frontier W).encard ≤ ((n + m : ℕ) : ℕ∞) := by
    intro V hV W hW hne
    by_cases h1 : V = Bas lam n m ∧ W = Trap lam n m
    · rw [h1.1, h1.2, hBTn]
    by_cases h2 : V = Trap lam n m ∧ W = Bas lam n m
    · rw [h2.1, h2.2, inter_comm, hBTn]
    rw [← hfc V hV W hW hne]
    obtain ⟨E, rfl⟩ := (h.fatou V).1 hV
    obtain ⟨E', rfl⟩ := (h.fatou W).1 hW
    obtain ⟨a1, a2, a3⟩ := h.c_le E E' (fun he => hne (congrArg _ he))
      (fun he => h1 ⟨by rw [he.1]; rfl, by rw [he.2]; exact h.trap⟩) (fun he => h2 ⟨by rw [he.1]; exact h.trap, by rw [he.2]; rfl⟩)
    rw [← a1.cast_ncard_eq]
    exact_mod_cast a2.trans a3.le
  have hprops : HXYProps (Julia lam n m) := by
    refine ⟨?_, ⟨n + m, by omega, hbound⟩, ?_, h.graph⟩
    · intro V hV
      obtain ⟨E, rfl⟩ := (h.fatou V).1 hV
      exact h.jordan E
    · intro V hV W hW X hX h1 h2 h3
      obtain ⟨E, rfl⟩ := (h.fatou V).1 hV
      obtain ⟨E', rfl⟩ := (h.fatou W).1 hW
      obtain ⟨E'', rfl⟩ := (h.fatou X).1 hX
      exact h.no_three E E' E'' (fun he => h1 (congrArg _ he)) (fun he => h2 (congrArg _ he)) (fun he => h3 (congrArg _ he))
  have hcpt : IsCompact (Julia lam n m) := isClosed_frontier.isCompact
  have hne : (Julia lam n m).Nonempty := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (m * lam / n : ℂ) (show 0 < n + m by omega)
    exact ⟨_, frontier_Bas_subset hlam hn hm (hG c hc)⟩
  have hint : interior (Julia lam n m) = ∅ := by
    have h1 := interior_frontier (isOpen_basin (lam := lam) hlam hn hm).isClosed_compl
    rwa [frontier_compl] at h1
  exact
    { drs := ⟨by omega, hm, by omega, S, U, _, h.constr, h.julia⟩
      props := hprops
      least := ⟨hbound, fun M hM => by
        have h1 := hM _ hB _ hT hBT
        rw [hBTn] at h1; exact_mod_cast h1⟩
      compact := hcpt
      connected := ⟨hne, hconn⟩
      interior_empty := hint
      hxy := fun hl => { hprops with compact := hcpt, connected := ⟨hne, hconn⟩, locally_connected := hl, interior_empty := hint } }

/-! ### No other Fatou components -/

namespace Sectors

variable {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
include T D hlam hn hm hS hG

/-- **Lemma 5.1**, first part, for maps with (G): the Fatou set is the basin of `∞`. -/
theorem basin_compl_G (hSu : Sullivan) : basin lam n m = (Julia lam n m)ᶜ := by
  have hn1 : 1 ≤ n := by omega
  have hbo := isOpen_basin (lam := lam) hlam hn hm
  refine subset_antisymm (fun x hx => basin_J hx hlam hn hm) fun x hx => ?_
  by_contra hxb
  obtain ⟨hP, hd⟩ := poly_facts (lam := lam) hn1 m
  have hrat := ratMap_eq hlam hn1 hm
  have key := hSu (X ^ (n + m) + C lam) (X ^ m) n hn hP (monic_X_pow m) (coprime_PQ hlam) hd (basin lam n m) (by rw [hrat]; rfl)
  rw [hrat] at key
  have hV : connectedComponentIn (Julia lam n m)ᶜ x ∈ Comps (frontier (basin lam n m)) := ⟨x, hx, rfl⟩
  have hVd : Disjoint (connectedComponentIn (Julia lam n m)ᶜ x) (basin lam n m) := by
    rcases conn_compl_frontier hbo isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) with h | h
    · exact absurd (h (mem_connectedComponentIn hx)) hxb
    · exact h
  -- the critical points
  have hcrit : ∀ c ∈ critSet (X ^ (n + m) + C lam) (X ^ m), c ∈ basin lam n m ∨ c ∈ frontier (Bas lam n m) := by
    intro c hc
    rcases critSet_sub hn1 hm c hc with rfl | ⟨a, rfl, rfl | ha⟩
    · exact Or.inl infty_mem_basin
    · exact Or.inl zero_mem_basin
    · exact Or.inr (hG a ha)
  rcases key _ hV hVd with ⟨c, hc, h1, h2⟩ | ⟨W, hW, hWd, hWf⟩
  · exact (hcrit c hc).elim h2 fun h => h1 (frontier_Bas_subset hlam hn hm h)
  · obtain ⟨y, hy, rfl⟩ := hW
    set W := connectedComponentIn (frontier (basin lam n m))ᶜ y with hWdef
    have hWo : IsOpen W := isClosed_frontier.isOpen_compl.connectedComponentIn
    have hWJ : W ⊆ (frontier (basin lam n m))ᶜ := connectedComponentIn_subset _ _
    have hyW : y ∈ W := mem_connectedComponentIn hy
    -- `∂W ⊆ β`
    have h0 : ((0 : ℂ) : Sph) ∉ closure (Bas lam n m) := fun h => by
      obtain ⟨z, h1, h2⟩ := mem_closure_iff.1 h _ (isOpen_Trap hlam hn hm) (mem_connectedComponentIn zero_mem_basin)
      exact T.Trap_off D hlam hn hm h1 h2
    have hβinv : ∀ k, ∀ z ∈ frontier (Bas lam n m), (Rhat lam n m)^[k] z ∈ frontier (Bas lam n m) := by
      intro k z hz
      induction k with
      | zero => exact hz
      | succ k ih => rw [iterate_succ_apply']; exact (preimage_frontier_Bas hlam hn hm _).2 (Or.inl ih)
    have hpost : {z | ∃ c ∈ critSet (X ^ (n + m) + C lam) (X ^ m), ∃ k : ℕ, z = (Rhat lam n m)^[k] c} ⊆
        {((0 : ℂ) : Sph)} ∪ closure (Bas lam n m) := by
      rintro _ ⟨c, hc, k, rfl⟩
      have hinf : (∞ : Sph) ∈ closure (Bas lam n m) := subset_closure (mem_connectedComponentIn infty_mem_basin)
      rcases critSet_sub hn1 hm c hc with rfl | ⟨a, rfl, rfl | ha⟩
      · rw [Rhat_iter_infty]; exact Or.inr hinf
      · cases k with
        | zero => exact Or.inl rfl
        | succ k => rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty]; exact Or.inr hinf
      · exact Or.inr (frontier_subset_closure (hβinv k _ (hG a ha)))
    have hWβ : frontier W ⊆ closure (Bas lam n m) := by
      intro z hz
      have h1 := closure_minimal hpost (isClosed_singleton.union isClosed_closure) (hWf hz)
      refine h1.resolve_left fun h2 => ?_
      have h3 : z = ((0 : ℂ) : Sph) := h2
      have h4 : z ∈ closure W ∩ basin lam n m := ⟨frontier_subset_closure hz, h3 ▸ zero_mem_basin⟩
      exact Set.disjoint_left.1 (hWd.closure_left hbo) h4.1 h4.2
    have hWΩ : y ∈ (closure (Bas lam n m))ᶜ := fun h => by
      rw [closure_eq_self_union_frontier] at h
      exact h.elim (fun h => Set.disjoint_left.1 hWd hyW (connectedComponentIn_subset _ _ h)) fun h => hy (frontier_Bas_subset hlam hn hm h)
    have hsub : (closure (Bas lam n m))ᶜ ⊆ W := by
      refine (Omega_conn D hlam hn hm hS).subset_of_closure_inter_subset hWo ⟨y, hWΩ, hyW⟩ ?_
      rintro z ⟨h1, h2⟩
      by_contra h3
      exact h2 (hWβ (hWo.frontier_eq ▸ ⟨h1, h3⟩))
    exact Set.disjoint_left.1 hWd (hsub h0) zero_mem_basin

end Sectors

/-! ### The theorems -/

/-- What the article uses of Sullivan's theorem: Lemma 5.1, first part, for maps with (G). It follows from `Sullivan` (`sullivanG_of_sullivan`);
it is proved without this hypothesis in `Gasket/Wandering.lean`. -/
def SullivanG : Prop :=
  ∀ {lam : ℂ} {n m : ℕ}, lam ≠ 0 → 2 ≤ n → 1 ≤ m → HypG lam n m → basin lam n m = (Julia lam n m)ᶜ

omit [NeZero (n + m)] in
theorem sullivanG_of_sullivan (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hSu : Sullivan) : SullivanG := by
  intro lam n m hlam hn hm h
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨Φ, D⟩ := exists_discCoord hB hC hlam hn hm h.crit h.lc
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS h.crit
  exact T.basin_compl_G D hlam hn hm hS h.crit hSu

omit [NeZero (n + m)] in
/-- **Theorem C** for maps with (G), complete: (a) to (e) and the final paragraph. -/
theorem theoremC_full_G [NeZero (n + m)] (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hSu : SullivanG) (hlam : lam ≠ 0) (hn : 2 ≤ n)
    (hm : 1 ≤ m) (h : HypG lam n m) : (∃ S U, StructureC lam n m S U) ∧ FinalC lam n m := by
  obtain ⟨Φ, D⟩ := exists_discCoord hB hC hlam hn hm h.crit h.lc
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS h.crit
  have h1 := T.structureC D hlam hn hm hS h.crit (hSu hlam hn hm h)
  exact ⟨⟨_, _, h1⟩, h1.final hlam hn hm h.crit (T.planeInput D hlam hn hm hS h.crit).conn⟩

omit [NeZero (n + m)] in
/-- **Theorem C** for MS maps, complete: (a) to (e) and the final paragraph; `J` is a generalized gasket in the sense of both definitions. -/
theorem theoremC_full_MS [NeZero (n + m)] (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n)
    (hm : 1 ≤ m) (h : IsMS lam n m) : (∃ S U, StructureC lam n m S U) ∧ FinalC lam n m ∧ IsHXYGasket (Julia lam n m) := by
  obtain ⟨Φ, D⟩ := exists_discCoord_ms hB hM hNI hlam hn hm h.crit h.fin
  obtain ⟨b, θ₀, T⟩ := D.exists_sectors hlam hn hm hS h.crit
  have h1 := T.structureC D hlam hn hm hS h.crit (T.basin_compl D hlam hn hm hS h.crit hM hNI h.fin)
  have h2 := h1.final hlam hn hm h.crit (T.planeInput D hlam hn hm hS h.crit).conn
  exact ⟨⟨_, _, h1⟩, h2, h2.hxy (lemma_2_7 hlam hn hm hB hS hM hNI h).2.2.2⟩

/-- **Lemma 5.1** for maps with (G): the Fatou set is the basin of `∞`. -/
theorem fatou_G {lam : ℂ} {n m : ℕ} (hSu : SullivanG) (hlam : lam ≠ 0) (hn : 2 ≤ n)
    (hm : 1 ≤ m) (h : HypG lam n m) : basin lam n m = (Julia lam n m)ᶜ := hSu hlam hn hm h

/-- **Theorem D(c)** for maps with (G) -/
theorem theoremD_c_G {lam mu : ℂ} {n m n' m' : ℕ} (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hSu : SullivanG) (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (h : HypG lam n m) (h' : HypG mu n' m') (H : Sph ≃ₜ Sph)
    (hJ : H '' Julia lam n m = Julia mu n' m') :
    (n = n' ∧ m = m') ∧ (n ≠ m → H '' Bas lam n m = Bas mu n' m' ∧ H '' Trap lam n m = Trap mu n' m') := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  obtain ⟨I', d', M'⟩ := model_G hmu hn' hm' hB hC hS h'
  exact M.theoremD_c M' (fatou_G hSu hlam hn hm h) (fatou_G hSu hmu hn' hm' h') H hJ

end Gasket
