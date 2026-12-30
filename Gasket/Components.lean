import Gasket.Small
import Gasket.Flip

/-!
# The Fatou components (Lemma 5.1)

The components of the basin of `∞` are `B` and the domains `U_w`, one for each finite word `w`; all are bounded by Jordan curves. For MS
maps the basin is the whole complement of `J`, and `J` is locally connected.
-/

namespace Gasket

open Complex Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)]

/-- The family `d` of open sets is the family of the components of the basin, in the numbering by `none` (for `B`) and words; its
boundary curves are the curves `bd E` of the combinatorial system. -/
structure Components (I : Input lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (d : Comp (n + m) → Set Sph) : Prop where
  none' : d none = Bas lam n m
  nil : d (some []) = Trap lam n m
  open' : ∀ E, IsOpen (d E)
  nonempty : ∀ E, (d E).Nonempty
  comp : ∀ E, ∀ x ∈ d E, connectedComponentIn (basin lam n m) x = d E
  cover : ⋃ E, d E = basin lam n m
  inj : Injective d
  fr : ∀ E, frontier (d E) = Subtype.val '' (I.sys hlam hn hm).bd E
  curve : ∀ E, ∃ e : UnitAddCircle → Sph, Continuous e ∧ Injective e ∧ range e = frontier (d E)

/-- the orbit of a point of the basin enters `B` -/
theorem enters_Bas (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {x : Sph} (hx : x ∈ basin lam n m) : ∃ k, (Rhat lam n m)^[k] x ∈ Bas lam n m :=
  ((show Tendsto _ _ _ from hx).eventually ((isOpen_Bas hlam hn hm).mem_nhds (mem_connectedComponentIn infty_mem_basin))).exists

namespace Sectors

variable {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
include T D hlam hn hm

/-- a point off `B` is the image of its image under a branch -/
theorem brS_surj {x : Sph} (hx0 : x ≠ ((0 : ℂ) : Sph)) (h1 : Rhat lam n m x ∉ Bas lam n m) : ∃ j, brS b j (Rhat lam n m x) = x := by
  have hx : x ∉ Bas lam n m := fun h => h1 (by have : x ∈ Rhat lam n m ⁻¹' Bas lam n m := preimage_Bas hlam hn hm ▸ Or.inl h
                                               exact this)
  obtain ⟨-, h2⟩ := low_KC hx
  have hz : low x ≠ 0 := fun h => hx0 (by rw [← h2, h])
  have h3 : Rhat lam n m x = (R lam n m (low x) : Sph) := by rw [← h2, Rhat_coe hz, low_coe]
  obtain ⟨j, hj⟩ := T.surj hlam (by omega) hm hz (by change (R lam n m (low x) : Sph) ∉ _; rw [← h3]; exact h1)
  exact ⟨j, by rw [h3, brS, low_coe, hj, h2]⟩

theorem BrS_surj (k : ℕ) {x : Sph} (h : ∀ i ≤ k, (Rhat lam n m)^[i] x ∉ Bas lam n m) :
    ∃ w : List (ZMod (n + m)), w.length = k ∧ BrS b w ((Rhat lam n m)^[k] x) = x := by
  induction k generalizing x with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, h1⟩ := ih (x := Rhat lam n m x) fun i hi => by rw [← iterate_succ_apply]; exact h (i + 1) (by omega)
    obtain ⟨j, hj⟩ := brS_surj T D hlam hn hm (x := x) (fun h0 => h 1 (by omega) (by
      change Rhat lam n m x ∈ _
      rw [h0, Rhat_zero]; exact mem_connectedComponentIn infty_mem_basin)) (h 1 (by omega))
    exact ⟨j :: w, by rw [List.length_cons, hw], by rw [iterate_succ_apply, BrS, h1, hj]⟩

include hS hG in
/-- **Lemma 5.1**: the components of the basin. -/
theorem components : Components (T.input D hlam hn hm hS hG) hlam hn hm (dom lam n m b) := by
  have hspec := T.dom_spec D hlam hn hm hS hG
  set I := T.input D hlam hn hm hS hG with hI
  have hbo := isOpen_basin (lam := lam) hlam hn hm
  have hcurve : ∀ E, ∃ e : UnitAddCircle → Sph, Continuous e ∧ Injective e ∧ range e = frontier (dom lam n m b E) := by
    intro E
    have hγ : Continuous (I.toAngleData hlam hn hm).γ := Continuous.subtype_mk (continuous_coe.comp I.rays.cont_γ) _
    have hδ : Continuous (I.toAngleData hlam hn hm).δ := Continuous.subtype_mk (continuous_coe.comp I.rays.cont_δ) _
    have hg : ∀ j, Continuous ((I.toAngleData hlam hn hm).g j) := I.sys_g_continuous hlam hn hm (T.input_cont D hlam hn hm hS hG)
    obtain ⟨e, he, hi, hr⟩ := (I.toAngleData hlam hn hm).param hγ hδ hg E
    refine ⟨Subtype.val ∘ e, continuous_subtype_val.comp he, Subtype.val_injective.comp hi, ?_⟩
    rw [range_comp, hr, (hspec E).2.2.2.2]; rfl
  have hinf : ∀ E, ((I.sys hlam hn hm).bd E).Infinite := by
    intro E h
    obtain ⟨e, -, hi, hr⟩ := hcurve E
    have h1 : (range e).Finite := by rw [hr, (hspec E).2.2.2.2]; exact h.image _
    have : Infinite UnitAddCircle := by
      refine Set.infinite_univ_iff.1 ?_
      have h2 : InjOn (fun s : ℝ => (s : UnitAddCircle)) (Ico 0 (0 + 1)) :=
        fun a ha b hb h => (AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).1 h
      exact ((Ico_infinite (by norm_num)).image h2).mono (subset_univ _)
    exact infinite_range_of_injective hi h1
  refine ⟨rfl, ?_, fun E => (hspec E).1, fun E => (hspec E).2.2.1, ?_, ?_, ?_, fun E => (hspec E).2.2.2.2, hcurve⟩
  · change (fun x => x) '' _ = _; exact image_id' _
  · intro E x hx
    obtain ⟨ho, hc, -, hsub, hfr⟩ := hspec E
    refine subset_antisymm ?_ (hc.subset_connectedComponentIn hx hsub)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho ⟨x, mem_connectedComponentIn (hsub hx), hx⟩ ?_
    rintro y ⟨hy1, hy2⟩
    by_contra h
    have h1 : y ∈ frontier (dom lam n m b E) := by rw [ho.frontier_eq]; exact ⟨hy1, h⟩
    rw [hfr] at h1
    obtain ⟨z, -, rfl⟩ := h1
    exact basin_J (connectedComponentIn_subset _ _ hy2) hlam hn hm z.2
  · refine subset_antisymm (iUnion_subset fun E => (hspec E).2.2.2.1) fun x hx => mem_iUnion.2 ?_
    classical
    have hex := enters_Bas hlam hn hm hx
    rcases hk : Nat.find hex with _ | k
    · exact ⟨none, by have := Nat.find_spec hex; rw [hk] at this; exact this⟩
    · have h1 := Nat.find_spec hex
      rw [hk, iterate_succ_apply'] at h1
      have h2 : ∀ i ≤ k, (Rhat lam n m)^[i] x ∉ Bas lam n m := fun i hi => Nat.find_min hex (by omega)
      have h3 : (Rhat lam n m)^[k] x ∈ Bas lam n m ∪ Trap lam n m := preimage_Bas hlam hn hm ▸ h1
      obtain ⟨w, -, hw⟩ := BrS_surj T D hlam hn hm k h2
      exact ⟨some w, _, h3.resolve_left (h2 k le_rfl), hw⟩
  · intro E E' h
    by_contra hne
    have h1 : (I.sys hlam hn hm).bd E = (I.sys hlam hn hm).bd E' :=
      Subtype.val_injective.image_injective ((hspec E).2.2.2.2.symm.trans (h ▸ (hspec E').2.2.2.2))
    have h2 := contacts_finite (I.sys hlam hn hm) hne
    rw [← h1, inter_self] at h2
    exact hinf E h2

include hS hG in
/-- For MS maps the pieces are small; so every point off the basin lies in `J`. -/
theorem basin_compl (hM : Mane) (hNI : NoIndifferent) (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite) :
    basin lam n m = (Julia lam n m)ᶜ := by
  choose U hU hUV using fun θ => mane_pt hlam hn hm hG hM hNI hfin (D.range_gam hlam hn hm ▸ ⟨θ, rfl⟩ : (gam Φ θ : Sph) ∈ frontier (Bas lam n m))
  refine subset_antisymm (fun x hx => basin_J hx hlam hn hm) fun x hx => ?_
  by_contra hxb
  have hoff : ∀ k, (Rhat lam n m)^[k] x ∉ Bas lam n m := fun k h =>
    hxb ((R_iter_mem_basin k x).1 (connectedComponentIn_subset _ _ h))
  have hx0 := (low_KC (hoff 0)).2
  have hx0 : ((low x : ℂ) : Sph) = x := hx0
  have hJc : IsClosed (((↑) : ℂ → Sph) ⁻¹' Julia lam n m) := isClosed_frontier.preimage continuous_coe
  refine hx (hx0 ▸ (hJc.closure_eq ▸ Metric.mem_closure_iff.2 fun ε hε => ?_ : low x ∈ ((↑) : ℂ → Sph) ⁻¹' Julia lam n m))
  obtain ⟨k, hk⟩ := T.small_pieces D hlam hn hm hG hU hUV hε
  obtain ⟨w, hw, h1⟩ := BrS_surj T D hlam hn hm k (x := x) fun i _ => hoff i
  obtain ⟨p, hp⟩ := hk w hw
  have h2 := hp _ (hoff k)
  rw [h1] at h2
  have h3 : (gam Φ 0 : Sph) ∉ Bas lam n m := D.gam_K hlam hn hm 0
  refine ⟨low (BrS b w (gam Φ 0)), ?_, ?_⟩
  · refine mem_preimage.2 ?_
    rw [(low_KC (BrS_off T.toBranches hlam hn hm w h3)).2]
    have := T.coe_G D hlam hn hm hS hG w ⟨_, gam_J D hlam hn hm 0⟩
    rw [← this]; exact Subtype.coe_prop _
  · have h4 := hp _ h3
    rw [dist_eq_norm]
    calc _ = ‖(low x - p) - (low (BrS b w (gam Φ 0)) - p)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < ε := by linarith

end Sectors

/-- If the pieces shrink, `J` is locally connected (quoted in the article from Milnor, Theorems 19.6 and 19.7). -/
theorem locallyConnected_of_shrinks {J : Type*} [TopologicalSpace J] [T2Space J] [CompactSpace J] {N k l : ℕ} [NeZero N] [PreconnectedSpace J] {S : GasketSystem J N k l} (hcl : ∀ w, IsClosed (range (S.G w)))
    (hS : Shrinks S) : LocallyConnectedSpace J := by
  refine locallyConnectedSpace_of_connected_bases (fun x k => ⋃ w ∈ {w : List (ZMod N) | w.length = k ∧ x ∈ range (S.G w)}, range (S.G w))
    (fun _ _ => True) (fun x => ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩) fun x k _ => ?_
  · obtain ⟨k, hk⟩ := hS.shrink x U hU
    exact ⟨k, trivial, iUnion₂_subset fun w hw => hk w hw.1 hw.2⟩
  · rintro ⟨k, -, hk⟩
    refine mem_of_superset ?_ hk
    have hf : {w : List (ZMod N) | w.length = k ∧ x ∉ range (S.G w)}.Finite :=
      (List.finite_length_eq (ZMod N) k).subset fun w hw => hw.1
    have h1 : IsOpen (⋃ w ∈ {w : List (ZMod N) | w.length = k ∧ x ∉ range (S.G w)}, range (S.G w))ᶜ :=
      (hf.isClosed_biUnion fun w _ => hcl w).isOpen_compl
    refine mem_of_superset (h1.mem_nhds fun h => ?_) fun y hy => ?_
    · obtain ⟨w, hw, h2⟩ := mem_iUnion₂.1 h; exact hw.2 h2
    · obtain ⟨w, hw, h2⟩ := S.G_cover k y
      by_cases h3 : x ∈ range (S.G w)
      · exact mem_iUnion₂.2 ⟨w, ⟨hw, h3⟩, _, h2⟩
      · exact (hy (mem_iUnion₂.2 ⟨w, ⟨hw, h3⟩, _, h2⟩)).elim
  · rw [biUnion_eq_iUnion]
    refine isPreconnected_iUnion ⟨x, mem_iInter.2 fun w => w.2.2⟩ fun w => ?_
    exact isPreconnected_range (S.G_cont hS.hg w)

end Gasket
