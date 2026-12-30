import Gasket.Final
import Gasket.Turn
import Gasket.GasketDefs

/-!
# Theorem C, complete

All parts of Theorem C for the actual Fatou components and the actual cells of `R_{λ,n,m}`: the construction (a), the contacts (b) to (e), and the
final paragraph, that `J` is a generalized Sierpiński gasket in the sense of both definitions, with the smallest constant `M = n + m`.
For maps with (G) this needs Lemma 5.1, that there are no Fatou components outside the basin of `∞`; as in the article this is deduced from the
theorems of Sullivan and Fatou (`Sullivan`). For MS maps it has been proved in `Gasket/Components.lean` from Mañé's theorem.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open GasketSystem hiding X
open OnePoint hiding some

/-! ### The theorem from textbooks -/

/-- **Sullivan's theorem with the classification of the periodic Fatou components** (Milnor, Section 16; Section 8, Theorems 10.15 and
11.17, Lemma 15.7), for maps with a superattracting fixed point at `∞`, whose Julia set is the boundary of the basin of `∞`. Let `V` be a Fatou component outside the basin of `∞`. It
is eventually mapped into a cycle of components. Either this belongs to an attracting or parabolic cycle; then the Fatou set contains a critical point whose
orbit does not tend to `∞`. Or it consists of rotation domains `W`; then `∂W` lies in the closure of the critical orbits. -/
def Sullivan : Prop :=
  ∀ (P Q : ℂ[X]) (n : ℕ), 2 ≤ n → P.Monic → Q.Monic → IsCoprime P Q → P.natDegree = Q.natDegree + n →
    ∀ A : Set Sph, A = {x | Tendsto (fun k => (ratMap P Q)^[k] x) atTop (𝓝 ∞)} →
      ∀ V ∈ Comps (frontier A), Disjoint V A →
        (∃ c ∈ critSet P Q, c ∉ frontier A ∧ c ∉ A) ∨
        ∃ W ∈ Comps (frontier A), Disjoint W A ∧ frontier W ⊆ closure {y | ∃ c ∈ critSet P Q, ∃ k : ℕ, y = (ratMap P Q)^[k] c}

/-! ### Topological preliminaries -/

theorem conn_compl_frontier {A V : Set Sph} (hA : IsOpen A) (hV : IsPreconnected V) (h : V ⊆ (frontier A)ᶜ) : V ⊆ A ∨ Disjoint V A := by
  by_cases hne : (V ∩ A).Nonempty
  · refine Or.inl (hV.subset_of_closure_inter_subset hA hne ?_)
    rintro x ⟨h1, h2⟩
    by_contra h3
    exact h h2 (hA.frontier_eq ▸ ⟨h1, h3⟩)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne))

/-- closures of disjoint open sets meet only in boundary points -/
theorem closure_inter_closure {U V : Set Sph} (hU : IsOpen U) (hV : IsOpen V) (h : Disjoint U V) :
    closure U ∩ closure V = frontier U ∩ frontier V := by
  rw [hU.frontier_eq, hV.frontier_eq]
  ext x; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun h3 => Set.disjoint_left.1 (h.closure_right hU) h3 h2⟩, ⟨h2, fun h3 => Set.disjoint_left.1 (h.closure_left hV) h1 h3⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2.1⟩

variable {lam : ℂ} {n m : ℕ}

/-! ### Rotations -/

theorem omega_facts (n m : ℕ) (hn : 2 ≤ n) (i : ℕ) : omega (n + m) ^ i ≠ 0 ∧ (omega (n + m) ^ i) ^ (n + m) = 1 :=
  ⟨pow_ne_zero _ (omega_ne_zero _), by rw [← pow_mul, mul_comm, pow_mul, omega_pow_self (by omega), one_pow]⟩

theorem rot_basin_iff (hn : 2 ≤ n) {u : ℂ} (hu0 : u ≠ 0) (hu : u ^ (n + m) = 1) (x : Sph) : rot u x ∈ basin lam n m ↔ x ∈ basin lam n m := by
  refine ⟨fun h => ?_, rot_mem_basin (by omega) hu⟩
  have h1 := rot_mem_basin (by omega) (show u⁻¹ ^ (n + m) = 1 by rw [inv_pow, hu, inv_one]) h
  have h2 : rot u⁻¹ (rot u x) = x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rw [rot_coe, rot_coe, inv_mul_cancel_left₀ hu0]
  rwa [h2] at h1

theorem rotH_basin (hn : 2 ≤ n) {u : ℂ} (hu0 : u ≠ 0) (hu : u ^ (n + m) = 1) : rotH u hu0 '' basin lam n m = basin lam n m := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [rotH_apply]; exact (rot_basin_iff hn hu0 hu x).2 hx
  · intro hy
    refine ⟨(rotH u hu0).symm y, (rot_basin_iff hn hu0 hu _).1 ?_, (rotH u hu0).apply_symm_apply y⟩
    rwa [← rotH_apply u hu0, (rotH u hu0).apply_symm_apply]

theorem rotH_Bas (hn : 2 ≤ n) {u : ℂ} (hu0 : u ≠ 0) (hu : u ^ (n + m) = 1) : rotH u hu0 '' Bas lam n m = Bas lam n m := by
  rw [Bas, (rotH u hu0).image_connectedComponentIn infty_mem_basin, rotH_basin hn hu0 hu]; rfl

theorem rotH_Trap (hn : 2 ≤ n) {u : ℂ} (hu0 : u ≠ 0) (hu : u ^ (n + m) = 1) : rotH u hu0 '' Trap lam n m = Trap lam n m := by
  rw [Trap, (rotH u hu0).image_connectedComponentIn zero_mem_basin, rotH_basin hn hu0 hu]
  congr 1; rw [rotH_apply, rot_coe, mul_zero]

theorem rotH_pow {u : ℂ} (hu0 : u ≠ 0) (k : ℕ) (x : Sph) : ((rotH u hu0) ^ k) x = rot (u ^ k) x := by
  induction k generalizing x with
  | zero =>
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rw [pow_zero, pow_zero, rot_coe, one_mul]; rfl
  | succ k ih =>
    rw [pow_succ]
    change ((rotH u hu0) ^ k) (rotH u hu0 x) = _
    rw [ih, rotH_apply]
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rw [rot_coe, rot_coe, rot_coe, pow_succ, mul_assoc]

/-- the rotation `z ↦ e^{2πi/N} z` has order `N` -/
theorem orderOf_rotH {N : ℕ} (hN : 0 < N) : orderOf (rotH (omega N) (omega_ne_zero N)) = N := by
  rw [orderOf_eq_iff hN]
  constructor
  · ext x : 1
    rw [rotH_pow, omega_pow_self hN.ne']
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rw [rot_coe, one_mul]; rfl
  · intro k hk hk0 h
    have h1 := congrArg (fun f : Sph ≃ₜ Sph => f ((1 : ℂ) : Sph)) h
    simp only [rotH_pow, rot_coe, mul_one] at h1
    exact (omega_prim hN.ne').pow_ne_one_of_pos_of_lt hk0.ne' hk (coe_injective h1)

/-! ### The edges -/

namespace AngleData

variable {J : Type*} {N : ℕ} [NeZero N] (A : AngleData J N n m)

/-- the points of the edge `e_l` which are not corners form an open arc -/
theorem edge_eq (l : ZMod N) : (range A.δ ∩ range (A.g l)) \ range A.c =
    (fun s : ℝ => A.δ (A.t₀ - ang N l - (s : UnitAddCircle))) '' Ioo 0 (1 / N) := by
  have hNp : (0 : ℝ) < N := N_pos
  have hc : ∀ k, A.c k = A.δ ((A.t₀ : UnitAddCircle) - ang N k) := A.corner
  rw [inter_comm, A.arc_τ]
  ext x; constructor
  · rintro ⟨⟨s, hs, rfl⟩, hx⟩
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩
    · rintro rfl
      exact hx ⟨l, by simp only [hc, AddCircle.coe_zero, sub_zero]⟩
    · rintro rfl
      exact hx ⟨l + 1, by simp only [hc, ang_add, ang_one', sub_sub]⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s, Ioo_subset_Icc_self hs, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    rw [hc] at hk
    have h1 := A.δ_inj hk
    rw [sub_sub] at h1
    have h2 : ang N l + (s : UnitAddCircle) = ang N k + ((0 : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_zero, add_zero]; exact (sub_right_injective h1).symm
    have h0 : (0 : ℝ) < 1 / N := by positivity
    rcases arc_overlap N (Ioo_subset_Icc_self hs) ⟨le_rfl, h0.le⟩ h2 with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact hs.1.ne' h
    · exact hs.2.ne h
    · exact h0.ne h

end AngleData

/-! ### Words, cells and domains -/

variable [NeZero (n + m)]

omit [NeZero (n + m)] in
theorem BrS_append (b : ZMod (n + m) → ℂ → ℂ) (u v : List (ZMod (n + m))) (x : Sph) : BrS b (u ++ v) x = BrS b u (BrS b v x) := by
  induction u with
  | nil => rfl
  | cons j u ih => rw [List.cons_append, BrS, ih, BrS]

/-- the closed cell `S̄_w = G_w(Ω̄)`, `Ω̄ = Ĉ \ B` -/
noncomputable def cell (lam : ℂ) (n m : ℕ) [NeZero (n + m)] (b : ZMod (n + m) → ℂ → ℂ) (w : List (ZMod (n + m))) : Set Sph :=
  BrS b w '' (Bas lam n m)ᶜ

/-- the domain `U_w = G_w(T)` -/
noncomputable def hole (lam : ℂ) (n m : ℕ) [NeZero (n + m)] (b : ZMod (n + m) → ℂ → ℂ) (w : List (ZMod (n + m))) : Set Sph :=
  BrS b w '' Trap lam n m

namespace Sectors

variable {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
include T D hlam hn hm

theorem BrS_injOn (w : List (ZMod (n + m))) : InjOn (BrS b w) (Bas lam n m)ᶜ := fun x hx y hy h => by
  rw [← T.R_BrS D hlam hn hm w hx, h, T.R_BrS D hlam hn hm w hy]

theorem Trap_off : Trap lam n m ⊆ (Bas lam n m)ᶜ := fun _ hx =>
  trap_off T.toBranches hlam hn hm (subset_closure hx) (D.zero_mem_KC hn)

omit T D [NeZero (n + m)] in
theorem fB_off : frontier (Bas lam n m) ⊆ (Bas lam n m)ᶜ := fun x hx h => by
  rw [(isOpen_Bas hlam hn hm).frontier_eq] at hx; exact hx.2 h

theorem fT_off : frontier (Trap lam n m) ⊆ (Bas lam n m)ᶜ := fun _ hx =>
  trap_off T.toBranches hlam hn hm (frontier_subset_closure hx) (D.zero_mem_KC hn)

include hG in
/-- `∂S_w = G_w(β)` -/
theorem frontier_cell (w : List (ZMod (n + m))) : frontier (cell lam n m b w) = BrS b w '' frontier (Bas lam n m) := by
  have hBo := isOpen_Bas (lam := lam) hlam hn hm
  obtain ⟨hcl, hop⟩ := T.piece_frontier hlam hn hm hG w
  apply subset_antisymm
  · rintro p ⟨h1, h2⟩
    rw [cell, hcl.closure_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    refine ⟨x, ?_, rfl⟩
    rw [hBo.frontier_eq]
    refine ⟨?_, hx⟩
    by_contra h3
    exact h2 (mem_interior.2 ⟨_, image_mono (compl_subset_compl.2 subset_closure), hop, ⟨x, h3, rfl⟩⟩)
  · rintro _ ⟨x, hx, rfl⟩
    have hxB := fB_off hlam hn hm hx
    refine ⟨subset_closure ⟨x, hxB, rfl⟩, fun h => ?_⟩
    have hopen : IsOpenMap (Rhat lam n m)^[w.length] := by
      intro U hU
      induction w.length generalizing U with
      | zero => rwa [iterate_zero, image_id]
      | succ k ih => rw [iterate_succ, image_comp]; exact ih _ (Rhat_isOpenMap hlam (by omega) hm _ hU)
    have h1 : (Rhat lam n m)^[w.length] '' interior (cell lam n m b w) ⊆ (Bas lam n m)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := interior_subset hy
      rw [T.R_BrS D hlam hn hm w hz]; exact hz
    have h2 : x ∈ interior (Bas lam n m)ᶜ := mem_interior.2 ⟨_, h1, hopen _ isOpen_interior, _, h, T.R_BrS D hlam hn hm w hxB⟩
    rw [interior_compl] at h2
    exact h2 (frontier_subset_closure hx)

include hG in
/-- the open cell `S_w = G_w(Ω)` is the interior of `S̄_w` -/
theorem interior_cell (w : List (ZMod (n + m))) : interior (cell lam n m b w) = BrS b w '' (closure (Bas lam n m))ᶜ := by
  obtain ⟨hcl, hop⟩ := T.piece_frontier hlam hn hm hG w
  apply subset_antisymm
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := interior_subset hp
    refine ⟨x, fun h => ?_, rfl⟩
    have h1 : BrS b w x ∈ frontier (cell lam n m b w) := by
      rw [T.frontier_cell D hlam hn hm hG]
      exact ⟨x, by rw [(isOpen_Bas hlam hn hm).frontier_eq]; exact ⟨h, hx⟩, rfl⟩
    exact h1.2 hp
  · exact interior_maximal (image_mono (compl_subset_compl.2 subset_closure)) hop

/-! ### Splitting a cell -/

theorem split_one : (Bas lam n m)ᶜ \ Trap lam n m = ⋃ l, brS b l '' (Bas lam n m)ᶜ := by
  ext x; constructor
  · rintro ⟨h1, h2⟩
    have h3 : Rhat lam n m x ∉ Bas lam n m := fun h => by
      have h4 : x ∈ Bas lam n m ∪ Trap lam n m := preimage_Bas hlam hn hm ▸ h
      exact h4.elim h1 h2
    obtain ⟨j, hj⟩ := T.brS_surj D hlam hn hm (fun h0 => h2 (by rw [h0]; exact mem_connectedComponentIn zero_mem_basin)) h3
    exact mem_iUnion.2 ⟨j, _, h3, hj⟩
  · intro h
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 h
    refine ⟨brS_off T.toBranches hlam hn hm j hy, fun h1 => hy ?_⟩
    have h2 : brS b j y ∈ Rhat lam n m ⁻¹' Bas lam n m := preimage_Bas hlam hn hm ▸ Or.inr h1
    rwa [mem_preimage, R_brS T.toBranches j hy] at h2

omit T D hlam hn hm in
theorem cell_append (w : List (ZMod (n + m))) (l : ZMod (n + m)) : cell lam n m b (w ++ [l]) = BrS b w '' (brS b l '' (Bas lam n m)ᶜ) := by
  rw [cell, image_image]; exact image_congr fun x _ => BrS_append b w [l] x

theorem split_cell (w : List (ZMod (n + m))) : cell lam n m b w \ hole lam n m b w = ⋃ l, cell lam n m b (w ++ [l]) := by
  simp only [cell_append, ← image_iUnion, ← T.split_one D hlam hn hm]
  ext p; constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, fun h1 => h ⟨x, h1, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h1⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, h⟩
    exact h1 (T.BrS_injOn D hlam hn hm w (T.Trap_off D hlam hn hm hy) hx h ▸ hy)

omit D in
theorem meet_one {i j : ZMod (n + m)} (hij : i ≠ j) {x y : Sph} (hx : x ∉ Bas lam n m) (hy : y ∉ Bas lam n m) (h : brS b i x = brS b j y) :
    brS b i x ∈ ((↑) '' Crit lam n m : Set Sph) := by
  have h1 : x = y := by rw [← R_brS T.toBranches i hx, h, R_brS T.toBranches j hy]
  subst h1
  exact ⟨_, T.toBranches.common_crit hlam (by omega) hm (low_KC hx).1 hij (coe_injective h), rfl⟩

/-! ### Symmetry -/

omit D in
/-- a rotation maps `G_w` to another `G_{w'}`, composed with a rotation -/
theorem rot_BrS (w : List (ZMod (n + m))) (i : ℕ) : ∃ (w' : List (ZMod (n + m))) (i' : ℕ), w'.length = w.length ∧
    ∀ x ∉ Bas lam n m, rot (omega (n + m) ^ i) (BrS b w x) = BrS b w' (rot (omega (n + m) ^ i') x) := by
  induction w generalizing i with
  | nil => exact ⟨[], i, rfl, fun x _ => rfl⟩
  | cons j w ih =>
    obtain ⟨w', i', h1, h2⟩ := ih (n * i)
    refine ⟨(j + (i : ZMod (n + m))) :: w', i', by rw [List.length_cons, List.length_cons, h1], fun x hx => ?_⟩
    rw [BrS, BrS, ← h2 x hx]
    generalize hy : BrS b w x = y
    have hyB : y ∉ Bas lam n m := hy ▸ BrS_off T.toBranches hlam hn hm w hx
    clear h1 h2 hy hx x w' i' ih
    have key : ∀ i : ℕ, ∀ z ∈ KC lam n m, omega (n + m) ^ (n * i) * z ∈ KC lam n m ∧
        b (j + (i : ZMod (n + m))) (omega (n + m) ^ (n * i) * z) = omega (n + m) ^ i * b j z := by
      intro i z hz
      have hoff : ∀ i : ℕ, omega (n + m) ^ (n * i) * z ∈ KC lam n m := fun i h => hz (by
        obtain ⟨a1, a2⟩ := omega_facts n m hn (n * i)
        have h3 : rotH _ a1 (z : Sph) ∈ rotH _ a1 '' Bas lam n m := by rw [rotH_Bas hn a1 a2, rotH_apply]; exact h
        exact (rotH _ a1).injective.mem_set_image.1 h3)
      refine ⟨hoff i, ?_⟩
      induction i with
      | zero => simp
      | succ i ih =>
        have h4 := T.rot (j + (i : ZMod (n + m))) _ (hoff i)
        rw [ih, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add] at h4
        rw [← h4]; congr 1
        · push_cast; ring
        · congr 2; ring
    obtain ⟨a1, a2⟩ := low_KC hyB
    obtain ⟨-, a4⟩ := key i _ a1
    rw [brS, rot_coe, ← a4, brS]
    conv_rhs => rw [← a2, rot_coe, low_coe]

theorem symm_cell (w : List (ZMod (n + m))) : ∃ w' : List (ZMod (n + m)), w'.length = w.length ∧
    rotH (omega (n + m)) (omega_ne_zero _) '' cell lam n m b w = cell lam n m b w' ∧
    rotH (omega (n + m)) (omega_ne_zero _) '' hole lam n m b w = hole lam n m b w' := by
  obtain ⟨w', i, h1, h2⟩ := T.rot_BrS hlam hn hm w 1
  obtain ⟨a1, a2⟩ := omega_facts n m hn i
  have key : ∀ X ⊆ (Bas lam n m)ᶜ, rotH _ a1 '' X = X →
      rotH (omega (n + m)) (omega_ne_zero _) '' (BrS b w '' X) = BrS b w' '' X := by
    intro X hX hr
    conv_rhs => rw [← hr]
    rw [image_image, image_image]
    refine image_congr fun x hx => ?_
    have := h2 x (hX hx)
    rw [pow_one] at this
    rw [rotH_apply, rotH_apply, this]
  refine ⟨w', h1, key _ subset_rfl ?_, key _ (T.Trap_off D hlam hn hm) (rotH_Trap hn a1 a2)⟩
  rw [image_compl_eq (rotH _ a1).bijective, rotH_Bas hn a1 a2]

include hS

/-! ### Discs -/

omit [NeZero (n + m)] T in
/-- a homeomorphism of the sphere maps the closed unit disc onto `Ω̄` and the unit circle onto `β` -/
theorem straight : ∃ H : Sph ≃ₜ Sph, H '' ((↑) '' Metric.closedBall (0 : ℂ) 1) = (Bas lam n m)ᶜ ∧
    H '' ((↑) '' Metric.sphere (0 : ℂ) 1) = frontier (Bas lam n m) := by
  let h := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  let f : Circle → Sph := fun z => (gam Φ (h.symm z) : Sph)
  have hf : Continuous f := continuous_coe.comp ((D.gam_cont hlam hn hm).comp h.symm.continuous)
  have hi : Injective f := fun x y hxy => h.symm.injective (D.gam_inj hlam hn hm hS (coe_injective hxy))
  have hr : range f = frontier (Bas lam n m) := by
    rw [← D.range_gam hlam hn hm]; exact h.symm.surjective.range_comp fun t => (gam Φ t : Sph)
  obtain ⟨H, h1, h2⟩ := straighten hS hf hi (isOpen_Bas hlam hn hm) isPreconnected_connectedComponentIn
    ⟨∞, mem_connectedComponentIn infty_mem_basin⟩ hr.symm
  refine ⟨H.symm, ?_, ?_⟩
  · rw [H.symm.image_eq_preimage_symm, H.symm_symm, h2, ← preimage_compl, nbInf, compl_compl]
  · rw [← hr]; ext x; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      let y : Circle := ⟨z, hz⟩
      exact ⟨y, (H.symm_apply_eq.2 (h1 y).symm).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, z.2, rfl⟩, H.symm_apply_eq.2 (h1 z).symm⟩

include hG in
theorem disc_cell (w : List (ZMod (n + m))) : IsDisc (cell lam n m b w) := by
  obtain ⟨H, h1, h2⟩ := straight D hlam hn hm hS
  have hmap : MapsTo (fun z : ℂ => H (z : Sph)) (Metric.closedBall 0 1) (Bas lam n m)ᶜ := fun z hz => h1 ▸ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨fun z => BrS b w (H (z : Sph)), ?_, ?_, ?_, ?_⟩
  · exact (BrS_cont T.toBranches hlam hn hm w).comp (H.continuous.comp continuous_coe).continuousOn hmap
  · intro x hx y hy h
    exact coe_injective (H.injective (T.BrS_injOn D hlam hn hm w (hmap hx) (hmap hy) h))
  · rw [cell, ← h1, image_image, image_image]
  · rw [T.frontier_cell D hlam hn hm hG, ← h2, image_image, image_image]

/-! ### Corners -/

include hG in
/-- the corners of `U_w` are the points of the set `K_w` -/
theorem corner_eq (w : List (ZMod (n + m))) : corner (cell lam n m b) (hole lam n m b) w =
    Subtype.val '' ((T.input D hlam hn hm hS hG).sys hlam hn hm).K w := by
  set I := T.input D hlam hn hm hS hG with hI
  obtain ⟨h1, -, -, h4⟩ := dom_word T.toBranches hlam hn hm hG (D.zero_mem_KC hn) w
  have hT := T.Trap_off D hlam hn hm
  have hβτ := corollary_3_4 I.rays hlam hn hm I.range_γ I.range_δ hG
  have hfr := T.frontier_cell D hlam hn hm hG w
  rw [corner, hfr]
  ext p; constructor
  · rintro ⟨hp, ⟨x, hx, rfl⟩⟩
    have hx' : x ∈ frontier (Trap lam n m) := by
      rw [closure_eq_self_union_frontier] at hp
      rcases hp with ⟨y, hy, h⟩ | hp
      · exfalso
        have := T.BrS_injOn D hlam hn hm w (hT hy) (fB_off hlam hn hm hx) h
        subst this
        exact frontier_component_disjoint (isOpen_basin hlam hn hm) _ hx (connectedComponentIn_subset _ _ hy)
      · rw [hole, h4] at hp
        obtain ⟨y, hy, h⟩ := hp
        rwa [← T.BrS_injOn D hlam hn hm w (T.fT_off D hlam hn hm hy) (fB_off hlam hn hm hx) h]
    have h5 : x ∈ ((↑) '' Crit lam n m : Set Sph) := hβτ ▸ ⟨hx, hx'⟩
    have hxJ : x ∈ Julia lam n m := frontier_Bas_subset hlam hn hm hx
    refine ⟨(I.sys hlam hn hm).G w ⟨x, hxJ⟩, ⟨⟨x, hxJ⟩, ?_, rfl⟩, T.coe_G D hlam hn hm hS hG w _⟩
    rw [I.sys_crit]
    obtain ⟨z, hz, h⟩ := h5
    exact ⟨z, hz, h.symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [I.sys_crit] at hy
    obtain ⟨z, hz, h⟩ := hy
    have h5 : (y : Sph) ∈ frontier (Bas lam n m) ∩ frontier (Trap lam n m) := hβτ ▸ ⟨z, hz, h.symm⟩
    rw [T.coe_G D hlam hn hm hS hG]
    exact ⟨frontier_subset_closure (by rw [hole, h4]; exact ⟨_, h5.2, rfl⟩), ⟨_, h5.1, rfl⟩⟩

end Sectors

end Gasket
