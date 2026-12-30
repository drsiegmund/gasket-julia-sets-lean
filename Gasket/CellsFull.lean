import Gasket.TheoremC
import Gasket.Classification

/-!
# Lemma 4.1, Proposition 4.2, Lemmas 4.5 and 4.6, complete

The statements on the open cells `S_w`, the domains `U_w` and the arcs `a_j`, `e_j` as subsets of the sphere.
-/

namespace Gasket

open Complex Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)]

/-- `Ω = Ĉ \ B̄` -/
def Om (lam : ℂ) (n m : ℕ) : Set Sph := (closure (Bas lam n m))ᶜ

/-- the arc `a_j = γ([θ_j, θ_{j+1}])`, `θ_j = θ₀ + j/N` -/
noncomputable def arcA {N : ℕ} [NeZero N] (γ : UnitAddCircle → ℂ) (θ₀ : ℝ) (j : ZMod N) : Set Sph :=
  (fun s : ℝ => (γ (θ₀ + ang N j + (s : UnitAddCircle)) : Sph)) '' Icc 0 (1 / N)

/-- the arc `e_j = δ([t_{j+1}, t_j])`, `t_j = t₀ - j/N` -/
noncomputable def arcE {N : ℕ} [NeZero N] (δ : UnitAddCircle → ℂ) (t₀ : ℝ) (j : ZMod N) : Set Sph :=
  (fun s : ℝ => (δ (t₀ - ang N j - (s : UnitAddCircle)) : Sph)) '' Icc 0 (1 / N)

namespace Sectors

variable {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))

omit [NeZero (n + m)] in
theorem Om_sub : Om lam n m ⊆ (Bas lam n m)ᶜ := compl_subset_compl.2 subset_closure

include hlam hn hm

omit [NeZero (n + m)] in
theorem compl_Bas_eq : (Bas lam n m)ᶜ = Om lam n m ∪ frontier (Bas lam n m) := by
  ext x
  rw [Om, (isOpen_Bas hlam hn hm).frontier_eq]
  by_cases h : x ∈ closure (Bas lam n m)
  · simp [h]
  · have h' : x ∉ Bas lam n m := fun h' => h (subset_closure h')
    simp [h, h']

omit [NeZero (n + m)] in
/-- Proposition 4.2(a) -/
theorem pre_closure (x : Sph) : Rhat lam n m x ∈ closure (Bas lam n m) ↔ x ∈ closure (Bas lam n m) ∪ closure (Trap lam n m) := by
  have h1 : Rhat lam n m x ∈ Bas lam n m ↔ x ∈ Bas lam n m ∪ Trap lam n m := by rw [← preimage_Bas hlam hn hm]; rfl
  simp only [closure_eq_self_union_frontier, mem_union, h1, preimage_frontier_Bas hlam hn hm x]
  tauto

omit [NeZero (n + m)] in
/-- Lemma 4.5(e): `R^{-k}(β) = β ∪ τ⁰ ∪ ⋯ ∪ τ^{k-1}` on the sphere -/
theorem pre_iter_frontier (k : ℕ) (x : Sph) : (Rhat lam n m)^[k] x ∈ frontier (Bas lam n m) ↔
    x ∈ frontier (Bas lam n m) ∨ ∃ i < k, (Rhat lam n m)^[i] x ∈ frontier (Trap lam n m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', preimage_frontier_Bas hlam hn hm, ih]
    constructor
    · rintro ((h | ⟨i, hi, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
      · exact Or.inr ⟨k, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
        · exact Or.inl (Or.inr ⟨i, h', h⟩)
        · exact Or.inr h

include T D

/-- `R^{|w|}` is injective on the closed cell -/
theorem iter_injOn (w : List (ZMod (n + m))) : InjOn (Rhat lam n m)^[w.length] (cell lam n m b w) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  rw [T.R_BrS D hlam hn hm w hx, T.R_BrS D hlam hn hm w hy] at h
  rw [h]

theorem iter_image (w : List (ZMod (n + m))) {Y : Set Sph} (hY : Y ⊆ (Bas lam n m)ᶜ) :
    (Rhat lam n m)^[w.length] '' (BrS b w '' Y) = Y := by
  rw [image_image]
  exact (image_congr fun x hx => T.R_BrS D hlam hn hm w (hY hx)).trans (image_id' _)

/-- Lemma 4.5(b), the formula for preimages -/
theorem pre_iter_eq (k : ℕ) {Y : Set Sph} (hY : Y ⊆ (Bas lam n m)ᶜ) :
    (Rhat lam n m)^[k] ⁻¹' Y = ⋃ w ∈ {w : List (ZMod (n + m)) | w.length = k}, BrS b w '' Y := by
  ext x
  simp only [mem_iUnion₂]
  constructor
  · intro hx
    have hinv : ∀ j, ∀ y ∈ Bas lam n m, (Rhat lam n m)^[j] y ∈ Bas lam n m := by
      intro j y hy
      induction j with
      | zero => exact hy
      | succ j ih =>
        rw [iterate_succ_apply']
        have : (Rhat lam n m)^[j] y ∈ Rhat lam n m ⁻¹' Bas lam n m := preimage_Bas hlam hn hm ▸ Or.inl ih
        exact this
    obtain ⟨w, hw, h⟩ := T.BrS_surj D hlam hn hm k (x := x) fun i hi h => hY hx (by
      have := hinv (k - i) _ h
      rwa [← iterate_add_apply, Nat.sub_add_cancel hi] at this)
    exact ⟨w, hw, _, hx, h⟩
  · rintro ⟨w, rfl, y, hy, rfl⟩
    rw [mem_preimage, T.R_BrS D hlam hn hm w (hY hy)]; exact hy

/-- the closure of `U_w` is `G_w(T̄)` -/
theorem closure_hole (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (w : List (ZMod (n + m))) :
    closure (hole lam n m b w) = BrS b w '' closure (Trap lam n m) := by
  obtain ⟨-, -, -, h4⟩ := dom_word T.toBranches hlam hn hm hG (D.zero_mem_KC hn) w
  rw [closure_eq_self_union_frontier, closure_eq_self_union_frontier (Trap lam n m), image_union, hole, h4]

theorem closure_trap_off : closure (Trap lam n m) ⊆ (Bas lam n m)ᶜ := fun _ hx => trap_off T.toBranches hlam hn hm hx (D.zero_mem_KC hn)

/-- `g_l(Ω) ⊆ Ω \ T̄` -/
theorem brS_Om (l : ZMod (n + m)) : brS b l '' Om lam n m ⊆ Om lam n m \ closure (Trap lam n m) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : Rhat lam n m (brS b l x) ∉ closure (Bas lam n m) := by rw [R_brS T.toBranches l (Om_sub hx)]; exact hx
  rw [pre_closure hlam hn hm, mem_union, not_or] at h1
  exact h1

omit D in
/-- `ρ ∘ g_j = g_{j+1} ∘ ρ^n` -/
theorem rot_brS (j : ZMod (n + m)) {x : Sph} (hx : x ∉ Bas lam n m) :
    rot (omega (n + m)) (brS b j x) = brS b (j + 1) (rot (omega (n + m) ^ n) x) := by
  obtain ⟨a1, a2⟩ := low_KC hx
  rw [brS, rot_coe, ← T.rot j _ a1, brS]
  conv_rhs => rw [← a2, rot_coe, low_coe]

omit D in
/-- Proposition 4.2(c): `ρ(S̄_j) = S̄_{j+1}` -/
theorem rot_cell (j : ZMod (n + m)) :
    rotH (omega (n + m)) (omega_ne_zero _) '' cell lam n m b [j] = cell lam n m b [j + 1] := by
  obtain ⟨a1, a2⟩ := omega_facts n m hn n
  have h : rotH _ a1 '' (Bas lam n m)ᶜ = (Bas lam n m)ᶜ := by rw [image_compl_eq (rotH _ a1).bijective, rotH_Bas hn a1 a2]
  change _ '' (brS b j '' _) = brS b (j + 1) '' _
  conv_rhs => rw [← h]
  rw [image_image, image_image]
  exact image_congr fun x hx => by rw [rotH_apply, rotH_apply, T.rot_brS hlam hn hm j hx]

/-- `g_j` is holomorphic on `Ω` -/
theorem branch_diff (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (j : ZMod (n + m)) :
    DifferentiableOn ℂ (b j) {z : ℂ | (z : Sph) ∈ Om lam n m} := by
  intro y hy
  have hop : IsOpen {z : ℂ | (z : Sph) ∈ Om lam n m} := isClosed_closure.isOpen_compl.preimage continuous_coe
  have hK : {z : ℂ | (z : Sph) ∈ Om lam n m} ⊆ KC lam n m := fun z hz => Om_sub hz
  have h0 := T.ne j y (hK hy)
  have hd := hasDerivAt_R (lam := lam) (n := n) (m := m) h0
  have hne : (n * b j y ^ (n - 1) - m * lam * b j y ^ (-(m : ℤ) - 1) : ℂ) ≠ 0 := by
    rw [← hd.deriv]
    intro h
    have h1 := hG _ ((deriv_eq_zero_iff (show 1 ≤ n by omega) h0).1 h)
    have h2 := (preimage_frontier_Bas hlam hn hm _).2 (Or.inl h1)
    rw [Rhat_coe h0, T.R_b j y (hK hy)] at h2
    exact hy (frontier_subset_closure h2)
  exact (HasDerivAt.of_local_left_inverse ((T.cont j).continuousAt (mem_of_superset (hop.mem_nhds hy) hK)) hd hne
    (mem_of_superset (hop.mem_nhds hy) fun z hz => T.R_b j z (hK hz))).differentiableAt.differentiableWithinAt

/-- `G_w` is holomorphic on `Ω` -/
theorem BrS_diff (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (w : List (ZMod (n + m))) :
    DifferentiableOn ℂ (fun z : ℂ => low (BrS b w z)) {z : ℂ | (z : Sph) ∈ Om lam n m} := by
  induction w with
  | nil => exact differentiableOn_id
  | cons j w ih =>
    refine (T.branch_diff D hlam hn hm hG j).comp ih fun z hz => ?_
    have h1 : ∀ w : List (ZMod (n + m)), BrS b w z ∈ Om lam n m := by
      intro w
      induction w with
      | nil => exact hz
      | cons j w ih => exact (T.brS_Om D hlam hn hm j ⟨_, ih, rfl⟩).1
    change ((low (BrS b w z) : ℂ) : Sph) ∈ Om lam n m
    rw [(low_KC (Om_sub (h1 w))).2]; exact h1 w

include hS hG

/-- the closed cell is the closure of the open one -/
theorem closure_cell (w : List (ZMod (n + m))) : closure (interior (cell lam n m b w)) = cell lam n m b w := by
  obtain ⟨hcl, -⟩ := T.piece_frontier hlam hn hm hG w
  refine subset_antisymm (closure_minimal interior_subset hcl) ?_
  have h1 := closure_Omega D hlam hn hm hS
  rw [T.interior_cell D hlam hn hm hG, cell, ← h1]
  exact ContinuousOn.image_closure (h1 ▸ BrS_cont T.toBranches hlam hn hm w)

theorem frontier_open_cell (w : List (ZMod (n + m))) :
    frontier (interior (cell lam n m b w)) = BrS b w '' frontier (Bas lam n m) := by
  rw [← T.frontier_cell D hlam hn hm hG, frontier, T.closure_cell D hlam hn hm hS hG, interior_interior, frontier,
    (show IsClosed (cell lam n m b w) from (T.piece_frontier hlam hn hm hG w).1).closure_eq]

/-- the open cells are Jordan domains -/
theorem jordan_cell (w : List (ZMod (n + m))) : IsJordanDomain (interior (cell lam n m b w)) := by
  have hsub : Om lam n m ⊆ (Bas lam n m)ᶜ := Om_sub
  refine ⟨isOpen_interior, ⟨?_, ?_⟩, fun θ => BrS b w (gam Φ θ), ?_, ?_, ?_⟩
  · have h := (T.disc_cell D hlam hn hm hS hG w)
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have h1 := T.closure_cell D hlam hn hm hS hG w
    rw [h0, closure_empty] at h1
    obtain ⟨e, -, -, he, -⟩ := h
    have : e 0 ∈ cell lam n m b w := he ▸ ⟨0, by simp, rfl⟩
    rw [← h1] at this; exact this
  · rw [T.interior_cell D hlam hn hm hG]
    exact (Omega_conn D hlam hn hm hS).image _ ((BrS_cont T.toBranches hlam hn hm w).mono hsub)
  · exact (BrS_cont T.toBranches hlam hn hm w).comp_continuous (continuous_coe.comp (D.gam_cont hlam hn hm)) fun θ => D.gam_K hlam hn hm θ
  · intro x y h
    exact D.gam_inj hlam hn hm hS (coe_injective (T.BrS_injOn D hlam hn hm w (D.gam_K hlam hn hm x) (D.gam_K hlam hn hm y) h))
  · rw [T.frontier_open_cell D hlam hn hm hS hG, ← D.range_gam hlam hn hm, ← range_comp]; rfl

/-- Proposition 4.2(c): `S̄_j ∩ β = a_j` -/
theorem cell_beta (j : ZMod (n + m)) : cell lam n m b [j] ∩ frontier (Bas lam n m) = arcA (gam Φ) θ₀ j := by
  refine Eq.trans ?_ ((T.input D hlam hn hm hS hG).arc_β j)
  ext p; constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    refine ⟨⟨x, ?_, rfl⟩, h⟩
    have h1 := (preimage_frontier_Bas hlam hn hm _).2 (Or.inl h)
    change Rhat lam n m (brS b j x) ∈ _ at h1
    rw [R_brS T.toBranches j hx] at h1
    exact frontier_Bas_subset hlam hn hm h1
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨⟨x, fun h' => (basin_J (connectedComponentIn_subset _ _ h') hlam hn hm) hx, rfl⟩, h⟩

/-- Proposition 4.2(c): `S̄_j ∩ τ = e_j` -/
theorem cell_tau (j : ZMod (n + m)) :
    cell lam n m b [j] ∩ frontier (Trap lam n m) = arcE (T.input D hlam hn hm hS hG).δ (T.input D hlam hn hm hS hG).t₀ j := by
  refine Eq.trans ?_ ((T.input D hlam hn hm hS hG).arc_τ j)
  ext p; constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    refine ⟨⟨x, ?_, rfl⟩, h⟩
    have h1 := (preimage_frontier_Bas hlam hn hm _).2 (Or.inr h)
    change Rhat lam n m (brS b j x) ∈ _ at h1
    rw [R_brS T.toBranches j hx] at h1
    exact frontier_Bas_subset hlam hn hm h1
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨⟨x, fun h' => (basin_J (connectedComponentIn_subset _ _ h') hlam hn hm) hx, rfl⟩, h⟩

/-- Proposition 4.2(c): `∂S_j = a_j ∪ e_j` -/
theorem image_beta (j : ZMod (n + m)) : brS b j '' frontier (Bas lam n m) =
    arcA (gam Φ) θ₀ j ∪ arcE (T.input D hlam hn hm hS hG).δ (T.input D hlam hn hm hS hG).t₀ j := by
  rw [← T.cell_beta D hlam hn hm hS hG, ← T.cell_tau D hlam hn hm hS hG, ← inter_union_distrib_left]
  ext p; constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := fB_off hlam hn hm hx
    refine ⟨⟨x, hx', rfl⟩, (preimage_frontier_Bas hlam hn hm _).1 ?_⟩
    rw [R_brS T.toBranches j hx']; exact hx
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    have h1 := (preimage_frontier_Bas hlam hn hm _).2 h
    change Rhat lam n m (brS b j x) ∈ _ at h1
    rw [R_brS T.toBranches j hx] at h1
    exact ⟨x, h1, rfl⟩

/-- Proposition 4.2(d) -/
theorem cell_inter {i j : ZMod (n + m)} (hij : i ≠ j) : cell lam n m b [i] ∩ cell lam n m b [j] =
    {(gam Φ (θ₀ + ang (n + m) i) : Sph), (gam Φ (θ₀ + ang (n + m) (i + 1)) : Sph)} ∩
    {(gam Φ (θ₀ + ang (n + m) j) : Sph), (gam Φ (θ₀ + ang (n + m) (j + 1)) : Sph)} := by
  set I := T.input D hlam hn hm hS hG
  set A := I.toAngleData hlam hn hm
  have hA := A.inter i j hij
  have hval : ∀ k, range (A.g k) = {x : Julia lam n m | (x : Sph) ∈ cell lam n m b [k]} := by
    intro k; ext x; constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, fun h' => (basin_J (connectedComponentIn_subset _ _ h') hlam hn hm) y.2, rfl⟩
    · rintro ⟨y, hy, h⟩
      have h1 : Rhat lam n m x = y := by rw [← h]; exact R_brS T.toBranches k hy
      exact ⟨A.R x, Subtype.ext (by change brS b k (Rhat lam n m x) = x; rw [h1]; exact h)⟩
  have key : Subtype.val '' (range (A.g i) ∩ range (A.g j)) = cell lam n m b [i] ∩ cell lam n m b [j] := by
    rw [hval, hval]
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
      obtain ⟨c, hc, h4⟩ := T.meet_one hlam hn hm hij hx hy h.symm
      have hJ : brS b i x ∈ Julia lam n m := h4 ▸ frontier_Bas_subset hlam hn hm (hG c hc)
      exact ⟨⟨_, hJ⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩, rfl⟩
  rw [← key, hA, image_inter Subtype.val_injective, image_pair, image_pair]; rfl

/-- **Lemma 4.1** for `a_j` -/
theorem R_arcA (j : ZMod (n + m)) : Rhat lam n m '' arcA (gam Φ) θ₀ j =
    (fun s : ℝ => (gam Φ (n • ((θ₀ : UnitAddCircle) + ang (n + m) j) + (s : UnitAddCircle)) : Sph)) '' Icc 0 (n / (n + m : ℕ)) := by
  have hN : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have key : ∀ s : ℝ, Rhat lam n m (gam Φ ((θ₀ : UnitAddCircle) + ang (n + m) j + (s : UnitAddCircle)) : Sph) =
      (gam Φ (n • ((θ₀ : UnitAddCircle) + ang (n + m) j) + ((n * s : ℝ) : UnitAddCircle)) : Sph) := fun s => by
    have I := (T.rays D hlam hn hm hS)
    rw [Rhat_coe (I.ne_γ _), I.R_γ, nsmul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [arcA, image_image]
  ext p; constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨n * s, ⟨mul_nonneg hnr.le hs.1, ?_⟩, (key s).symm⟩
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hs.2 hnr.le
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / n, ⟨div_nonneg hs.1 hnr.le, ?_⟩, ?_⟩
    · rw [div_le_div_iff₀ hnr hN]; have := (le_div_iff₀ hN).1 hs.2; linarith
    · simp only [key]; rw [mul_div_cancel₀ _ hnr.ne']

/-- **Lemma 4.1** for `e_j`: the image is the complementary arc, which begins at `v_{j+1} = γ(nθ_j + n/N)` -/
theorem R_arcE (j : ZMod (n + m)) :
    Rhat lam n m '' arcE (T.input D hlam hn hm hS hG).δ (T.input D hlam hn hm hS hG).t₀ j =
    (fun s : ℝ => (gam Φ (n • ((θ₀ : UnitAddCircle) + ang (n + m) (j + 1)) + (s : UnitAddCircle)) : Sph)) '' Icc 0 (m / (n + m : ℕ)) := by
  set I := T.input D hlam hn hm hS hG
  set A := I.toAngleData hlam hn hm
  have hN : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ s : ℝ, Rhat lam n m (I.δ ((I.t₀ : UnitAddCircle) - ang (n + m) j - (s : UnitAddCircle)) : Sph) =
      (gam Φ (n • ((θ₀ : UnitAddCircle) + ang (n + m) (j + 1)) + ((m / (n + m : ℕ) - m * s : ℝ) : UnitAddCircle)) : Sph) := fun s => by
    have h1 := congrArg Subtype.val (A.R_arc_τ j s)
    refine h1.trans ?_
    change (gam Φ _ : Sph) = _
    congr 2
    have h2 : (n • ((θ₀ : UnitAddCircle) + ang (n + m) (j + 1)) : UnitAddCircle) = ((n * A.th j + n / (n + m : ℕ) : ℝ) : UnitAddCircle) := by
      rw [ang_add, ← add_assoc, nsmul_add, ang_one', AddCircle.coe_add, ← AddCircle.coe_nsmul]
      congr 1
      · have := A.th_coe j
        change _ = (θ₀ : UnitAddCircle) + _ at this
        rw [← this, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      · rw [nsmul_eq_mul, mul_one_div]
    rw [h2, ← AddCircle.coe_add, coe_eq_iff]
    refine ⟨-1, ?_⟩
    have h3 : (n : ℝ) / (n + m : ℕ) + m / (n + m : ℕ) = 1 := by rw [← add_div, div_eq_one_iff_eq hN.ne']; push_cast; ring
    push_cast at h3 ⊢; linarith
  rw [arcE, image_image]
  ext p; constructor
  · rintro ⟨s, hs, rfl⟩
    have h1 := (le_div_iff₀ hN).1 hs.2
    refine ⟨m / (n + m : ℕ) - m * s, ⟨?_, ?_⟩, (key s).symm⟩
    · rw [sub_nonneg, le_div_iff₀ hN]; nlinarith
    · linarith [mul_nonneg hmr.le hs.1]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨1 / (n + m : ℕ) - s / m, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_nonneg, div_le_div_iff₀ hmr hN]; have := (le_div_iff₀ hN).1 hs.2; linarith
    · linarith [div_nonneg hs.1 hmr.le]
    · simp only [key]; congr 4; field_simp; ring

/-- **Lemma 4.6** -/
theorem same_level_closure {w w' : List (ZMod (n + m))} (hl : w.length = w'.length) (hne : w ≠ w') :
    closure (hole lam n m b w) ∩ closure (hole lam n m b w') = ∅ := by
  have C := T.components D hlam hn hm hS hG
  set S := (T.input D hlam hn hm hS hG).sys hlam hn hm
  have hne' : (some w : Comp (n + m)) ≠ some w' := fun h => hne (Option.some.inj h)
  have hd : Disjoint (dom lam n m b (some w)) (dom lam n m b (some w')) :=
    Set.disjoint_left.2 fun x h1 h2 => hne' (C.inj ((C.comp _ x h1).symm.trans (C.comp _ x h2)))
  change closure (dom lam n m b (some w)) ∩ closure (dom lam n m b (some w')) = ∅
  rw [closure_inter_closure (C.open' _) (C.open' _) hd, C.fr_inter, S.contacts_equal hne' (by simp [dep, hl]), image_empty]

/-- Lemma 4.5(c) -/
theorem corners_cell (w : List (ZMod (n + m))) :
    closure (hole lam n m b w) ∩ frontier (interior (cell lam n m b w)) = BrS b w '' ((↑) '' Crit lam n m) ∧
    frontier (hole lam n m b w) ∩ {x | (Rhat lam n m)^[w.length] x ∈ ((↑) '' Crit lam n m : Set Sph)} = BrS b w '' ((↑) '' Crit lam n m) ∧
    (BrS b w '' ((↑) '' Crit lam n m : Set Sph)).ncard = n + m := by
  set I := T.input D hlam hn hm hS hG with hI
  have hβτ := corollary_3_4 I.rays hlam hn hm I.range_γ I.range_δ hG
  have hinj := T.BrS_injOn D hlam hn hm w
  have hT := T.closure_trap_off D hlam hn hm
  have hβ := fB_off (lam := lam) hlam hn hm
  have hcr : ((↑) '' Crit lam n m : Set Sph) ⊆ (Bas lam n m)ᶜ := by rw [← hβτ]; exact inter_subset_left.trans hβ
  obtain ⟨-, -, -, h4⟩ := dom_word T.toBranches hlam hn hm hG (D.zero_mem_KC hn) w
  have hclT : closure (Trap lam n m) ∩ frontier (Bas lam n m) = ((↑) '' Crit lam n m : Set Sph) := by
    rw [← hβτ, closure_eq_self_union_frontier, union_inter_distrib_right, inter_comm (frontier (Bas lam n m))]
    refine union_eq_right.2 ?_
    rintro x ⟨h1, h2⟩
    exact absurd (connectedComponentIn_subset _ _ h1) (fun h => (basin_J h hlam hn hm) (frontier_Bas_subset hlam hn hm h2))
  refine ⟨?_, ?_, ?_⟩
  · rw [T.closure_hole D hlam hn hm hG, T.frontier_open_cell D hlam hn hm hS hG, ← hinj.image_inter hT hβ, hclT]
  · rw [hole, h4]
    ext p; constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      refine ⟨x, ?_, rfl⟩
      rwa [mem_ofPred_eq, T.R_BrS D hlam hn hm w (hT (frontier_subset_closure hx))] at h
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, (hβτ ▸ hx : x ∈ frontier (Bas lam n m) ∩ _).2, rfl⟩, ?_⟩
      rw [mem_ofPred_eq, T.R_BrS D hlam hn hm w (hcr hx)]; exact hx
  · rw [ncard_image_of_injOn (hinj.mono hcr), ← hclT]
    have h5 := (I.sys hlam hn hm).ncard_crit
    rw [hclT, ← h5]
    have : ((↑) '' Crit lam n m : Set Sph) = Subtype.val '' range (I.sys hlam hn hm).c := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, frontier_Bas_subset hlam hn hm (hG z hz)⟩, (I.sys_crit hlam hn hm _).2 ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, h⟩ := (I.sys_crit hlam hn hm _).1 hx
        exact ⟨z, hz, h.symm⟩
    rw [this, ncard_image_of_injective _ Subtype.val_injective]

end Sectors

/-! ### The statements -/

/-- Lemma 4.1, Proposition 4.2, Lemmas 4.5 and 4.6 for `R_{λ,n,m}`. Here `γ`, `δ` are the parametrisations of `β = ∂B` and `τ = ∂T`, `θ₀` and `t₀` the angles
of `c_0`, and `G w` is the map `G_w` on `Ω̄ = Ĉ \ B`; the open cells are `S_w = G_w(Ω)`, the domains `U_w = G_w(T)`, the corner sets `K_w = G_w(Crit)`. -/
structure SectionFour (lam : ℂ) (n m : ℕ) [NeZero (n + m)] (γ δ : UnitAddCircle → ℂ) (θ₀ t₀ : ℝ)
    (G : List (ZMod (n + m)) → Sph → Sph) : Prop where
  /-- the parametrisations -/
  γ_cont : Continuous γ
  γ_inj : Injective γ
  γ_range : range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m)
  δ_cont : Continuous δ
  δ_inj : Injective δ
  δ_range : range (fun t => (δ t : Sph)) = frontier (Trap lam n m)
  /-- the equations of Lemma 2.4 -/
  R_γ : ∀ θ, R lam n m (γ θ) = γ (n • θ)
  R_δ : ∀ t, R lam n m (δ t) = γ (m • t)
  rot_γ : ∀ θ, γ (θ + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) * γ θ
  rot_δ : ∀ t, δ (t - ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) * δ t
  corner_eq : ∀ j : ZMod (n + m), γ ((θ₀ : UnitAddCircle) + ang (n + m) j) = δ ((t₀ : UnitAddCircle) - ang (n + m) j)
  crit_eq : range (fun j : ZMod (n + m) => γ ((θ₀ : UnitAddCircle) + ang (n + m) j)) = Crit lam n m
  closure_Om : closure (Om lam n m) = (Bas lam n m)ᶜ
  /-- **Lemma 4.1**: `R` maps `a_j` onto the arc of length `n/N` which begins at `v_j`, `e_j` onto the arc of length `m/N` which begins at `v_{j+1}`,
  and `a_j ∪ e_j` bijectively onto `β` -/
  arc_a : ∀ j : ZMod (n + m), Rhat lam n m '' arcA γ θ₀ j = (fun s : ℝ => (γ (n • ((θ₀ : UnitAddCircle) + ang (n + m) j) + (s : UnitAddCircle)) : Sph)) '' Icc 0 (n / (n + m : ℕ))
  arc_e : ∀ j : ZMod (n + m), Rhat lam n m '' arcE δ t₀ j = (fun s : ℝ => (γ (n • ((θ₀ : UnitAddCircle) + ang (n + m) (j + 1)) + (s : UnitAddCircle)) : Sph)) '' Icc 0 (m / (n + m : ℕ))
  arc_bij : ∀ j : ZMod (n + m), BijOn (Rhat lam n m) (arcA γ θ₀ j ∪ arcE δ t₀ j) (frontier (Bas lam n m))
  /-- **Proposition 4.2(a)** -/
  pre_closure : Rhat lam n m ⁻¹' closure (Bas lam n m) = closure (Bas lam n m) ∪ closure (Trap lam n m)
  pre_Om : Rhat lam n m ⁻¹' Om lam n m = Om lam n m \ closure (Trap lam n m)
  /-- **Proposition 4.2(c)** -/
  sector_frontier : ∀ j : ZMod (n + m), frontier (G [j] '' Om lam n m) = arcA γ θ₀ j ∪ arcE δ t₀ j
  sector_beta : ∀ j : ZMod (n + m), closure (G [j] '' Om lam n m) ∩ frontier (Bas lam n m) = arcA γ θ₀ j
  sector_tau : ∀ j : ZMod (n + m), closure (G [j] '' Om lam n m) ∩ frontier (Trap lam n m) = arcE δ t₀ j
  sector_rot : ∀ j : ZMod (n + m), rotH (omega (n + m)) (omega_ne_zero _) '' (G [j] '' Om lam n m) = G [j + 1] '' Om lam n m
  /-- **Proposition 4.2(d)** -/
  sector_inter : ∀ i j : ZMod (n + m), i ≠ j → closure (G [i] '' Om lam n m) ∩ closure (G [j] '' Om lam n m) =
    {(γ ((θ₀ : UnitAddCircle) + ang (n + m) i) : Sph), (γ (θ₀ + ang (n + m) (i + 1)) : Sph)} ∩ {(γ (θ₀ + ang (n + m) j) : Sph), (γ (θ₀ + ang (n + m) (j + 1)) : Sph)}
  sector_cover : closure (Om lam n m) \ Trap lam n m = ⋃ j, closure (G [j] '' Om lam n m)
  /-- the maps `G_w` are the compositions of the branches -/
  G_nil : ∀ x, G [] x = x
  G_append : ∀ (u v : List (ZMod (n + m))) (x : Sph), G (u ++ v) x = G u (G v x)
  /-- **Lemma 4.5(a)**, for words of length one **Proposition 4.2(b)** -/
  cell_cont : ∀ w : List (ZMod (n + m)), ContinuousOn (G w) (closure (Om lam n m))
  cell_inv : ∀ w : List (ZMod (n + m)), ∀ x ∈ closure (Om lam n m), (Rhat lam n m)^[w.length] (G w x) = x
  cell_closure : ∀ w : List (ZMod (n + m)), G w '' closure (Om lam n m) = closure (G w '' Om lam n m)
  cell_inj : ∀ w : List (ZMod (n + m)), InjOn (Rhat lam n m)^[w.length] (closure (G w '' Om lam n m))
  cell_holo : ∀ w : List (ZMod (n + m)), DifferentiableOn ℂ (fun z : ℂ => low (G w z)) {z : ℂ | (z : Sph) ∈ Om lam n m}
  cell_jordan : ∀ w : List (ZMod (n + m)), IsJordanDomain (G w '' Om lam n m)
  hole_jordan : ∀ w : List (ZMod (n + m)), IsJordanDomain (G w '' Trap lam n m)
  cell_frontier : ∀ w : List (ZMod (n + m)), frontier (G w '' Om lam n m) = G w '' frontier (Bas lam n m)
  hole_frontier : ∀ w : List (ZMod (n + m)), frontier (G w '' Trap lam n m) = G w '' frontier (Trap lam n m)
  /-- **Lemma 4.5(b)**, for `k = 1` **Proposition 4.2(b)**: the `S_w`, `|w| = k`, are the components of `R^{-k}(Ω)` and pairwise disjoint -/
  cells : ∀ k V, (∃ x ∈ (Rhat lam n m)^[k] ⁻¹' Om lam n m, V = connectedComponentIn ((Rhat lam n m)^[k] ⁻¹' Om lam n m) x) ↔
    ∃ w : List (ZMod (n + m)), w.length = k ∧ V = G w '' Om lam n m
  cells_disj : ∀ w w' : List (ZMod (n + m)), w.length = w'.length → w ≠ w' → Disjoint (G w '' Om lam n m) (G w' '' Om lam n m)
  preimage : ∀ k, ∀ Y ⊆ closure (Om lam n m), (Rhat lam n m)^[k] ⁻¹' Y = ⋃ w ∈ {w : List (ZMod (n + m)) | w.length = k}, G w '' Y
  /-- **Lemma 4.5(c)** -/
  corners : ∀ w : List (ZMod (n + m)), closure (G w '' Trap lam n m) ∩ frontier (G w '' Om lam n m) = G w '' ((↑) '' Crit lam n m)
  corners' : ∀ w : List (ZMod (n + m)), frontier (G w '' Trap lam n m) ∩ {x | (Rhat lam n m)^[w.length] x ∈ ((↑) '' Crit lam n m : Set Sph)} = G w '' ((↑) '' Crit lam n m)
  corners_card : ∀ w : List (ZMod (n + m)), (G w '' ((↑) '' Crit lam n m)).ncard = n + m
  /-- **Lemma 4.5(d)** -/
  child_sub : ∀ (w : List (ZMod (n + m))) (l : ZMod (n + m)), G (w ++ [l]) '' Om lam n m ⊆ G w '' Om lam n m \ closure (G w '' Trap lam n m)
  child_frontier : ∀ (w : List (ZMod (n + m))) (l : ZMod (n + m)), frontier (G (w ++ [l]) '' Om lam n m) = G w '' arcA γ θ₀ l ∪ G w '' arcE δ t₀ l
  child_alpha : ∀ (w : List (ZMod (n + m))) (l : ZMod (n + m)), G w '' arcA γ θ₀ l ⊆ frontier (G w '' Om lam n m)
  child_eps : ∀ (w : List (ZMod (n + m))) (l : ZMod (n + m)), G w '' arcE δ t₀ l ⊆ frontier (G w '' Trap lam n m)
  child_cover : ∀ w : List (ZMod (n + m)), closure (G w '' Om lam n m) \ G w '' Trap lam n m = ⋃ l, closure (G (w ++ [l]) '' Om lam n m)
  /-- **Lemma 4.5(e)** -/
  level_sub : ∀ w : List (ZMod (n + m)), frontier (G w '' Om lam n m) ⊆ {x | (Rhat lam n m)^[w.length] x ∈ frontier (Bas lam n m)}
  level_eq : ∀ k x, (Rhat lam n m)^[k] x ∈ frontier (Bas lam n m) ↔
    x ∈ frontier (Bas lam n m) ∨ ∃ i < k, (Rhat lam n m)^[i] x ∈ frontier (Trap lam n m)
  level_tau : ∀ w : List (ZMod (n + m)), frontier (G w '' Om lam n m) ∩ {x | (Rhat lam n m)^[w.length] x ∈ frontier (Trap lam n m)} ⊆
    {x | (Rhat lam n m)^[w.length] x ∈ ((↑) '' Crit lam n m : Set Sph)}
  /-- **Lemma 4.6** -/
  same_level : ∀ w w' : List (ZMod (n + m)), w.length = w'.length → w ≠ w' → closure (G w '' Trap lam n m) ∩ closure (G w' '' Trap lam n m) = ∅

namespace SectionFour

variable {γ δ : UnitAddCircle → ℂ} {θ₀ t₀ : ℝ} {G : List (ZMod (n + m)) → Sph → Sph}

theorem trap_sub (S : SectionFour lam n m γ δ θ₀ t₀ G) : Trap lam n m ⊆ closure (Om lam n m) := by
  rw [S.closure_Om]
  intro x hx hxB
  have e : Bas lam n m = Trap lam n m := (connectedComponentIn_eq hxB).trans (connectedComponentIn_eq hx).symm
  have himg : ∀ Y : Set Sph, G [] '' Y = Y := fun Y => by rw [image_congr fun x _ => S.G_nil x, image_id']
  have h1 := S.corners []
  have h2 := S.cell_frontier []
  rw [himg, himg] at h1 h2
  rw [h2, ← e, himg, inter_eq_right.2 frontier_subset_closure] at h1
  have h3 := S.corners_card []
  rw [himg, ← h1, ← S.γ_range] at h3
  have : Infinite UnitAddCircle := (AddCircle.equivIco (1 : ℝ) 0).infinite_iff.2 (Ico_infinite (by norm_num)).to_subtype
  have h4 : (range fun θ => (γ θ : Sph)).Infinite := infinite_range_of_injective (coe_injective.comp S.γ_inj)
  rw [h4.ncard] at h3
  exact NeZero.ne (n + m) h3.symm

/-- **Lemma 4.5(b)**, first statement: `R^{-k}(T)` is the disjoint union of the sets `U_w = G_w(T)` with `|w| = k`. -/
theorem holes_union (S : SectionFour lam n m γ δ θ₀ t₀ G) (k : ℕ) :
    (Rhat lam n m)^[k] ⁻¹' Trap lam n m = ⋃ w ∈ {w : List (ZMod (n + m)) | w.length = k}, G w '' Trap lam n m ∧
    ∀ w w' : List (ZMod (n + m)), w.length = k → w'.length = k → w ≠ w' → Disjoint (G w '' Trap lam n m) (G w' '' Trap lam n m) := by
  refine ⟨S.preimage k _ S.trap_sub, fun w w' h h' hne => ?_⟩
  have h1 := S.same_level w w' (h.trans h'.symm) hne
  exact (Set.disjoint_iff_inter_eq_empty.2 h1).mono subset_closure subset_closure

/-- **Lemma 4.5(b)**, second statement: the sets `S_w = G_w(Ω)` with `|w| = k` are the components of `R^{-k}(Ω)`, and different words give different components. -/
theorem cells_components (S : SectionFour lam n m γ δ θ₀ t₀ G) (k : ℕ) :
    {V | ∃ x ∈ (Rhat lam n m)^[k] ⁻¹' Om lam n m, V = connectedComponentIn ((Rhat lam n m)^[k] ⁻¹' Om lam n m) x} =
      (fun w => G w '' Om lam n m) '' {w : List (ZMod (n + m)) | w.length = k} ∧
    ∀ w w' : List (ZMod (n + m)), w.length = k → w'.length = k → w ≠ w' → Disjoint (G w '' Om lam n m) (G w' '' Om lam n m) := by
  refine ⟨?_, fun w w' h h' => S.cells_disj w w' (h.trans h'.symm)⟩
  ext V
  refine (S.cells k V).trans ⟨?_, ?_⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨w, h, rfl⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨w, h, rfl⟩

end SectionFour

namespace Sectors

variable {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
include T D hlam hn hm hS hG

theorem sectionFour : SectionFour lam n m (gam Φ) (T.input D hlam hn hm hS hG).δ θ₀ (T.input D hlam hn hm hS hG).t₀ (BrS b) := by
  set I := T.input D hlam hn hm hS hG with hI
  set A := I.toAngleData hlam hn hm
  have C := T.components D hlam hn hm hS hG
  have hcO : closure (Om lam n m) = (Bas lam n m)ᶜ := closure_Omega D hlam hn hm hS
  have hint : ∀ w, BrS b w '' Om lam n m = interior (cell lam n m b w) := fun w => (T.interior_cell D hlam hn hm hG w).symm
  have hcl : ∀ w, closure (BrS b w '' Om lam n m) = cell lam n m b w := fun w => by rw [hint, T.closure_cell D hlam hn hm hS hG]
  have hfr : ∀ w, frontier (BrS b w '' Om lam n m) = BrS b w '' frontier (Bas lam n m) := fun w => by
    rw [hint, T.frontier_open_cell D hlam hn hm hS hG]
  have hholefr : ∀ w, frontier (hole lam n m b w) = BrS b w '' frontier (Trap lam n m) := fun w =>
    (dom_word T.toBranches hlam hn hm hG (D.zero_mem_KC hn) w).2.2.2
  have hβτ := corollary_3_4 I.rays hlam hn hm I.range_γ I.range_δ hG
  have hβ := fB_off (lam := lam) hlam hn hm
  have him := T.image_beta D hlam hn hm hS hG
  have hA := T.cell_beta D hlam hn hm hS hG
  have hE := T.cell_tau D hlam hn hm hS hG
  refine
    { γ_cont := D.gam_cont hlam hn hm
      γ_inj := D.gam_inj hlam hn hm hS
      γ_range := D.range_gam hlam hn hm
      δ_cont := I.rays.cont_δ
      δ_inj := fun x y h => A.δ_inj (Subtype.ext (congrArg (fun z : ℂ => (z : Sph)) h))
      δ_range := I.range_δ
      R_γ := I.rays.R_γ
      R_δ := I.rays.R_δ
      rot_γ := I.rays.rot_γ
      rot_δ := I.rays.rot_δ
      corner_eq := fun j => coe_injective (congrArg Subtype.val (A.corner j))
      crit_eq := ?_
      closure_Om := hcO
      arc_a := T.R_arcA D hlam hn hm hS hG
      arc_e := T.R_arcE D hlam hn hm hS hG
      arc_bij := ?_
      pre_closure := Set.ext fun x => pre_closure hlam hn hm x
      pre_Om := ?_
      sector_frontier := fun j => (hfr [j]).trans (him j)
      sector_beta := fun j => by rw [hcl]; exact hA j
      sector_tau := fun j => by rw [hcl]; exact hE j
      sector_rot := fun j => by rw [hint, hint, Homeomorph.image_interior, T.rot_cell hlam hn hm]
      sector_inter := fun i j hij => by rw [hcl, hcl]; exact T.cell_inter D hlam hn hm hS hG hij
      sector_cover := ?_
      G_nil := fun _ => rfl
      G_append := BrS_append b
      cell_cont := fun w => hcO ▸ BrS_cont T.toBranches hlam hn hm w
      cell_inv := fun w x hx => T.R_BrS D hlam hn hm w (by rw [hcO] at hx; exact hx)
      cell_closure := fun w => by rw [hcl, hcO]; rfl
      cell_inj := fun w => by rw [hcl]; exact T.iter_injOn D hlam hn hm w
      cell_holo := T.BrS_diff D hlam hn hm hG
      cell_jordan := fun w => by rw [hint]; exact T.jordan_cell D hlam hn hm hS hG w
      hole_jordan := fun w => ⟨C.open' (some w), ⟨C.nonempty (some w), (T.dom_spec D hlam hn hm hS hG (some w)).2.1⟩, C.curve (some w)⟩
      cell_frontier := hfr
      hole_frontier := hholefr
      cells := fun k V => by simp only [hint]; exact T.cells_G D hlam hn hm hS hG k V
      cells_disj := fun w w' h1 h2 => by rw [hint, hint]; exact T.cells_disj_G D hlam hn hm hG h1 h2
      preimage := fun k Y hY => T.pre_iter_eq D hlam hn hm k (hcO ▸ hY)
      corners := fun w => by rw [hint]; exact (T.corners_cell D hlam hn hm hS hG w).1
      corners' := fun w => (T.corners_cell D hlam hn hm hS hG w).2.1
      corners_card := fun w => (T.corners_cell D hlam hn hm hS hG w).2.2
      child_sub := ?_
      child_frontier := ?_
      child_alpha := ?_
      child_eps := ?_
      child_cover := fun w => by simp only [hcl]; exact T.split_cell D hlam hn hm w
      level_sub := ?_
      level_eq := fun k x => pre_iter_frontier hlam hn hm k x
      level_tau := ?_
      same_level := fun w w' h1 h2 => T.same_level_closure D hlam hn hm hS hG h1 h2 }
  · ext z; constructor
    · rintro ⟨j, rfl⟩; exact (D.crit_iff hlam hn hm T.crit₀ _).2 ⟨j, rfl⟩
    · intro hz; obtain ⟨j, h⟩ := (D.crit_iff hlam hn hm T.crit₀ z).1 hz; exact ⟨j, h.symm⟩
  · intro j
    rw [← him j]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; rw [R_brS T.toBranches j (hβ hx)]; exact hx
    · exact (T.iter_injOn D hlam hn hm [j]).mono (image_mono hβ)
    · intro x hx; exact ⟨_, ⟨x, hx, rfl⟩, R_brS T.toBranches j (hβ hx)⟩
  · ext x
    have := pre_closure (lam := lam) hlam hn hm x
    simp only [Om, mem_preimage, mem_compl_iff, this, mem_union, not_or, Set.mem_sdiff]
  · simp only [hcl]; rw [hcO]; exact T.split_one D hlam hn hm
  · rintro w l _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := T.brS_Om D hlam hn hm l ⟨x, hx, rfl⟩
    rw [BrS_append]
    refine ⟨⟨_, h1, rfl⟩, fun h => h2 ?_⟩
    change _ ∈ closure (hole lam n m b w) at h
    rw [T.closure_hole D hlam hn hm hG] at h
    obtain ⟨y, hy, h⟩ := h
    exact T.BrS_injOn D hlam hn hm w (T.closure_trap_off D hlam hn hm hy) (Om_sub h1) h ▸ hy
  · intro w l
    rw [hfr, ← image_union, ← him l, image_image]
    exact image_congr fun x _ => BrS_append b w [l] x
  · intro w l
    rw [hfr, ← hA l]; exact image_mono inter_subset_right
  · intro w l
    change _ ⊆ frontier (hole lam n m b w)
    rw [hholefr, ← hE l]; exact image_mono inter_subset_right
  · intro w
    rw [hfr]; rintro _ ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, T.R_BrS D hlam hn hm w (hβ hx)]; exact hx
  · intro w
    rw [hfr]; rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    rw [mem_ofPred_eq, T.R_BrS D hlam hn hm w (hβ hx)] at h ⊢
    exact hβτ ▸ ⟨hx, h⟩

end Sectors

omit [NeZero (n + m)] in
/-- **Lemma 4.1, Proposition 4.2, Lemmas 4.5 and 4.6** for maps with (G). `Φ(z) = φ⁻¹(1/z)` is the coordinate of `B` with its boundary values, `γ = gam Φ`
is the curve of the article, and `θ₀` is any angle with `γ(θ₀) ∈ Crit`. -/
theorem sectionFour_G [NeZero (n + m)] (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (h : HypG lam n m) : ∃ Φ, DiscCoord lam n m Φ ∧ (∃ θ₀ : ℝ, gam Φ θ₀ ∈ Crit lam n m) ∧
      ∀ θ₀ : ℝ, gam Φ θ₀ ∈ Crit lam n m → ∃ δ t₀ G, SectionFour lam n m (gam Φ) δ θ₀ t₀ G := by
  obtain ⟨Φ, D⟩ := exists_discCoord hB hC hlam hn hm h.crit h.lc
  obtain ⟨_, θ₁, T₁⟩ := D.exists_sectors hlam hn hm hS h.crit
  refine ⟨Φ, D, ⟨θ₁, T₁.crit₀⟩, fun θ₀ h0 => ?_⟩
  obtain ⟨b, T⟩ := D.sectors_at hS hlam hn hm h.crit h0
  exact ⟨_, _, _, T.sectionFour D hlam hn hm hS h.crit⟩

omit [NeZero (n + m)] in
/-- **Lemma 4.1, Proposition 4.2, Lemmas 4.5 and 4.6** for MS maps; here `Φ` is the normalised (unique) coordinate -/
theorem sectionFour_MS [NeZero (n + m)] (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n)
    (hm : 1 ≤ m) (h : IsMS lam n m) : ∃ Φ, HolCoord lam n m Φ ∧ (∃ θ₀ : ℝ, gam Φ θ₀ ∈ Crit lam n m) ∧
      ∀ θ₀ : ℝ, gam Φ θ₀ ∈ Crit lam n m → ∃ δ t₀ G, SectionFour lam n m (gam Φ) δ θ₀ t₀ G := by
  obtain ⟨Φ, D⟩ := exists_holCoord_ms hB hM hNI hlam hn hm h.crit h.fin
  obtain ⟨_, θ₁, T₁⟩ := D.toDiscCoord.exists_sectors hlam hn hm hS h.crit
  refine ⟨Φ, D, ⟨θ₁, T₁.crit₀⟩, fun θ₀ h0 => ?_⟩
  obtain ⟨b, T⟩ := D.toDiscCoord.sectors_at hS hlam hn hm h.crit h0
  exact ⟨_, _, _, T.sectionFour D.toDiscCoord hlam hn hm hS h.crit⟩

end Gasket
