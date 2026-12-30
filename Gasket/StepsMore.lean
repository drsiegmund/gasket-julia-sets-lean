/-
Further steps of the reasons, for the actual cells, pieces and Julia sets.
-/
import Gasket.StepsContact
import Gasket.StepsModel
import Gasket.BlocksSectors
import Gasket.BlocksPieces
import Gasket.BlocksRigid
import Gasket.BlocksBase
import Gasket.BlocksAddr

open Complex ComplexConjugate Function Set Filter Topology

set_option linter.unusedSectionVars false

namespace Gasket.StepsMore

open GasketSystem hiding X
open OnePoint hiding some

/-! ### "Two formulas for `J`" for the actual cells -/

section Cells
variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
include T D hlam hn hm hS hG

theorem compl_Bas_conn : IsPreconnected (Bas lam n m)ᶜ := by
  rw [← Sectors.closure_Omega D hlam hn hm hS]; exact (Sectors.Omega_conn D hlam hn hm hS).closure

theorem cell_conn (w : List (ZMod (n + m))) : IsPreconnected (cell lam n m b w) :=
  (compl_Bas_conn T D hlam hn hm hS hG).image _ (BrS_cont T.toBranches hlam hn hm w)

theorem cell_nonempty (w : List (ZMod (n + m))) : (cell lam n m b w).Nonempty :=
  ⟨_, (gam Φ θ₀ : Sph), Sectors.fB_off hlam hn hm (D.range_gam hlam hn hm ▸ ⟨_, rfl⟩), rfl⟩

/-- neighbours `S̄_{wl}`, `S̄_{w(l+1)}` have the point `G_w(c_{l+1})` in common -/
theorem cell_neighbours (w : List (ZMod (n + m))) (l : ZMod (n + m)) :
    (cell lam n m b (w ++ [l]) ∩ cell lam n m b (w ++ [l + 1])).Nonempty := by
  have h5 := (BlocksSectors.prop_4_2_block5 T D hlam hn hm hS hG).1
  have e : ∀ j, cell lam n m b [j] = brS b j '' (Bas lam n m)ᶜ := fun j => image_congr fun x _ => rfl
  have h1 := (h5 (l + 1) l).2 (Or.inr (by ring))
  have h2 := (h5 (l + 1) (l + 1)).2 (Or.inl rfl)
  rw [e] at h1 h2
  refine ⟨BrS b w (gam Φ (θ₀ + ang (n + m) (l + 1)) : Sph), ?_, ?_⟩
  · rw [Sectors.cell_append]; exact ⟨_, h1, rfl⟩
  · rw [Sectors.cell_append]; exact ⟨_, h2, rfl⟩

/-- `S̄_w \ U_w` is connected -/
theorem ring_conn (w : List (ZMod (n + m))) : IsPreconnected (cell lam n m b w \ hole lam n m b w) := by
  rw [T.split_cell D hlam hn hm]
  refine IsPreconnected.iUnion_of_reflTransGen (fun l => cell_conn T D hlam hn hm hS hG _) fun i j => ?_
  have key : ∀ k : ℕ, Relation.ReflTransGen (fun a c => (cell lam n m b (w ++ [a]) ∩ cell lam n m b (w ++ [c])).Nonempty) i (i + (k : ZMod (n + m))) := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ k ih =>
      refine ih.tail ?_
      rw [Nat.cast_succ, ← add_assoc]; exact cell_neighbours T D hlam hn hm hS hG w _
  have := key (j - i).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

theorem hole_sub (w : List (ZMod (n + m))) : hole lam n m b w ⊆ interior (cell lam n m b w) := by
  rw [T.interior_cell D hlam hn hm hG]
  refine image_mono fun x hx h => ?_
  obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 h _ (isOpen_Trap hlam hn hm) hx
  exact T.Trap_off D hlam hn hm h1 h2

/-- `U_{w'}` does not meet `S̄_w` for `w ≠ w'` of the same length -/
theorem hole_disj {w w' : List (ZMod (n + m))} (hl : w.length = w'.length) (hne : w ≠ w') : Disjoint (hole lam n m b w') (cell lam n m b w) := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  rw [← T.closure_cell D hlam hn hm hS hG w] at h2
  obtain ⟨y, h3, h4⟩ := mem_closure_iff.1 h2 _ isOpen_interior (hole_sub T D hlam hn hm hS hG w' h1)
  exact Set.disjoint_left.1 (T.cells_disj_G D hlam hn hm hG hl hne) h4 h3

/-- "two of the new sets meet whenever the discs did" -/
theorem rings_meet {w w' : List (ZMod (n + m))} (hl : w.length = w'.length) (h : (cell lam n m b w ∩ cell lam n m b w').Nonempty) :
    ((cell lam n m b w \ hole lam n m b w) ∩ (cell lam n m b w' \ hole lam n m b w')).Nonempty := by
  by_cases hne : w = w'
  · subst hne
    rw [inter_self, T.split_cell D hlam hn hm]
    obtain ⟨x, hx⟩ := cell_nonempty T D hlam hn hm hS hG (w ++ [0])
    exact ⟨x, mem_iUnion.2 ⟨0, hx⟩⟩
  · obtain ⟨x, h1, h2⟩ := h
    exact ⟨x, ⟨h1, fun h3 => Set.disjoint_left.1 (hole_disj T D hlam hn hm hS hG hl.symm (Ne.symm hne)) h3 h2⟩,
      h2, fun h3 => Set.disjoint_left.1 (hole_disj T D hlam hn hm hS hG hl hne) h3 h1⟩

/-- `Y_{k+1} = ⋃ (S̄_w \ U_w)`, the union over the words of length `k` -/
theorem Y_succ (k : ℕ) : (⋃ w : {w : List (ZMod (n + m)) // w.length = k + 1}, cell lam n m b w.1) =
    ⋃ w : {w : List (ZMod (n + m)) // w.length = k}, cell lam n m b w.1 \ hole lam n m b w.1 := by
  ext x
  simp only [mem_iUnion, T.split_cell D hlam hn hm]
  constructor
  · rintro ⟨⟨w, hw⟩, hx⟩
    have hne : w ≠ [] := by rintro rfl; simp at hw
    exact ⟨⟨w.dropLast, by simp [hw]⟩, w.getLast hne, by rwa [List.dropLast_append_getLast hne]⟩
  · rintro ⟨⟨w, hw⟩, l, hx⟩; exact ⟨⟨w ++ [l], by simp [hw]⟩, hx⟩

/-- `Y_{k+1} = Y_k \ ⋃ U_w`, the union over the words of length `k` -/
theorem Y_diff (k : ℕ) : (⋃ w : {w : List (ZMod (n + m)) // w.length = k + 1}, cell lam n m b w.1) =
    (⋃ w : {w : List (ZMod (n + m)) // w.length = k}, cell lam n m b w.1) \ ⋃ w : {w : List (ZMod (n + m)) // w.length = k}, hole lam n m b w.1 := by
  rw [Y_succ T D hlam hn hm hS hG]
  ext x
  simp only [mem_iUnion, Set.mem_sdiff, not_exists]
  constructor
  · rintro ⟨w, h1, h2⟩
    refine ⟨⟨w, h1⟩, fun w' h3 => ?_⟩
    by_cases e : w = w'
    · subst e; exact h2 h3
    · exact Set.disjoint_left.1 (hole_disj T D hlam hn hm hS hG (w.2.trans w'.2.symm) fun h => e (Subtype.ext h)) h3 h1
  · rintro ⟨⟨w, h1⟩, h2⟩; exact ⟨w, h1, h2 w⟩

/-- "Two formulas for `J`": the sets `Y_k` are connected, by the induction of the text -/
theorem Y_conn (k : ℕ) : IsPreconnected (⋃ w : {w : List (ZMod (n + m)) // w.length = k}, cell lam n m b w.1) := by
  induction k with
  | zero =>
    have : (⋃ w : {w : List (ZMod (n + m)) // w.length = 0}, cell lam n m b w.1) = cell lam n m b [] := by
      ext x; simp
    rw [this]; exact cell_conn T D hlam hn hm hS hG _
  | succ k ih =>
    rw [Y_succ T D hlam hn hm hS hG]
    have : Finite {w : List (ZMod (n + m)) // w.length = k} := (List.finite_length_eq (ZMod (n + m)) k).to_subtype
    exact StepsContact.remains_step (fun w => (T.piece_frontier hlam hn hm hG w.1).1) (fun w => cell_nonempty T D hlam hn hm hS hG _) ih
      (fun w => ring_conn T D hlam hn hm hS hG _) fun w w' h => rings_meet T D hlam hn hm hS hG (w.2.trans w'.2.symm) h

omit hS in
/-- "Consequences" of "Small cells": the domains `U_w` become small -/
theorem holes_small (hM : Mane) (hNI : NoIndifferent) (h : IsMS lam n m) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ w : List (ZMod (n + m)), k₀ ≤ w.length → ∃ p : ℂ, ∀ x ∈ hole lam n m b w, ‖low x - p‖ ≤ ε := by
  obtain ⟨k, hk⟩ := BlocksBase.cells_small hlam hn hm T D hM hNI h hε
  exact ⟨k, fun w hw => (hk w hw).imp fun p hp x hx => hp x (image_mono (T.Trap_off D hlam hn hm) hx)⟩

end Cells

/-! ### Pieces -/

section Pieces
variable {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m)

/-- two different pieces of the same level have at most one common point -/
theorem level_one : ∀ {v w : List (ZMod N)}, v.length = w.length → v ≠ w → (range (S.G v) ∩ range (S.G w)).Subsingleton
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | i :: v, j :: w, hl, hne => by
    by_cases hij : i = j
    · subst hij
      have ih := level_one (v := v) (w := w) (by simpa using hl) fun h => hne (by rw [h])
      rintro x ⟨⟨a, rfl⟩, ⟨a', ha⟩⟩ y ⟨⟨c, rfl⟩, ⟨c', hc⟩⟩
      have inj : Injective (S.g i) := fun p q h => by rw [← S.R_g i p, h, S.R_g]
      exact congrArg (S.g i) (ih ⟨⟨a, rfl⟩, ⟨a', inj ha⟩⟩ ⟨⟨c, rfl⟩, ⟨c', inj hc⟩⟩)
    · refine (StepsContact.pieces_one S hij).anti (inter_subset_inter ?_ ?_)
      · rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩
      · rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩

/-- "The pieces `J_{w_k}` are disjoint and shrink to a point": the only common point `x₀` of the pieces `J_{l^k}` is a fixed point of `R` -/
theorem small_fixed {l : ZMod N} {x₀ : J} (h : ∀ k, x₀ ∈ range (S.G (List.replicate k l))) (hu : ∀ x, (∀ k, x ∈ range (S.G (List.replicate k l))) → x = x₀) :
    S.R x₀ = x₀ := hu _ fun k => by
  obtain ⟨y, hy⟩ := h (k + 1)
  exact ⟨y, by rw [← hy, List.replicate_succ, S.G_cons, S.R_g]⟩

variable [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J] {S}

/-- a homeomorphism of `J` which fixes the critical points maps every piece onto itself -/
theorem pieces_fixed (H : S.Plane) (h : J ≃ₜ J) (hc : ∀ j, h (S.c j) = S.c j) (l : ZMod N) : h '' range (S.g l) = range (S.g l) := by
  have hN : 3 ≤ N := by have := S.hn; have := S.hm; have := S.hN; omega
  obtain ⟨ε, r, -, hσ⟩ := BlocksPieces.cyclic_order H H h
  rw [hσ l]
  by_contra hne
  have hi : ε * l + r ≠ l := fun e => hne (by rw [e])
  have hb := S.inter (ε * l + r) l hi
  have ends : ∀ j ∈ ({l, l + 1} : Set (ZMod N)), S.c j ∈ range (S.g l) := by
    have h4 := (BlocksPieces.piece_ring H).2.2.2.1
    rintro j (rfl | rfl)
    · have := h4 (j - 1); rw [sub_add_cancel] at this
      exact (this.symm ▸ mem_singleton _ : S.c j ∈ range (S.g (j - 1)) ∩ range (S.g j)).2
    · exact ((h4 l).symm ▸ mem_singleton _ : S.c (l + 1) ∈ range (S.g l) ∩ range (S.g (l + 1))).1
  have mem : ∀ j ∈ ({l, l + 1} : Set (ZMod N)), S.c j ∈ range (S.g (ε * l + r)) ∩ range (S.g l) := fun j hj =>
    ⟨by rw [← hσ l]; exact ⟨_, ends j hj, hc j⟩, ends j hj⟩
  have this_1 := S.c_inj (StepsContact.pieces_one S hi (mem l (Or.inl rfl)) (mem (l + 1) (Or.inr rfl)))
  have : Fact (1 < N) := ⟨by omega⟩
  exact one_ne_zero (α := ZMod N) (by linear_combination -this_1)

end Pieces

/-! ### "`ι` exchanges `e_j` and `a_j`" for the whole piece of the actual Julia set -/

section Sides
variable {n : ℕ} {a : ℝ} {lam : ℂ} (hL : lam = lamA a n) (hlam : lam ≠ 0) (hn : 2 ≤ n) (he : Even n) (ha : 0 < a) [NeZero (n + n)] (I : Input lam n n)
include hL he ha

/-- `ι(z) = a / z̄` maps every piece `J_j` onto itself, and `g_j(M(y)) = ι(g_j(y))` for all `y ∈ J`, with `M(z) = -z̄` -/
theorem example_6_6_block7 (P : I.PlaneInput hlam hn (by omega)) : ∃ M ι : Julia lam n n ≃ₜ Julia lam n n,
    (∀ x : Julia lam n n, ((M x : Julia lam n n) : Sph) = refl (-1) norm_neg_one' x) ∧ (∀ x : Julia lam n n, ((ι x : Julia lam n n) : Sph) = inversion a ha x) ∧
      ∀ j, ι '' range ((I.sys hlam hn (by omega)).g j) = range ((I.sys hlam hn (by omega)).g j) ∧
        ∀ y, (I.sys hlam hn (by omega)).g j (M y) = ι ((I.sys hlam hn (by omega)).g j y) := by
  have hconj : conj lam = lam := by rw [hL, lamA_conj]
  have hinv : ∀ x, Rhat lam n n (inversion a ha x) = refl (-1) norm_neg_one' (Rhat lam n n x) := by rw [hL]; exact Rhat_inversion hn he ha
  have hn1 : 1 ≤ n := by omega
  have hbσ := refl_mem_basin (lam := lam) (n := n) (m := n) hconj norm_neg_one' (neg_pow_one n)
  have hbι : ∀ x, inversion a ha x ∈ basin lam n n ↔ x ∈ basin lam n n := fun x => by rw [← R_mem_basin, hinv, hbσ, R_mem_basin]
  let M : Julia lam n n ≃ₜ Julia lam n n := (refl (-1) norm_neg_one').subtype fun x => (homeo_Julia hbσ x).symm
  let ι : Julia lam n n ≃ₜ Julia lam n n := (inversion a ha).subtype fun x => (homeo_Julia hbι x).symm
  have hc : ∀ j, ι ((I.sys hlam hn hn1).c j) = (I.sys hlam hn hn1).c j := fun j => by
    obtain ⟨z, hz, h⟩ := (I.sys_crit hlam hn hn1 _).1 ⟨j, rfl⟩
    apply Subtype.ext
    change invFun a (((I.sys hlam hn hn1).c j : Julia lam n n) : Sph) = _
    rw [h, invFun_coe _ (crit_ne_zero hlam hn1 hn1 hz)]
    exact congrArg _ (iota_crit hn1 ha (by rw [hL] at hz; exact hz))
  have : PreconnectedSpace (Julia lam n n) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have hp := pieces_fixed (I.plane hlam hn hn1 P) ι hc
  exact ⟨M, ι, fun _ => rfl, fun _ => rfl, fun j => ⟨hp j, StepsContact.sides_all _ (fun y => (hp j) ▸ ⟨_, ⟨y, rfl⟩, rfl⟩) fun x => Subtype.ext (hinv _)⟩⟩

end Sides

/-! ### Section 7 -/

/-- "The map `Φ_F` on sequences": `Φ_F` is a homeomorphism (the inverse map is continuous, too) -/
theorem machine_homeo {J J' : Type*} {N n m n' m' : ℕ} [NeZero N] (S : GasketSystem J N n m) (S' : GasketSystem J' N n' m') [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)]
    (ch : Set (J × J') → Aut N) (F : Set (J × J')) : ∃ H : (ℕ → ZMod N) ≃ₜ (ℕ → ZMod N), ∀ s, H s = Phi S S' ch F s := by
  have h := BlocksAddr.theoremE_block3_homeo (S := S) (S' := S') ch F
  have : CompactSpace (ZMod N) := Finite.compactSpace
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ h.2) h.1, fun _ => rfl⟩

section Begin
variable {lam mu : ℂ} {n m : ℕ} [NeZero (n + m)] {Φ Φ' X X' : ℂ → Sph} {b b' : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ}
  (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hlam : lam ≠ 0) (D : HolCoord lam n m Φ) (T : Sectors lam n m Φ b θ₀) (C : TCoord lam n m Φ b θ₀ X)
  (hmu : mu ≠ 0) (D' : HolCoord mu n m Φ') (T' : Sectors mu n m Φ' b' θ₀) (C' : TCoord mu n m Φ' b' θ₀ X')
include hn hm hS hlam D T C hmu D' T' C'

/-- "The conjugacy on `B̄ ∪ T̄`": the two coordinates define a continuous, injective map of `B̄ ∪ T̄` onto `B̄' ∪ T̄'` -/
theorem begin_homeo : ∃ ψ : Sph → Sph, ContinuousOn ψ (closure (Bas lam n m) ∪ closure (Trap lam n m)) ∧
    BijOn ψ (closure (Bas lam n m) ∪ closure (Trap lam n m)) (closure (Bas mu n m) ∪ closure (Trap mu n m)) ∧
    (∀ u ∈ Metric.closedBall (0 : ℂ) 1, ψ (Φ u) = Φ' u) ∧ ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ψ (X u) = X' u := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_psi hn hm hS hlam D T C hmu D' T' C'
  obtain ⟨ψ', -, h2', h3'⟩ := exists_psi hn hm hS hmu D' T' C' hlam D T C
  have hl : ∀ x ∈ closure (Bas lam n m) ∪ closure (Trap lam n m), ψ x ∈ closure (Bas mu n m) ∪ closure (Trap mu n m) ∧ ψ' (ψ x) = x := by
    rintro x (hx | hx)
    · rw [← closure_Bas_eq D] at hx; obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨Or.inl (by rw [h2 u hu, ← closure_Bas_eq D']; exact ⟨u, hu, rfl⟩), by rw [h2 u hu, h2' u hu]⟩
    · rw [← C.img] at hx; obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨Or.inr (by rw [h3 u hu, ← C'.img]; exact ⟨u, hu, rfl⟩), by rw [h3 u hu, h3' u hu]⟩
  refine ⟨ψ, h1, ⟨fun x hx => (hl x hx).1, fun x hx y hy h => by rw [← (hl x hx).2, h, (hl y hy).2], ?_⟩, h2, h3⟩
  rintro y (hy | hy)
  · rw [← closure_Bas_eq D'] at hy; obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨Φ u, Or.inl (by rw [← closure_Bas_eq D]; exact ⟨u, hu, rfl⟩), h2 u hu⟩
  · rw [← C'.img] at hy; obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨X u, Or.inr (by rw [← C.img]; exact ⟨u, hu, rfl⟩), h3 u hu⟩

end Begin

/-! ### Section 8 -/

/-- Lemma "A criterion": the product over `q k` consecutive values of a sequence with period `q` is the `k`-th power of the product over one period -/
theorem prod_period {f : ℕ → ℝ} {q : ℕ} (hf : ∀ i, f (i + q) = f i) (k : ℕ) : ∏ i ∈ Finset.range (q * k), f i = (∏ i ∈ Finset.range q, f i) ^ k := by
  have h : ∀ k i, f (q * k + i) = f i := fun k i => by
    induction k with
    | zero => simp
    | succ k ih => rw [show q * (k + 1) + i = q * k + i + q by ring, hf, ih]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]; congr 1; exact Finset.prod_congr rfl fun i _ => h k i

/-- the same lemma: the numbers `|R'|` along two orbits agree, one has the period `q`, the other `q'`. The products `M`, `M'` over one period satisfy
`M'^q = M^q'`; so `M > 1` gives `M' > 1` -/
theorem pcf_cycles {f : ℕ → ℝ} {q q' : ℕ} (h0 : ∀ i, 0 ≤ f i) (hq' : q' ≠ 0) (hf : ∀ i, f (i + q) = f i) (hf' : ∀ i, f (i + q') = f i)
    (hM : 1 < ∏ i ∈ Finset.range q, f i) : 1 < ∏ i ∈ Finset.range q', f i :=
  StepsModel.pcf_mult hM (Finset.prod_nonneg fun i _ => h0 i) hq' (by rw [← prod_period hf', ← prod_period hf, mul_comm])

/-- "The code of the Julia set": for `0 < θ₀ < 1/N` no angle `l/N` is critical -/
theorem vertex_not_critical {N : ℕ} [NeZero N] {θ₀ : ℝ} (h : θ₀ ∈ Ioo (0 : ℝ) (1 / N)) (l i : ZMod N) : ang N l ≠ (θ₀ : UnitAddCircle) + ang N i := by
  intro e
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [← sub_eq_iff_eq_add, sub_eq_add_neg, ang, ang, ← AddCircle.coe_neg, ← AddCircle.coe_add, coe_eq_iff] at e
  obtain ⟨z, hz⟩ := e
  have h1 : θ₀ * N = ((l.val : ℤ) - (i.val : ℤ) - z * N : ℤ) := by push_cast; field_simp at hz; linarith
  have h2 : 0 < θ₀ * N := mul_pos h.1 hN
  have h3 : θ₀ * N < 1 := (lt_div_iff₀ hN).1 h.2
  rw [h1] at h2 h3
  have h4 : (0 : ℤ) < (l.val : ℤ) - (i.val : ℤ) - z * N := by exact_mod_cast h2
  have h5 : (l.val : ℤ) - (i.val : ℤ) - z * N < 1 := by exact_mod_cast h3
  omega

/-- "`R_{λ_*}` is an MS map", the remark on odd `n`: `e^{iπk/N}` with odd `k` is not of the form `ω^l = e^{2πil/N}` -/
theorem odd_not_even {N : ℕ} (hN : 0 < N) {k l : ℤ} (hk : Odd k) : Complex.exp (k * (Real.pi / N) * I) ≠ Complex.exp (2 * l * (Real.pi / N) * I) := by
  intro h
  obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (k : ℂ) = 2 * l + 2 * z * N := by
    field_simp at hz
    linear_combination hz
  have h2 : k = 2 * l + 2 * z * N := by exact_mod_cast h1
  obtain ⟨r, hr⟩ := hk
  have h3 : 2 * (l + z * N - r) = 1 := by linarith
  omega

/-- Proposition "Real MS maps": the principal value of the `N`-th root of a negative number -/
theorem principal_root {x : ℝ} (hx : x < 0) (N : ℕ) : (x : ℂ) ^ ((1 : ℂ) / N) = ((|x| ^ ((1 : ℝ) / N) : ℝ) : ℂ) * Complex.exp (Real.pi / N * I) := by
  have h0 : (0 : ℝ) < |x| := abs_pos.2 hx.ne
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne), Real.rpow_def_of_pos h0, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [Complex.log, Complex.norm_real, Real.norm_eq_abs, Complex.arg_ofReal_of_neg hx]
  push_cast; ring

end Gasket.StepsMore
