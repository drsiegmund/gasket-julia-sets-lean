import Gasket.MainDetermined
import Gasket.Final
import Gasket.Classification
import Gasket.RealMap

/-!
# Theorem E: the largest consistent family and its computation; Example 7.2

`gfam S S' i` is the family `𝒢_i` of the article: `𝒢_0` consists of all constraint sets, and `𝒢_{i+1}` of those members of `𝒢_i` which have a compatible
automorphism all of whose children lie in `𝒢_i`.
-/

namespace Gasket

open Function Set Topology Complex
open GasketSystem hiding X
open OnePoint hiding some

namespace GasketSystem

section Procedure

variable {J J' : Type*} {N n m n' m' : ℕ} (S : GasketSystem J N n m) (S' : GasketSystem J' N n' m')

/-- one step of the computation -/
def gstep (𝒢 : Set (Set (J × J'))) : Set (Set (J × J')) := {F ∈ 𝒢 | ∃ σ : Aut N, Compatible S S' F σ ∧ ∀ l, child S S' F σ l ∈ 𝒢}

/-- the families `𝒢_i` -/
def gfam : ℕ → Set (Set (J × J'))
  | 0 => {F | F ⊆ S.PC ×ˢ S'.PC}
  | i + 1 => gstep S S' (gfam i)

/-- the largest consistent family: the union of all consistent families -/
def gmax : Set (Set (J × J')) := ⋃₀ {𝒢 | Consistent S S' 𝒢}

variable {S S'}

/-- the union of consistent families is consistent -/
theorem consistent_sUnion {𝔊 : Set (Set (Set (J × J')))} (h : ∀ 𝒢 ∈ 𝔊, Consistent S S' 𝒢) : Consistent S S' (⋃₀ 𝔊) := by
  refine ⟨fun F ⟨𝒢, h1, h2⟩ => (h 𝒢 h1).1 F h2, fun F ⟨𝒢, h1, h2⟩ => ?_⟩
  obtain ⟨σ, h3, h4⟩ := (h 𝒢 h1).2 F h2
  exact ⟨σ, h3, fun l => ⟨𝒢, h1, h4 l⟩⟩

theorem gmax_greatest : IsGreatest {𝒢 | Consistent S S' 𝒢} (gmax S S') :=
  ⟨consistent_sUnion fun _ h => h, fun _ h => subset_sUnion_of_mem h⟩

theorem gfam_succ_subset (i : ℕ) : gfam S S' (i + 1) ⊆ gfam S S' i := fun _ h => h.1

theorem gfam_antitone : Antitone (gfam S S') := antitone_nat_of_succ_le gfam_succ_subset

/-- every consistent family is contained in every `𝒢_i` -/
theorem consistent_subset {𝒢 : Set (Set (J × J'))} (h : Consistent S S' 𝒢) (i : ℕ) : 𝒢 ⊆ gfam S S' i := by
  induction i with
  | zero => exact h.1
  | succ i ih =>
    intro F hF
    obtain ⟨σ, h1, h2⟩ := h.2 F hF
    exact ⟨ih hF, σ, h1, fun l => ih (h2 l)⟩

/-- if the computation stops at `i`, then `𝒢_i` is the largest consistent family, and nothing changes any more -/
theorem gfam_stationary {i : ℕ} (h : gfam S S' (i + 1) = gfam S S' i) : gfam S S' i = gmax S S' ∧ ∀ k ≥ i, gfam S S' k = gfam S S' i := by
  refine ⟨subset_antisymm (subset_sUnion_of_mem ⟨gfam_antitone (Nat.zero_le i), fun F hF => ?_⟩) (consistent_subset gmax_greatest.1 i), fun k hk => ?_⟩
  · rw [← h] at hF; exact hF.2
  · induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [gfam, ih]; exact h

/-- **The computation stops**: there are only finitely many constraint sets, and one of the first `2^{#P·#P'} + 1` families is the largest consistent one. -/
theorem gfam_stops (hP : S.PC.Finite) (hP' : S'.PC.Finite) :
    {F | F ⊆ S.PC ×ˢ S'.PC}.Finite ∧ ∃ i ≤ 2 ^ (S.PC.ncard * S'.PC.ncard), gfam S S' (i + 1) = gfam S S' i ∧ gfam S S' i = gmax S S' := by
  have hf : (𝒫 (S.PC ×ˢ S'.PC)).Finite := (hP.prod hP').finite_subsets
  have hfin : ∀ i, (gfam S S' i).Finite := fun i => hf.subset (gfam_antitone (Nat.zero_le i))
  refine ⟨hf, ?_⟩
  by_contra hcon
  push Not at hcon
  have hc : (gfam S S' 0).ncard = 2 ^ (S.PC.ncard * S'.PC.ncard) := by
    change (𝒫 (S.PC ×ˢ S'.PC)).ncard = _
    rw [ncard_powerset _ (hP.prod hP'), ncard_prod]
  have key : ∀ i ≤ 2 ^ (S.PC.ncard * S'.PC.ncard) + 1, (gfam S S' i).ncard + i ≤ 2 ^ (S.PC.ncard * S'.PC.ncard) := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 : gfam S S' (i + 1) ≠ gfam S S' i := fun h => hcon i (by omega) h (gfam_stationary h).1
      have := ncard_lt_ncard ((gfam_succ_subset i).ssubset_of_ne h1) (hfin i)
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

/-- it suffices to work in a family `ℛ` which contains with a set all its children with respect to compatible automorphisms -/
def gfamIn (S : GasketSystem J N n m) (S' : GasketSystem J' N n' m') (ℛ : Set (Set (J × J'))) : ℕ → Set (Set (J × J'))
  | 0 => ℛ
  | i + 1 => gstep S S' (gfamIn S S' ℛ i)

theorem gfamIn_eq {ℛ : Set (Set (J × J'))} (h0 : ∀ F ∈ ℛ, F ⊆ S.PC ×ˢ S'.PC) (h : ∀ F ∈ ℛ, ∀ σ : Aut N, Compatible S S' F σ → ∀ l, child S S' F σ l ∈ ℛ)
    (i : ℕ) : gfamIn S S' ℛ i = gfam S S' i ∩ ℛ := by
  induction i with
  | zero => exact (inter_eq_right.2 h0).symm
  | succ i ih =>
    ext F
    change (F ∈ gfamIn S S' ℛ i ∧ _) ↔ (F ∈ gfam S S' i ∧ _) ∧ F ∈ ℛ
    rw [ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, σ, h3, h4⟩; exact ⟨⟨h1, σ, h3, fun l => (h4 l).1⟩, h2⟩
    · rintro ⟨⟨h1, σ, h3, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, σ, h3, fun l => ⟨h4 l, h F h2 σ h3 l⟩⟩

end Procedure

/-- **Lemma 7.1**, the identifications: let `ξ_j` be the address of the critical value `v_j`. Then `π(s) = π(t)` if and only if `s = t` or
`{s, t} = {p j ξ_{j+1}, p (j+1) ξ_{j+1}}` for a word `p` and a letter `j`. -/
theorem pi_eq_pi_iff {J : Type*} [TopologicalSpace J] [T2Space J] [CompactSpace J] {N n m : ℕ} [NeZero N] {S : GasketSystem J N n m} (hS : Shrinks S)
    {ξ : ZMod N → ℕ → ZMod N} (hξ : ∀ j, S.IsAddr (ξ j) (S.v j)) (s t : ℕ → ZMod N) :
    pi hS s = pi hS t ↔ s = t ∨ ∃ (p : List (ZMod N)) (j : ZMod N), (s = app p (scons j (ξ (j + 1))) ∧ t = app p (scons (j + 1) (ξ (j + 1)))) ∨
      (t = app p (scons j (ξ (j + 1))) ∧ s = app p (scons (j + 1) (ξ (j + 1)))) := by
  constructor
  · intro h
    have h1 := pi_spec hS s
    have h2 := pi_spec hS t
    rw [← h] at h2
    by_cases hc : ∀ k, S.R^[k] (pi hS s) ∉ range S.c
    · exact Or.inl (addr_unique hc h1 h2)
    push Not at hc
    obtain ⟨k, i, hi⟩ := hc
    obtain ⟨p, -, hp⟩ := S.G_cover k (pi hS s)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    rw [← hi] at hp
    rw [← hp, addr_two p j (hξ (j + 1))] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr ⟨p, j, Or.inl ⟨h1, h2⟩⟩
    · exact Or.inr ⟨p, j, Or.inr ⟨h2, h1⟩⟩
    · exact Or.inl (h1.trans h2.symm)
  · have key : ∀ p j, pi hS (app p (scons j (ξ (j + 1)))) = pi hS (app p (scons (j + 1) (ξ (j + 1)))) := fun p j => by
      rw [(pi_eq_iff hS).2 ((addr_two p j (hξ (j + 1)) _).2 (Or.inl rfl)), (pi_eq_iff hS).2 ((addr_two p j (hξ (j + 1)) _).2 (Or.inr rfl))]
    rintro (rfl | ⟨p, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · exact key p j
    · exact (key p j).symm

end GasketSystem

/-! ### The angles of the postcritical points -/

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

/-- `γ(θ) ∈ X_l` if and only if `θ ∈ (θ_l, θ_{l+1})` -/
theorem mem_X_iff_angle (l : ZMod N) (θ : UnitAddCircle) : A.γ θ ∈ A.toSystem.X l ↔
    ∃ s ∈ Ioo (0 : ℝ) (1 / N), θ = A.θ₀ + ang N l + (s : UnitAddCircle) := by
  have hN := N_pos (N := N)
  have h0 : A.γ (A.θ₀ + ang N l + ((0 : ℝ) : UnitAddCircle)) = A.c l := A.γ_start l
  have h1 : A.γ (A.θ₀ + ang N l + ((1 / N : ℝ) : UnitAddCircle)) = A.c (l + 1) := by
    rw [c, ang_add, ang_one, add_assoc]
  constructor
  · rintro ⟨hx, hc⟩
    have h2 : A.γ θ ∈ range (A.g l) ∩ range A.γ := ⟨hx, _, rfl⟩
    rw [A.arc_β] at h2
    obtain ⟨s, hs, h⟩ := h2
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, A.γ_inj h.symm⟩
    · rintro rfl; exact hc (Or.inl (h.symm.trans h0))
    · rintro rfl; exact hc (Or.inr (h.symm.trans h1))
  · rintro ⟨s, hs, rfl⟩
    have h2 : A.γ (A.θ₀ + ang N l + (s : UnitAddCircle)) ∈ range (A.g l) ∩ range A.γ := by
      rw [A.arc_β]; exact ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
    refine ⟨h2.1, fun h => A.arc_γ_not_crit (j := l) hs ?_⟩
    rcases h with h | h
    · exact ⟨l, h.symm⟩
    · exact ⟨l + 1, h.symm⟩

/-- `P = γ({n^k θ_j : k ≥ 1})`, and `R` acts on the angles as multiplication by `n` -/
theorem PC_angles : A.toSystem.PC = A.γ '' {θ | ∃ (k : ℕ) (j : ZMod N), 1 ≤ k ∧ θ = n ^ k • ((A.θ₀ : UnitAddCircle) + ang N j)} := by
  have hit : ∀ (k : ℕ) θ, A.toSystem.R^[k] (A.γ θ) = A.γ (n ^ k • θ) := by
    intro k θ
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih]; change A.R _ = _; rw [A.R_γ, ← mul_nsmul', ← pow_succ']
  have hv : ∀ j, A.toSystem.v j = A.γ (n • ((A.θ₀ : UnitAddCircle) + ang N j)) := fun j => A.R_γ _
  ext x; constructor
  · rintro ⟨k, j, rfl⟩
    exact ⟨_, ⟨k + 1, j, by omega, rfl⟩, by rw [hv, hit, ← mul_nsmul', ← pow_succ]⟩
  · rintro ⟨_, ⟨k, j, hk, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    exact ⟨k, j, by rw [hv, hit, ← mul_nsmul', ← pow_succ]⟩

end AngleData

/-! ### Theorem E for MS maps, with the computation -/

section MS
variable {lam mu : ℂ} {n m n' m' N : ℕ}

theorem Input.PC_finite [NeZero N] [NeZero (n + m)] (hN : N = n + m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (I : Input lam n m) (h : IsMS lam n m) :
    (I.sysN hlam hn hm hN).PC.Finite := by
  subst hN
  change (I.sys hlam hn hm).PC.Finite
  have hC : ((↑) '' Crit lam n m : Set Sph).Finite := by
    have h1 : ((↑) : Julia lam n m → Sph) '' range (I.sys hlam hn hm).c = (↑) '' Crit lam n m := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact (sys_crit_iter (hlam := hlam) (hn := hn) (hm := hm) I 0 x).1 hx
      · rintro ⟨c, hc, rfl⟩
        have hJ : (c : Sph) ∈ Julia lam n m := frontier_Bas_subset hlam hn hm (h.crit c hc)
        exact ⟨⟨c, hJ⟩, (sys_crit_iter (hlam := hlam) (hn := hn) (hm := hm) I 0 ⟨c, hJ⟩).2 ⟨c, hc, rfl⟩, rfl⟩
    rw [← h1]; exact (finite_range _).image _
  have h2 : (⋃ x ∈ ((↑) '' Crit lam n m : Set Sph), range fun k => (Rhat lam n m)^[k] x).Finite :=
    hC.biUnion (by rintro _ ⟨c, hc, rfl⟩; exact h.fin c hc)
  refine (h2.preimage Subtype.val_injective.injOn).subset ?_
  rintro _ ⟨k, j, rfl⟩
  refine mem_biUnion ((sys_crit_iter (hlam := hlam) (hn := hn) (hm := hm) I 0 ((I.sys hlam hn hm).c j)).1 ⟨j, rfl⟩) ⟨k + 1, ?_⟩
  change _ = (((I.sys hlam hn hm).R^[k] ((I.sys hlam hn hm).R ((I.sys hlam hn hm).c j)) : Julia lam n m) : Sph)
  rw [← iterate_succ_apply, sys_iter]; rfl

/-- **Theorem E** for MS maps with `n + m = n' + m'`, together with the computation of the largest consistent family. -/
theorem theoremE_full (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) [NeZero N] [NeZero (n + m)] [NeZero (n' + m')]
    (hN : N = n + m) (hN' : N = n' + m') (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (h : IsMS lam n m)
    (h' : IsMS mu n' m') : ∃ I d I' d', Model hlam hn hm I d ∧ Model hmu hn' hm' I' d' ∧
      let S := I.sysN hlam hn hm hN
      let S' := I'.sysN hmu hn' hm' hN'
      S.PC.Finite ∧ S'.PC.Finite ∧ IsGreatest {𝒢 | Consistent S S' 𝒢} (gmax S S') ∧
      (∃ i ≤ 2 ^ (S.PC.ncard * S'.PC.ncard), gfam S S' (i + 1) = gfam S S' i) ∧
      (∀ i, gfam S S' (i + 1) = gfam S S' i → gfam S S' i = gmax S S' ∧
        ∀ F ⊆ S.PC ×ˢ S'.PC, (∃ f : Julia lam n m ≃ₜ Julia mu n' m', ∀ p ∈ F, f p.1 = p.2) ↔ F ∈ gfam S S' i) ∧
      ((Nonempty (Julia lam n m ≃ₜ Julia mu n' m')) ↔ ∅ ∈ gmax S S') := by
  obtain ⟨I, d, I', d', M, M', hE⟩ := theoremE_MS hB hS hM hNI hN hN' hlam hmu hn hm hn' hm' h h'
  have f1 := I.PC_finite hN hlam hn hm h
  have f2 := I'.PC_finite hN' hmu hn' hm' h'
  have key : ∀ F ⊆ (I.sysN hlam hn hm hN).PC ×ˢ (I'.sysN hmu hn' hm' hN').PC, (∃ f : Julia lam n m ≃ₜ Julia mu n' m', ∀ p ∈ F, f p.1 = p.2) ↔
      F ∈ gmax (I.sysN hlam hn hm hN) (I'.sysN hmu hn' hm' hN') := fun F hF => hE F hF
  obtain ⟨-, i, hi, h1, -⟩ := gfam_stops f1 f2
  refine ⟨I, d, I', d', M, M', f1, f2, gmax_greatest, ⟨i, hi, h1⟩, fun i h2 => ⟨(gfam_stationary h2).1, fun F hF => ?_⟩, ?_⟩
  · rw [(gfam_stationary h2).1]; exact key F hF
  · rw [← key ∅ (empty_subset _)]
    exact ⟨fun ⟨f⟩ => ⟨f, by simp⟩, fun ⟨f, _⟩ => ⟨f⟩⟩

/-- The critical angles of an MS map are rational: some multiple `q • θ`, `q ≥ 1`, is `0` in `ℝ/ℤ`. So the computation takes place in `ℚ/ℤ`. -/
theorem critical_angle_rational {lam : ℂ} {n m : ℕ} (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) {Φ : ℂ → Sph}
    (D : DiscCoord lam n m Φ) {θ : UnitAddCircle} (hθ : gam Φ θ ∈ Crit lam n m) : ∃ q : ℕ, 1 ≤ q ∧ q • θ = 0 := by
  have hit : ∀ k, (Rhat lam n m)^[k] (gam Φ θ : Sph) = (gam Φ (n ^ k • θ) : Sph) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, Rhat_coe (D.gam_ne hlam hn hm _), D.R_gam hlam hn hm, ← mul_nsmul', ← pow_succ']
  have hni : ¬ Injective fun k => (Rhat lam n m)^[k] (gam Φ θ : Sph) := fun hi => infinite_range_of_injective hi (h.fin _ hθ)
  rw [Injective] at hni
  push Not at hni
  obtain ⟨i, j, h1, h2⟩ := hni
  wlog hij : i < j generalizing i j
  · exact this j i h1.symm h2.symm (lt_of_le_of_ne (not_lt.1 hij) h2.symm)
  beta_reduce at h1
  rw [hit, hit] at h1
  have h3 := D.gam_inj hlam hn hm hS (coe_injective h1)
  have h4 : n ^ i < n ^ j := Nat.pow_lt_pow_right (by omega) hij
  refine ⟨n ^ j - n ^ i, by omega, ?_⟩
  have h5 : (n ^ j - n ^ i) • θ + n ^ i • θ = n ^ j • θ := by rw [← add_nsmul, Nat.sub_add_cancel h4.le]
  rw [h3] at h5; exact add_eq_right.1 h5

/-- **Theorem E** with the computation, for every choice of the critical angles `θ₀`, `θ₀'`: the models `I`, `I'` have the curves `γ = gam Φ`, `γ' = gam Φ'` of the
article and the given angles. -/
theorem theoremE_at (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) {lam mu : ℂ} {n m n' m' N : ℕ} [NeZero N] [NeZero (n + m)] [NeZero (n' + m')]
    (hN : N = n + m) (hN' : N = n' + m') (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (h : IsMS lam n m)
    (h' : IsMS mu n' m') {Φ Φ' : ℂ → Sph} (D : DiscCoord lam n m Φ) (D' : DiscCoord mu n' m' Φ') {θ₀ θ₀' : ℝ} (h0 : gam Φ θ₀ ∈ Crit lam n m)
    (h0' : gam Φ' θ₀' ∈ Crit mu n' m') : ∃ (I : Input lam n m) (I' : Input mu n' m'), I.γ = gam Φ ∧ I.θ₀ = θ₀ ∧ I'.γ = gam Φ' ∧ I'.θ₀ = θ₀' ∧
      let S := I.sysN hlam hn hm hN
      let S' := I'.sysN hmu hn' hm' hN'
      S.PC.Finite ∧ S'.PC.Finite ∧ IsGreatest {𝒢 | Consistent S S' 𝒢} (gmax S S') ∧
      (∃ i ≤ 2 ^ (S.PC.ncard * S'.PC.ncard), gfam S S' (i + 1) = gfam S S' i) ∧
      (∀ i, gfam S S' (i + 1) = gfam S S' i → gfam S S' i = gmax S S' ∧
        ∀ F ⊆ S.PC ×ˢ S'.PC, (∃ f : Julia lam n m ≃ₜ Julia mu n' m', ∀ p ∈ F, f p.1 = p.2) ↔ F ∈ gfam S S' i) ∧
      ((Nonempty (Julia lam n m ≃ₜ Julia mu n' m')) ↔ ∅ ∈ gmax S S') := by
  obtain ⟨b, T⟩ := D.sectors_at hS hlam hn hm h.crit h0
  obtain ⟨b', T'⟩ := D'.sectors_at hS hmu hn' hm' h'.crit h0'
  let I := T.input D hlam hn hm hS h.crit
  let I' := T'.input D' hmu hn' hm' hS h'.crit
  have f1 := I.PC_finite hN hlam hn hm h
  have f2 := I'.PC_finite hN' hmu hn' hm' h'
  have key : ∀ F ⊆ (I.sysN hlam hn hm hN).PC ×ˢ (I'.sysN hmu hn' hm' hN').PC, (∃ f : Julia lam n m ≃ₜ Julia mu n' m', ∀ p ∈ F, f p.1 = p.2) ↔
      F ∈ gmax (I.sysN hlam hn hm hN) (I'.sysN hmu hn' hm' hN') := fun F hF =>
    theoremE_main hN hN' hlam hmu hn hm hn' hm' I I' (T.planeInput D hlam hn hm hS h.crit) (T'.planeInput D' hmu hn' hm' hS h'.crit)
      (T.shrink D hlam hn hm hS h.crit hM hNI h.fin) (T'.shrink D' hmu hn' hm' hS h'.crit hM hNI h'.fin) hF
  obtain ⟨-, i, hi, h1, -⟩ := gfam_stops f1 f2
  refine ⟨I, I', rfl, rfl, rfl, rfl, f1, f2, gmax_greatest, ⟨i, hi, h1⟩, fun i h2 => ⟨(gfam_stationary h2).1, fun F hF => ?_⟩, ?_⟩
  · rw [(gfam_stationary h2).1]; exact key F hF
  · rw [← key ∅ (empty_subset _)]
    exact ⟨fun ⟨f⟩ => ⟨f, by simp⟩, fun ⟨f, _⟩ => ⟨f⟩⟩

end MS

end Gasket
