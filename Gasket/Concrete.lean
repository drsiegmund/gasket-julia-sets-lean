import Gasket.Contact
import Gasket.SplitWord

/-!
# The bridge to the maps `R_{λ,n,m}` themselves

`Input` lists the statements from complex dynamics and plane topology which are *assumed*; each field names its place in the
article. `Input.toAngleData` proves that with this input the actual Julia set carries the angle data from which the theorems
are deduced. The elementary Fatou theory (`β, τ ⊆ J`, `R⁻¹(J) = J`, `R⁻¹(β) = β ∪ τ`) and Theorem A are
not part of the input; they are proved in `Gasket/Fatou.lean`, `Gasket/Angles.lean` and `Gasket/Contact.lean`.
-/

namespace Gasket

open Complex Function Set Filter Topology OnePoint

variable {lam : ℂ} {n m : ℕ}

/-- **The assumed input** for the map `R_{λ,n,m}`: statements of the article whose proofs use complex dynamics or the
topology of the plane and which are not formalised. All sets are the actual ones of the map.

`c_j = γ(θ₀ + j/N) = δ(t₀ - j/N)`, and `g j` is the inverse branch with values in the sector `S_j`. -/
structure Input (lam : ℂ) (n m : ℕ) where
  γ : UnitAddCircle → ℂ
  δ : UnitAddCircle → ℂ
  /-- Lemma 2.4 (landing of rays, (2.3), (2.4)), Lemma 3.2 (rays do not cross) -/
  rays : RayData lam n m γ δ
  range_γ : range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m)
  range_δ : range (fun t => (δ t : Sph)) = frontier (Trap lam n m)
  /-- Hypothesis (G) (Definition 2.6): the free critical points lie on `β`. (Local connectivity of `β` is contained in `rays`.) -/
  G : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)
  /-- Section 4.1: the choice of an angle `θ₀` with `γ(θ₀) ∈ Crit` and of `t₀` with `δ(t₀) = γ(θ₀)` -/
  θ₀ : ℝ
  t₀ : ℝ
  crit₀ : γ θ₀ ∈ Crit lam n m
  crit₀' : γ θ₀ = δ t₀
  /-- Proposition 4.2(b): the inverse branches, on `J` -/
  g : ZMod (n + m) → Sph → Sph
  R_g : ∀ j, ∀ x ∈ Julia lam n m, Rhat lam n m (g j x) = x
  /-- Proposition 4.2(d): the closed sectors cover `J` … -/
  cover : ∀ x ∈ Julia lam n m, ∃ j, g j (Rhat lam n m x) = x
  /-- … and two of them meet at most in common corners -/
  inter : ∀ i j, i ≠ j → g i '' Julia lam n m ∩ g j '' Julia lam n m
    ⊆ {(γ (θ₀ + (i.val / (n + m : ℕ) : ℝ)) : Sph), (γ (θ₀ + (i.val / (n + m : ℕ) : ℝ) + (1 / (n + m : ℕ) : ℝ)) : Sph)}
    ∩ {(γ (θ₀ + (j.val / (n + m : ℕ) : ℝ)) : Sph), (γ (θ₀ + (j.val / (n + m : ℕ) : ℝ) + (1 / (n + m : ℕ) : ℝ)) : Sph)}
  /-- Proposition 4.2(c): `S̄_j ∩ β = a_j` -/
  arc_β : ∀ j, g j '' Julia lam n m ∩ frontier (Bas lam n m)
    = (fun s : ℝ => (γ (θ₀ + (j.val / (n + m : ℕ) : ℝ) + (s : UnitAddCircle)) : Sph)) '' Icc 0 (1 / (n + m : ℕ))
  /-- Proposition 4.2(c): `S̄_j ∩ τ = e_j` -/
  arc_τ : ∀ j, g j '' Julia lam n m ∩ frontier (Trap lam n m)
    = (fun s : ℝ => (δ (t₀ - (j.val / (n + m : ℕ) : ℝ) - (s : UnitAddCircle)) : Sph)) '' Icc 0 (1 / (n + m : ℕ))

namespace Input

theorem rot_iter_γ {N : ℕ} {u : ℂ} {γ : UnitAddCircle → ℂ}
    (hrot : ∀ θ, γ (θ + ((1 / N : ℝ) : UnitAddCircle)) = u * γ θ) (j : ℕ) (θ : UnitAddCircle) :
    γ (θ + ((j / N : ℝ) : UnitAddCircle)) = u ^ j * γ θ := rot_iterate hrot j θ

variable (I : Input lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)

theorem γ_ang (j : ℕ) (θ : UnitAddCircle) :
    I.γ (θ + ((j / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) ^ j * I.γ θ :=
  rot_iterate I.rays.rot_γ j θ

theorem δ_ang (j : ℕ) (t : UnitAddCircle) :
    I.δ (t - ((j / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) ^ j * I.δ t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : (((j + 1 : ℕ) / (n + m : ℕ) : ℝ) : UnitAddCircle)
        = ((j / (n + m : ℕ) : ℝ) : UnitAddCircle) + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add]; congr 1; push_cast; ring
    rw [this, ← sub_sub, I.rays.rot_δ, ih, pow_succ]; ring

include hn in
theorem crit_eq {z : ℂ} : z ∈ Crit lam n m ↔ ∃ j : ZMod (n + m), z = I.γ (I.θ₀ + ((j.val / (n + m : ℕ) : ℝ) : UnitAddCircle)) := by
  have hN : n + m ≠ 0 := by omega
  have : NeZero (n + m) := ⟨hN⟩
  have h0 := I.rays.ne_γ I.θ₀
  have hc : I.γ I.θ₀ ^ (n + m) = m * lam / n := I.crit₀
  constructor
  · intro hz
    have hz' : z ^ (n + m) = m * lam / n := hz
    have hu : (z / I.γ I.θ₀) ^ (n + m) = 1 := by
      rw [div_pow, hz', ← hc, div_self (pow_ne_zero _ h0)]
    obtain ⟨i, hi, h⟩ := (omega_prim hN).eq_pow_of_pow_eq_one hu
    refine ⟨(i : ZMod (n + m)), ?_⟩
    rw [ZMod.val_natCast_of_lt hi, I.γ_ang, h, div_mul_cancel₀ _ h0]
  · rintro ⟨j, rfl⟩
    rw [I.γ_ang]
    change (_ * _) ^ (n + m) = _
    rw [mul_pow, hc, ← pow_mul, mul_comm j.val, pow_mul, (omega_prim hN).pow_eq_one, one_pow, one_mul]

/-- the points `c_j` with index `j+1` -/
theorem γ_succ [NeZero (n + m)] (j : ZMod (n + m)) :
    I.γ (I.θ₀ + ang (n + m) (j + 1)) = I.γ (I.θ₀ + ((j.val / (n + m : ℕ) : ℝ) : UnitAddCircle) + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) := by
  rw [ang_add, ← add_assoc]
  have : ang (n + m) 1 = ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle) := by
    have := ang_intCast (n + m) 1
    rw [Int.cast_one, Int.cast_one] at this; exact this
  rw [this]; rfl

/-- the Julia set as a space -/
abbrev JS (lam : ℂ) (n m : ℕ) := Julia lam n m

include hlam in
/-- **The bridge**: Theorem A (proved in `Angles`) and the input give the angle data on the actual Julia set. -/
noncomputable def toAngleData [NeZero (n + m)] : AngleData (Julia lam n m) (n + m) n m := by
  have hβ : ∀ θ, (I.γ θ : Sph) ∈ Julia lam n m := fun θ => frontier_Bas_subset hlam hn hm (I.range_γ ▸ ⟨θ, rfl⟩)
  have hτ : ∀ t, (I.δ t : Sph) ∈ Julia lam n m := fun t => frontier_Trap_subset hlam hn hm (I.range_δ ▸ ⟨t, rfl⟩)
  have hg : ∀ j, ∀ x ∈ Julia lam n m, I.g j x ∈ Julia lam n m := fun j x hx =>
    (R_mem_Julia hlam hn hm _).1 (by rw [I.R_g j x hx]; exact hx)
  have hrg : ∀ (j) (x : Julia lam n m), x ∈ range (fun y : Julia lam n m => (⟨I.g j y, hg j y y.2⟩ : Julia lam n m)) ↔
      (x : Sph) ∈ I.g j '' Julia lam n m := by
    intro j x; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, y.2, rfl⟩
    · rintro ⟨y, hy, h⟩; exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  have hrγ : ∀ x : Julia lam n m, x ∈ range (fun θ => (⟨(I.γ θ : Sph), hβ θ⟩ : Julia lam n m)) ↔
      (x : Sph) ∈ frontier (Bas lam n m) := by
    intro x; rw [← I.range_γ]; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, h⟩; exact ⟨y, Subtype.ext h⟩
  have hrδ : ∀ x : Julia lam n m, x ∈ range (fun θ => (⟨(I.δ θ : Sph), hτ θ⟩ : Julia lam n m)) ↔
      (x : Sph) ∈ frontier (Trap lam n m) := by
    intro x; rw [← I.range_δ]; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, h⟩; exact ⟨y, Subtype.ext h⟩
  have hcrit : ∀ x : Julia lam n m, x ∈ range (fun j : ZMod (n + m) =>
      (⟨(I.γ (I.θ₀ + ang (n + m) j) : Sph), hβ _⟩ : Julia lam n m)) ↔ (x : Sph) ∈ ((↑) '' Crit lam n m : Set Sph) := by
    intro x; constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, (I.crit_eq hn).2 ⟨j, rfl⟩, rfl⟩
    · rintro ⟨z, hz, h⟩
      obtain ⟨j, rfl⟩ := (I.crit_eq hn).1 hz
      exact ⟨j, Subtype.ext h⟩
  have hA := theoremA hn hm I.rays
  have hiter : ∀ (k : ℕ) (x : Julia lam n m),
      (((fun x : Julia lam n m => (⟨Rhat lam n m x, (R_mem_Julia hlam hn hm _).2 x.2⟩ : Julia lam n m))^[k] x : Julia lam n m) : Sph)
        = (Rhat lam n m)^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]
  exact {
    hn := hn
    hm := hm
    hN := rfl
    R := fun x => ⟨Rhat lam n m x, (R_mem_Julia hlam hn hm _).2 x.2⟩
    g := fun j y => ⟨I.g j y, hg j y y.2⟩
    γ := fun θ => ⟨(I.γ θ : Sph), hβ θ⟩
    δ := fun t => ⟨(I.δ t : Sph), hτ t⟩
    θ₀ := I.θ₀
    t₀ := I.t₀
    γ_inj := fun a b h => hA.1.injective (coe_injective (congrArg Subtype.val h))
    δ_inj := fun a b h => hA.2.injective (coe_injective (congrArg Subtype.val h))
    R_γ := fun θ => Subtype.ext (by
      change Rhat lam n m ((I.γ θ : ℂ) : Sph) = ((I.γ (n • θ) : ℂ) : Sph)
      rw [Rhat_coe (I.rays.ne_γ θ), I.rays.R_γ])
    R_δ := fun t => Subtype.ext (by
      change Rhat lam n m ((I.δ t : ℂ) : Sph) = ((I.γ (m • t) : ℂ) : Sph)
      rw [Rhat_coe (I.rays.ne_δ t), I.rays.R_δ])
    corner := fun j => Subtype.ext (by
      change ((I.γ _ : ℂ) : Sph) = ((I.δ _ : ℂ) : Sph)
      rw [ang, I.γ_ang, I.δ_ang, I.crit₀'])
    contact := by
      ext x
      rw [mem_inter_iff, hrγ, hrδ, hcrit, ← corollary_3_4 I.rays hlam hn hm I.range_γ I.range_δ I.G]; rfl
    pre_β := fun x => by rw [hrγ, hrγ, hrδ]; exact preimage_frontier_Bas hlam hn hm x
    R_g := fun j x => Subtype.ext (I.R_g j x x.2)
    cover := fun x => by
      obtain ⟨j, hj⟩ := I.cover x x.2
      exact ⟨j, Subtype.ext hj⟩
    inter := fun i j hij => by
      apply subset_antisymm
      · rintro x ⟨h1, h2⟩
        have := I.inter i j hij ⟨(hrg i x).1 h1, (hrg j x).1 h2⟩
        obtain ⟨p1, p2⟩ := this
        constructor
        · rcases p1 with p | p
          · exact Or.inl (Subtype.ext p)
          · exact Or.inr (Subtype.ext (by rw [mem_singleton_iff.1 p, ← I.γ_succ]))
        · rcases p2 with p | p
          · exact Or.inl (Subtype.ext p)
          · exact Or.inr (Subtype.ext (by rw [mem_singleton_iff.1 p, ← I.γ_succ]))
      · -- the corners `c_j`, `c_{j+1}` lie on `a_j ⊆ J_j`
        have key : ∀ (j) (x : Julia lam n m), x ∈ ({⟨(I.γ (I.θ₀ + ang (n + m) j) : Sph), hβ _⟩,
            ⟨(I.γ (I.θ₀ + ang (n + m) (j + 1)) : Sph), hβ _⟩} : Set (Julia lam n m)) →
            x ∈ range (fun y : Julia lam n m => (⟨I.g j y, hg j y y.2⟩ : Julia lam n m)) := by
          intro j x hx
          rw [hrg]
          have hN : (0 : ℝ) ≤ 1 / (n + m : ℕ) := by positivity
          have h := (I.arc_β j).symm.subset
          rcases hx with rfl | hx
          · exact (h ⟨0, ⟨le_rfl, hN⟩, by simp [ang]⟩).1
          · rw [mem_singleton_iff.1 hx]
            exact (h ⟨1 / (n + m : ℕ), ⟨hN, le_rfl⟩, by
              change ((I.γ _ : ℂ) : Sph) = ((I.γ _ : ℂ) : Sph)
              rw [I.γ_succ]⟩).1
        rintro x ⟨h1, h2⟩
        exact ⟨key i x h1, key j x h2⟩
    arc_β := fun j => by
      ext x
      rw [mem_inter_iff, hrg, hrγ, ← mem_inter_iff, I.arc_β]; constructor
      · rintro ⟨s, hs, h⟩; exact ⟨s, hs, Subtype.ext h⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
    arc_τ := fun j => by
      ext x
      rw [mem_inter_iff, hrg, hrδ, ← mem_inter_iff, I.arc_τ]; constructor
      · rintro ⟨s, hs, h⟩; exact ⟨s, hs, Subtype.ext h⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
    norel := fun k hk i => by
      rw [hcrit, hiter]
      rintro ⟨z, hz, h⟩
      have hJ : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m := fun c hc => by
        obtain ⟨j, rfl⟩ := (I.crit_eq hn).1 hc; exact hβ _
      exact lemma_2_8 hlam (by omega) hm hJ ((I.crit_eq hn).2 ⟨i, rfl⟩) hz hk h.symm }

end Input

end Gasket
