import Gasket.Algorithm

/-!
# Example 7.2: the addresses for `z² - 16/(27 z)`
-/

namespace Gasket

open Function Set Topology Complex
open GasketSystem hiding X
open OnePoint hiding some

/-- the sectors can be numbered such that any given critical angle becomes `θ₀` -/
theorem Sectors.renumber {lam : ℂ} {n m : ℕ} [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ θ₁ : ℝ} (T : Sectors lam n m Φ b θ₀)
    (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies) (h : gam Φ (θ₁ : UnitAddCircle) ∈ Crit lam n m) :
    ∃ r, Sectors lam n m Φ (fun j => b (j + r)) θ₁ := by
  obtain ⟨r, hr⟩ := (D.crit_iff hlam hn hm T.crit₀ _).1 h
  have hr' : (θ₁ : UnitAddCircle) = θ₀ + ang (n + m) r := D.gam_inj hlam hn hm hS hr
  refine ⟨r, ⟨⟨fun j => T.cont _, fun j => T.ne _, fun j => T.R_b _, fun j y hy => ?_, fun y hy => ?_⟩, h, fun j s hs => ?_⟩⟩
  · rw [add_right_comm]; exact T.rot _ y hy
  · rw [T.fact y hy]; exact (Fintype.prod_equiv (Equiv.addRight r) _ _ fun j => rfl).symm
  · have := T.arc (j + r) s hs
    rw [ang_add] at this
    rw [hr', show (θ₀ : UnitAddCircle) + ang (n + m) r + ang (n + m) j = θ₀ + (ang (n + m) j + ang (n + m) r) by abel]
    exact this

/-- the three itineraries `ξ₀ = 0101…`, `ξ₁ = 222…`, `ξ₂ = 1010…` -/
def xi72 : ZMod 3 → ℕ → ZMod 3
  | 0, k => if k % 2 = 0 then 0 else 1
  | 1, _ => 2
  | 2, k => if k % 2 = 0 then 1 else 0

/-- **Example 7.2** for angle data with `n = 2`, `m = 1`, `θ₀ = 1/6` -/
theorem addr72 {J : Type*} (A : AngleData J 3 2 1) (h : A.θ₀ = 1 / 6) (j : ZMod 3) : A.toSystem.IsAddr (xi72 j) (A.toSystem.v j) := by
  -- the points `γ(1/3)`, `γ(2/3)`, `γ(0)` with their pieces
  have a0 : ang 3 0 = ((0 : ℝ) : UnitAddCircle) := by simp [ang]
  have a1 : ang 3 1 = ((1 / 3 : ℝ) : UnitAddCircle) := by rw [ang_one' 3]; norm_num
  have a2 : ang 3 2 = ((2 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (2 : ZMod 3) = 1 + 1 from rfl, ang_add, a1, ← AddCircle.coe_add]; norm_num
  have mem : ∀ (l : ZMod 3) (a x : ℝ) (z : ℤ), ang 3 l = (a : UnitAddCircle) → x = 1 / 6 + a + 1 / 6 + z → A.γ (x : UnitAddCircle) ∈ range (A.toSystem.g l) := by
    intro l a x z hl hx
    have h1 : A.γ (A.θ₀ + ang 3 l + ((1 / 6 : ℝ) : UnitAddCircle)) ∈ range (A.g l) ∩ range A.γ := by
      rw [A.arc_β]; exact ⟨1 / 6, ⟨by norm_num, by norm_num⟩, rfl⟩
    have h2 : (x : UnitAddCircle) = A.θ₀ + ang 3 l + ((1 / 6 : ℝ) : UnitAddCircle) := by
      rw [hl, h, ← AddCircle.coe_add, ← AddCircle.coe_add, coe_eq_iff]; exact ⟨z, by rw [hx]⟩
    rw [h2]; exact h1.1
  have p1 : A.γ ((1 / 3 : ℝ) : UnitAddCircle) ∈ range (A.toSystem.g 0) := mem 0 0 _ 0 a0 (by norm_num)
  have p2 : A.γ ((2 / 3 : ℝ) : UnitAddCircle) ∈ range (A.toSystem.g 1) := mem 1 _ _ 0 a1 (by norm_num)
  have p0 : A.γ ((0 : ℝ) : UnitAddCircle) ∈ range (A.toSystem.g 2) := mem 2 _ _ (-1) a2 (by norm_num)
  have dbl : ∀ x y : ℝ, (∃ z : ℤ, 2 * x = y + z) → A.toSystem.R (A.γ (x : UnitAddCircle)) = A.γ (y : UnitAddCircle) := by
    rintro x y ⟨z, hz⟩
    change A.R _ = _
    rw [A.R_γ]; congr 1
    rw [← AddCircle.coe_nsmul, coe_eq_iff]; exact ⟨z, by rw [nsmul_eq_mul]; push_cast; linarith⟩
  have r1 : A.toSystem.R (A.γ ((1 / 3 : ℝ) : UnitAddCircle)) = A.γ ((2 / 3 : ℝ) : UnitAddCircle) := dbl _ _ ⟨0, by norm_num⟩
  have r2 : A.toSystem.R (A.γ ((2 / 3 : ℝ) : UnitAddCircle)) = A.γ ((1 / 3 : ℝ) : UnitAddCircle) := dbl _ _ ⟨1, by norm_num⟩
  have r0 : A.toSystem.R (A.γ ((0 : ℝ) : UnitAddCircle)) = A.γ ((0 : ℝ) : UnitAddCircle) := dbl _ _ ⟨0, by norm_num⟩
  have s0 : sh (xi72 0) = xi72 2 := by
    funext k; change (if (k + 1) % 2 = 0 then (0 : ZMod 3) else 1) = if k % 2 = 0 then 1 else 0
    split_ifs <;> first | rfl | omega
  have s2 : sh (xi72 2) = xi72 0 := by
    funext k; change (if (k + 1) % 2 = 0 then (1 : ZMod 3) else 0) = if k % 2 = 0 then 0 else 1
    split_ifs <;> first | rfl | omega
  have key : ∀ k, A.γ ((1 / 3 : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G (pre (xi72 0) k)) ∧
      A.γ ((2 / 3 : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G (pre (xi72 2) k)) ∧ A.γ ((0 : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G (pre (xi72 1) k)) := by
    intro k
    induction k with
    | zero => exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    | succ k ih =>
      have step : ∀ (l : ZMod 3) (w : List (ZMod 3)) (x : J), x ∈ range (A.toSystem.g l) → A.toSystem.R x ∈ range (A.toSystem.G w) →
          x ∈ range (A.toSystem.G (l :: w)) := by
        rintro l w x h1 ⟨y, hy⟩
        exact ⟨y, by rw [G_cons, hy, g_R h1]⟩
      refine ⟨step 0 _ _ p1 ?_, step 1 _ _ p2 ?_, step 2 _ _ p0 ?_⟩
      · rw [r1, s0]; exact ih.2.1
      · rw [r2, s2]; exact ih.1
      · rw [r0]; exact ih.2.2
  have hv : ∀ j, A.toSystem.v j = A.toSystem.R (A.γ (A.θ₀ + ang 3 j)) := fun j => rfl
  fin_cases j
  · change A.toSystem.IsAddr (xi72 0) (A.toSystem.v 0)
    rw [hv, a0, h, ← AddCircle.coe_add, dbl _ (1 / 3) ⟨0, by norm_num⟩]; exact fun k => (key k).1
  · change A.toSystem.IsAddr (xi72 1) (A.toSystem.v 1)
    rw [hv, a1, h, ← AddCircle.coe_add, dbl _ 0 ⟨1, by norm_num⟩]; exact fun k => (key k).2.2
  · change A.toSystem.IsAddr (xi72 2) (A.toSystem.v 2)
    rw [hv, a2, h, ← AddCircle.coe_add, dbl _ (2 / 3) ⟨1, by norm_num⟩]; exact fun k => (key k).2.1

/-- **Example 7.2**: for `z² - 16/(27 z)` the critical angles are `1/6, 1/2, 5/6`; with this numbering the critical values have the addresses
`ξ₀ = 0101…`, `ξ₁ = 222…`, `ξ₂ = 1010…`; and `J` is the quotient of the space `Σ₃` of all sequences by the identifications `p 0 ξ₁ ~ p 1 ξ₁`,
`p 1 ξ₂ ~ p 2 ξ₂`, `p 2 ξ₀ ~ p 0 ξ₀`, where `p` runs through all words. -/
theorem example_7_2 (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) [TopologicalSpace (ZMod 3)] [DiscreteTopology (ZMod 3)] :
    IsMS (-16 / 27) 2 1 ∧ ∃ Φ : ℂ → Sph, HolCoord (-16 / 27) 2 1 Φ ∧
      Crit (-16 / 27) 2 1 = {gam Φ ((1 / 6 : ℝ) : UnitAddCircle), gam Φ ((1 / 2 : ℝ) : UnitAddCircle), gam Φ ((5 / 6 : ℝ) : UnitAddCircle)} ∧
      ∃ π : (ℕ → ZMod 3) → Julia (-16 / 27) 2 1, Continuous π ∧ Surjective π ∧ IsQuotientMap π ∧
        (∀ s, (π (sh s) : Sph) = Rhat (-16 / 27) 2 1 (π s)) ∧
        (π (xi72 0) : Sph) = gam Φ ((2 * (1 / 6) : ℝ) : UnitAddCircle) ∧ (π (xi72 1) : Sph) = gam Φ ((2 * (1 / 2) : ℝ) : UnitAddCircle) ∧
        (π (xi72 2) : Sph) = gam Φ ((2 * (5 / 6) : ℝ) : UnitAddCircle) ∧
        ∀ s t, π s = π t ↔ s = t ∨ ∃ (p : List (ZMod 3)) (j : ZMod 3), (s = app p (scons j (xi72 (j + 1))) ∧ t = app p (scons (j + 1) (xi72 (j + 1)))) ∨
          (t = app p (scons j (xi72 (j + 1))) ∧ s = app p (scons (j + 1) (xi72 (j + 1)))) := by
  have hl : ((lamstar (2 * 1) 1 (by omega) (by norm_num) : ℝ) : ℂ) = -16 / 27 := by
    have := lamstar_2_1
    rw [show lamstar (2 * 1) 1 (by omega) (by norm_num) = lamstar 2 1 (by norm_num) (by norm_num) from rfl, this]; push_cast; rfl
  obtain ⟨Φ, p, E, -, -, -, hc, -⟩ := real_angles hB hS hM hNI (q := 1) (m := 1) le_rfl le_rfl
  have hMS : IsMS ((lamstar (2 * 1) 1 (by omega) (by norm_num) : ℝ) : ℂ) (2 * 1) 1 := isMS_lamstar (by omega) (even_two_mul 1) le_rfl
  rw [hl] at hc hMS
  replace E : HolCoord (-16 / 27) 2 1 Φ := hl ▸ E
  replace hMS : IsMS (-16 / 27) 2 1 := hMS
  have hc' : gam Φ ((1 / 6 : ℝ) : UnitAddCircle) ∈ Crit (-16 / 27) 2 1 := by
    have e : (1 / (2 * (2 * 1 + 1 : ℕ)) : ℝ) = 1 / 6 := by norm_num
    rw [e] at hc; exact hc
  have hlam : (-16 / 27 : ℂ) ≠ 0 := by norm_num
  have : NeZero (2 + 1) := ⟨by norm_num⟩
  have D := E.toDiscCoord
  obtain ⟨b, θ₀, T₀⟩ := D.exists_sectors hlam le_rfl le_rfl hS hMS.crit
  obtain ⟨r, T⟩ := T₀.renumber D hlam le_rfl le_rfl hS hc'
  let I := T.input D hlam le_rfl le_rfl hS hMS.crit
  let A : AngleData (Julia (-16 / 27) 2 1) 3 2 1 := I.toAngleData hlam le_rfl le_rfl
  have P := T.planeInput D hlam le_rfl le_rfl hS hMS.crit
  have Z := T.shrink D hlam le_rfl le_rfl hS hMS.crit hM hNI hMS.fin
  have H := I.plane hlam le_rfl le_rfl P
  have hsh : Shrinks A.toSystem := ⟨H.hg, H.hR, Z⟩
  have had := addr72 A rfl
  have a0 : ang 3 0 = ((0 : ℝ) : UnitAddCircle) := by simp [ang]
  have a1 : ang 3 1 = ((1 / 3 : ℝ) : UnitAddCircle) := by rw [ang_one' 3]; norm_num
  have a2 : ang 3 2 = ((2 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (2 : ZMod 3) = 1 + 1 from rfl, ang_add, a1, ← AddCircle.coe_add]; norm_num
  have hval : ∀ (j : ZMod 3) (x : ℝ), ((1 / 6 : ℝ) : UnitAddCircle) + ang 3 j = (x : UnitAddCircle) →
      ((pi hsh (xi72 j) : Julia (-16 / 27) 2 1) : Sph) = gam Φ ((2 * x : ℝ) : UnitAddCircle) := by
    intro j x hx
    rw [(pi_eq_iff hsh).2 (had j)]
    have h1 : A.toSystem.v j = A.γ (2 • (((1 / 6 : ℝ) : UnitAddCircle) + ang 3 j)) := A.R_γ _
    rw [h1, hx, ← AddCircle.coe_nsmul, nsmul_eq_mul]; rfl
  refine ⟨hMS, Φ, E, ?_, pi hsh, pi_continuous hsh, pi_surjective hsh, (pi_continuous hsh).isClosedMap.isQuotientMap (pi_continuous hsh) (pi_surjective hsh),
    fun s => by rw [← R_pi hsh]; rfl, hval 0 _ (by rw [a0, ← AddCircle.coe_add, add_zero]), hval 1 _ (by rw [a1, ← AddCircle.coe_add]; norm_num),
    hval 2 _ (by rw [a2, ← AddCircle.coe_add]; norm_num), pi_eq_pi_iff hsh had⟩
  have b1 : ((1 / 6 : ℝ) : UnitAddCircle) + ang (2 + 1) 0 = ((1 / 6 : ℝ) : UnitAddCircle) := by
    change _ + ang 3 0 = _; rw [a0, ← AddCircle.coe_add, add_zero]
  have b2 : ((1 / 6 : ℝ) : UnitAddCircle) + ang (2 + 1) 1 = ((1 / 2 : ℝ) : UnitAddCircle) := by
    change _ + ang 3 1 = _; rw [a1, ← AddCircle.coe_add]; norm_num
  have b3 : ((1 / 6 : ℝ) : UnitAddCircle) + ang (2 + 1) 2 = ((5 / 6 : ℝ) : UnitAddCircle) := by
    change _ + ang 3 2 = _; rw [a2, ← AddCircle.coe_add]; norm_num
  ext z
  rw [D.crit_iff hlam le_rfl le_rfl hc' z]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl (congrArg _ b1)
    · exact Or.inr (Or.inl (congrArg _ b2))
    · exact Or.inr (Or.inr (congrArg _ b3))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, congrArg _ b1.symm⟩
    · exact ⟨1, congrArg _ b2.symm⟩
    · exact ⟨2, congrArg _ b3.symm⟩

end Gasket
