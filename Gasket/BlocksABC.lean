import Gasket.Contact
import Gasket.AngleData
import Gasket.Gamma

/-!
# Theorems A, B and C in blocks

`theoremA_c_block1` is Block 1 in the proof of Theorem A(c), and so on, each with the statement of the text. In the part on Theorem A `γ`, `δ` are curves with the
properties `RayData`: continuous, without the value `0`, with their four equations (Lemma 2.4) and with rays that do not cross (Lemma 3.2). In the parts on Theorems B and C the map is
given by its combinatorial data (`AngleData`, `GasketSystem`), which `model_G` constructs under hypothesis (G).
-/

namespace Gasket.BlocksABC

open Complex Function Set Polynomial

/-! ## Theorem A -/

section rays
variable {lam : ℂ} {n m : ℕ} {γ δ : UnitAddCircle → ℂ}

/-- an integer multiple of `1/N` which is not an integer is `r/N` with `0 < r < N` -/
theorem reduce {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : ¬(N : ℤ) ∣ k) :
    ∃ r : ℕ, 0 < r ∧ r < N ∧ ((k / N : ℝ) : UnitAddCircle) = ((r / N : ℝ) : UnitAddCircle) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h0 := Int.emod_nonneg k hN'.ne'
  have h1 := Int.emod_lt_of_pos k hN'
  have h2 : k % N ≠ 0 := fun h => hk (Int.dvd_of_emod_eq_zero h)
  refine ⟨(k % N).toNat, by omega, by omega, coe_eq_iff.2 ⟨k / N, ?_⟩⟩
  have h3 : (((k % N).toNat : ℕ) : ℝ) = ((k % N : ℤ) : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg h0)
  have h4 : (k : ℝ) = (k % N : ℤ) + N * (k / N : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv k N).symm
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [h3]; field_simp; linarith

theorem rot_δ' (h : RayData lam n m γ δ) (t : UnitAddCircle) :
    δ (t + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = (omega (n + m))⁻¹ * δ t := by
  have hω0 : omega (n + m) ≠ 0 := by unfold omega; exact exp_ne_zero _
  have := h.rot_δ (t + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle))
  rw [add_sub_cancel_right] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ hω0, one_mul]

/-- **A rotation moves every landing point** (Lemma 3.1) -/
theorem rotation_moves (h : RayData lam n m γ δ) (hN : 0 < n + m) {k : ℤ} (hk : ¬((n + m : ℕ) : ℤ) ∣ k) :
    (∀ θ, γ (θ + ((k / (n + m : ℕ) : ℝ) : UnitAddCircle)) ≠ γ θ) ∧ ∀ t, δ (t + ((k / (n + m : ℕ) : ℝ) : UnitAddCircle)) ≠ δ t := by
  obtain ⟨r, h0, h1, e⟩ := reduce hN hk
  have hω := omega_prim (N := n + m) (by omega)
  rw [e]
  exact ⟨no_rot hω h.ne_γ h.rot_γ h0 h1, no_rot hω.inv h.ne_δ (rot_δ' h) h0 h1⟩

/-- **Rays do not cross** (Lemma 3.2), for the landing points `Φ(e(-θ))` of the rays of the basin; `Linked` says that the four angles are different and that
`a'`, `b'` lie on different sides of `a`, `b`. -/
theorem rays_not_crossing {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {a b a' b' : UnitAddCircle}
    (hab : Φ (ee (-a)) = Φ (ee (-b))) (hab' : Φ (ee (-a')) = Φ (ee (-b'))) (hne : Φ (ee (-a)) ≠ Φ (ee (-a'))) : ¬Linked a b a' b' :=
  D.not_linked hS hlam hn hm hab hab' hne

/-- **Co-landing angles are close** (Lemma 3.3) -/
theorem partners_close (h : RayData lam n m γ δ) (hN : 2 ≤ n + m) :
    (∀ a b, γ a = γ b → ‖a - b‖ < 1 / (n + m : ℕ)) ∧ ∀ s t, δ s = δ t → ‖s - t‖ < 1 / (n + m : ℕ) := by
  have hω := omega_prim (N := n + m) (by omega)
  exact ⟨fun _ _ e => coland_close hN hω h.ne_γ h.rot_γ h.unl_γ e, fun _ _ e => coland_close hN hω.inv h.ne_δ (rot_δ' h) h.unl_δ e⟩

end rays

section angles
variable {N : ℕ} {γ : UnitAddCircle → ℂ}

/-- **Theorem A(a),(b), Block 1**, first half: if `d` is the distance of two partners, then so is `n d`. Here the pole is used. -/
theorem theoremA_ab_block1_step {n : ℕ} (hnN : n + 1 ≤ N) (hmul : ∀ a b, γ a = γ b → γ (n • a) = γ (n • b))
    (hclose : ∀ a b, γ a = γ b → ‖a - b‖ < 1 / N) {a b : UnitAddCircle} (hab : γ a = γ b) :
    ‖n • a - n • b‖ = n * ‖a - b‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnN' : (n : ℝ) + 1 ≤ N := by exact_mod_cast hnN
  have c1 := hclose _ _ hab
  have c2 := hclose _ _ (hmul _ _ hab)
  have h1 : (n : ℝ) * ‖a - b‖ ≤ n / N := by
    have := mul_le_mul_of_nonneg_left c1.le (Nat.cast_nonneg (α := ℝ) n)
    rwa [mul_one_div] at this
  have h2 : (n : ℝ) / N ≤ 1 - 1 / N := by rw [div_le_iff₀ hNpos]; field_simp; linarith
  have hNi : (0 : ℝ) < 1 / N := by positivity
  rw [← nsmul_sub] at c2 ⊢
  have e := norm_nsmul_eq (t := a - b) (n := n) (by linarith)
  rw [e] at c2 ⊢
  rcases min_lt_iff.1 c2 with h | h
  · exact min_eq_left (by linarith)
  · linarith

/-- the widest gap: `n d* ≤ d*` for the supremum `d*` of the distances of partners, so `d* = 0`. -/
theorem gap_closes {n : ℕ} (hn : 2 ≤ n) (hnN : n + 1 ≤ N) (hmul : ∀ a b, γ a = γ b → γ (n • a) = γ (n • b))
    (hclose : ∀ a b, γ a = γ b → ‖a - b‖ < 1 / N) : Injective γ := by
  set G : Set ℝ := {d | ∃ a b, γ a = γ b ∧ d = ‖a - b‖} with hG
  have hbdd : BddAbove G := ⟨1 / N, by rintro _ ⟨a, b, h, rfl⟩; exact (hclose a b h).le⟩
  have hne : G.Nonempty := ⟨_, 0, 0, rfl, rfl⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have step : ∀ d ∈ G, n * d ≤ sSup G := by
    rintro _ ⟨a, b, h, rfl⟩
    rw [← theoremA_ab_block1_step hnN hmul hclose h]
    exact le_csSup hbdd ⟨_, _, hmul _ _ h, rfl⟩
  have hsup : sSup G ≤ sSup G / n := csSup_le hne fun d hd => by
    rw [le_div_iff₀ (by linarith), mul_comm]; exact step d hd
  have h0 : sSup G ≤ 0 := by
    rw [le_div_iff₀ (by linarith)] at hsup
    by_contra h
    nlinarith [not_le.1 h]
  intro a b h
  have := (le_csSup hbdd ⟨a, b, h, rfl⟩).trans h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end angles

section contact
variable {lam : ℂ} {n m : ℕ} {γ δ : UnitAddCircle → ℂ}

/-- **Theorem A(a),(b), Block 1** (Rays of B do not land together) -/
theorem theoremA_ab_block1 (h : RayData lam n m γ δ) (hn : 2 ≤ n) (hm : 1 ≤ m) : Injective γ :=
  gap_closes (N := n + m) hn (by omega) (fun a b hab => by rw [← h.R_γ, ← h.R_γ, hab]) (partners_close h (by omega)).1

/-- **Theorem A(a),(b), Block 2** (Rays of T do not land together) -/
theorem theoremA_ab_block2 (h : RayData lam n m γ δ) (hn : 2 ≤ n) (hm : 1 ≤ m) : Injective δ :=
  injective_trap (N := n + m) hm (by omega) (theoremA_ab_block1 h hn hm) (fun a b hab => by rw [← h.R_δ, ← h.R_δ, hab]) (partners_close h (by omega)).2

/-- **Theorem A(a)** from the blocks -/
theorem theoremA_blocks {lam : ℂ} {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {γ δ : UnitAddCircle → ℂ}
    (h : RayData lam n m γ δ) : Topology.IsClosedEmbedding γ ∧ Topology.IsClosedEmbedding δ :=
  ⟨h.cont_γ.isClosedEmbedding (theoremA_ab_block1 h hn hm), h.cont_δ.isClosedEmbedding (theoremA_ab_block2 h hn hm)⟩

example : @theoremA_blocks = @theoremA := rfl

/-- The angles `θ` with `kθ = φ` are the `k` different angles `(φ + j)/k`; so the products in `theoremA_c_block1` run over the solutions of `nθ = φ` and `mt = φ`. -/
theorem solutions {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) :
    BijOn (fun j : Fin k => (((φ + j) / k : ℝ) : UnitAddCircle)) univ {θ | k • θ = (φ : UnitAddCircle)} :=
  ⟨fun j _ => nsmul_ang hk φ j, fun _ _ _ _ h => part_inj φ h, fun θ hθ => (exists_part hk φ θ hθ).imp fun _ h => ⟨mem_univ _, h.symm⟩⟩

variable (h : RayData lam n m γ δ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
  (hβ : range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m))
  (hτ : range (fun t => (δ t : Sph)) = frontier (Trap lam n m))

include h hlam hn hm hβ hτ in
/-- **Theorem A(c), Block 1** (The preimages of a point of β):
`z^N - γ(φ) z^m + λ = ∏_j (z - γ((φ+j)/n)) ∏_i (z - δ((φ+i)/m))` for all `φ` and `z`. -/
theorem theoremA_c_block1 (φ : ℝ) (z : ℂ) : z ^ (n + m) - γ (φ : UnitAddCircle) * z ^ m + lam =
    (∏ j : Fin n, (z - γ (((φ + j) / n : ℝ) : UnitAddCircle))) * ∏ i : Fin m, (z - δ (((φ + i) / m : ℝ) : UnitAddCircle)) := by
  have := congrArg (Polynomial.eval z) (factorization h hlam hn hm hβ hτ φ)
  rw [eval_P, eval_prod, Fintype.prod_sum_type] at this
  simp only [eval_sub, eval_X, eval_C, pt] at this
  rw [← this]; ring

include h hlam hn hm hβ hτ in
/-- **Theorem A(c), Block 2** (Common points are critical points): `β ∩ τ = {c ∈ Crit : R(c) ∈ β}`; this set is empty or all of `Crit`, and it is `Crit` if `Crit ⊆ β`. -/
theorem theoremA_c_block2 : frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' {c ∈ Crit lam n m | (R lam n m c : Sph) ∈ frontier (Bas lam n m)} ∧
    (frontier (Bas lam n m) ∩ frontier (Trap lam n m) = ∅ ∨ frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m) ∧
    ((∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) → frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m) := by
  have e := theoremA_c h hlam hn hm hβ hτ
  refine ⟨e, theoremA_dichotomy h hlam hn hm hβ hτ, fun hG => ?_⟩
  rw [e]
  refine congrArg _ (Subset.antisymm (fun c hc => hc.1) fun c hc => ⟨hc, ?_⟩)
  have h1 := hG c hc
  rw [← hβ] at h1 ⊢
  obtain ⟨θ, hθ⟩ := h1
  exact ⟨n • θ, congrArg _ (by rw [← h.R_γ, OnePoint.coe_injective hθ])⟩

include h hlam hn hm hβ hτ in
/-- **The product of all preimages**: the product of all preimages of `γ(φ)` does not depend on `φ`. -/
theorem product_preimages (φ : ℝ) : (∏ j : Fin n, γ (((φ + j) / n : ℝ) : UnitAddCircle)) *
    ∏ i : Fin m, δ (((φ + i) / m : ℝ) : UnitAddCircle) = (-1) ^ (n + m) * lam := by
  have := theoremA_c_block1 h hlam hn hm hβ hτ φ 0
  simp only [zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at this
  rw [zero_pow (by omega), zero_pow (by omega), mul_zero, sub_zero, zero_add] at this
  rw [this, pow_add]
  have e1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have e2 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(∏ j : Fin n, γ (((φ + j) / n : ℝ) : UnitAddCircle)) *
    ∏ i : Fin m, δ (((φ + i) / m : ℝ) : UnitAddCircle)) * ((-1 : ℂ) ^ m * (-1) ^ m * e1 + e2)

end contact

/-- The example `z² - (16/27)/z`: the equation `R(z) = 4/3` is `(z - 4/3)(z + 2/3)² = 0`. -/
example (z : ℂ) : z ^ 3 - 4 / 3 * z ^ 1 + (-16 / 27) = (z - 4 / 3) * (z + 2 / 3) ^ 2 := by ring

/-! ## Theorem B: corners -/

/-- **No critical point returns to `Crit`** (Lemma 2.8) -/
theorem crit_no_return {lam : ℂ} {n m : ℕ} (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) (hJ : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m)
    {c c' : ℂ} (hc : c ∈ Crit lam n m) (hc' : c' ∈ Crit lam n m) {k : ℕ} (hk : 1 ≤ k) : (Rhat lam n m)^[k] (c : Sph) ≠ (c' : Sph) :=
  lemma_2_8 hlam hn hm hJ hc hc' hk

/-- **Counting on a grid**: the arc of angular length `p/N` which starts at the angle `x`; its ends are `x` and `x + p/N`, and one of them is critical
if and only if the other one is. -/
theorem grid_count {N p : ℕ} [NeZero N] (hp : p < N) (x θ₀ : ℝ) (hx : ∀ k : ℤ, x ≠ θ₀ + k / N) :
    {i : ZMod N | ∃ s ∈ Icc (0 : ℝ) (1 / N),
      (θ₀ : UnitAddCircle) + ang N i = ((x + p * s : ℝ) : UnitAddCircle)}.ncard = p := window_count hp x θ₀ hx

section corners
variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

/-- the arc `a_j = J_j ∩ β` -/
def arcA (j : ZMod N) : Set J := range (A.g j) ∩ range A.γ
/-- the arc `e_j = J_j ∩ τ` -/
def arcE (j : ZMod N) : Set J := range (A.g j) ∩ range A.δ

theorem v_coe (j : ZMod N) : A.toSystem.v j = A.γ ((n * A.th j : ℝ) : UnitAddCircle) := by
  change A.R (A.γ (A.θ₀ + ang N j)) = _
  rw [A.R_γ, ← A.th_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul]

theorem v_succ (j : ZMod N) : A.toSystem.v (j + 1) = A.γ ((n * A.th j + n / N : ℝ) : UnitAddCircle) := by
  have e : ang N 1 = ((1 / N : ℝ) : UnitAddCircle) := by
    have := ang_intCast N 1
    rw [Int.cast_one, Int.cast_one] at this; exact this
  have := A.R_arc_β j (1 / N)
  rw [mul_one_div] at this
  rw [← this]; change A.R (A.γ (A.θ₀ + ang N (j + 1))) = _
  rw [ang_add, e, add_assoc]

/-- **The images of the arcs** (Lemma 4.1): `R` maps `a_j` onto an arc of `β` of angular length `n/N` and `e_j` onto an arc of angular length `m/N`; the two
images start at `v_j` in opposite directions, cover `β`, and meet exactly in `v_j` and `v_{j+1}`. On `a_j ∪ e_j` the map is injective, since it is on `J_j`. -/
theorem arc_images (j : ZMod N) :
    A.R '' arcA A j = (fun s : ℝ => A.γ ((n * A.th j + s : ℝ) : UnitAddCircle)) '' Icc 0 (n / N) ∧
    A.R '' arcE A j = (fun s : ℝ => A.γ ((n * A.th j - s : ℝ) : UnitAddCircle)) '' Icc 0 (m / N) ∧
    A.R '' arcA A j ∪ A.R '' arcE A j = range A.γ ∧
    A.R '' arcA A j ∩ A.R '' arcE A j = {A.toSystem.v j, A.toSystem.v (j + 1)} ∧ A.toSystem.v j ≠ A.toSystem.v (j + 1) ∧
    InjOn A.R (range (A.g j)) := by
  have hN := AngleData.N_pos (N := N)
  have hn : (0 : ℝ) < n := by have := A.hn; exact_mod_cast (by omega : 0 < n)
  have hm : (0 : ℝ) < m := by have := A.hm; exact_mod_cast (by omega : 0 < m)
  have hNr : (n : ℝ) / N + m / N = 1 := by rw [← add_div, div_eq_one_iff_eq hN.ne']; exact_mod_cast A.hN.symm
  have scale : ∀ (p : ℝ), 0 < p → ∀ (F : ℝ → J), (fun s => F (p * s)) '' Icc 0 (1 / (N : ℝ)) = F '' Icc 0 (p / N) := by
    intro p hp F
    ext y; constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
      exact ⟨p * s, ⟨by positivity, by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 hp.le⟩, rfl⟩
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
      refine ⟨s / p, ⟨by positivity, ?_⟩, by dsimp only; rw [mul_div_cancel₀ _ hp.ne']⟩
      rw [div_le_iff₀ hp]; calc s ≤ p / N := h1
        _ = 1 / N * p := by ring
  have h1 : A.R '' arcA A j = (fun s : ℝ => A.γ ((n * A.th j + s : ℝ) : UnitAddCircle)) '' Icc 0 (n / N) := by
    rw [arcA, A.arc_β, image_image, ← scale n hn]
    exact image_congr fun s _ => A.R_arc_β j s
  have h2 : A.R '' arcE A j = (fun s : ℝ => A.γ ((n * A.th j - s : ℝ) : UnitAddCircle)) '' Icc 0 (m / N) := by
    rw [arcE, A.arc_τ, image_image, ← scale m hm]
    exact image_congr fun s _ => A.R_arc_τ j s
  have hv : A.γ ((n * A.th j - m / N : ℝ) : UnitAddCircle) = A.toSystem.v (j + 1) := by
    rw [v_succ]; congr 1; exact coe_eq_iff.2 ⟨-1, by push_cast; linarith⟩
  refine ⟨h1, h2, ?_, ?_, fun e => ?_, fun x hx y hy e => ?_⟩
  · rw [h1, h2]
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨s, -, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨s, -, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨θ, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have f0 := Int.fract_nonneg (x - n * A.th j); have f1 := Int.fract_lt_one (x - n * A.th j)
      have f2 := Int.floor_add_fract (x - n * A.th j)
      by_cases hc : Int.fract (x - n * A.th j) ≤ n / N
      · left; refine ⟨_, ⟨f0, hc⟩, ?_⟩
        change A.γ _ = A.γ ((x : ℝ) : UnitAddCircle)
        congr 1; exact coe_eq_iff.2 ⟨-⌊x - n * A.th j⌋, by push_cast; linarith⟩
      · right; refine ⟨1 - Int.fract (x - n * A.th j), ⟨by linarith, by linarith [not_le.1 hc]⟩, ?_⟩
        change A.γ _ = A.γ ((x : ℝ) : UnitAddCircle)
        congr 1; exact coe_eq_iff.2 ⟨-⌊x - n * A.th j⌋ - 1, by push_cast; linarith⟩
  · rw [h1, h2]
    ext y; constructor
    · rintro ⟨⟨s, ⟨s0, s1⟩, rfl⟩, ⟨t, ⟨t0, t1⟩, e⟩⟩
      obtain ⟨z, hz⟩ := coe_eq_iff.1 (A.γ_inj e)
      have e1 : s + t = ((-z : ℤ) : ℝ) := by push_cast; linarith
      have z0 : (0 : ℤ) ≤ -z := by have : (0 : ℝ) ≤ ((-z : ℤ) : ℝ) := by rw [← e1]; linarith
                                   exact_mod_cast this
      have z1 : -z ≤ (1 : ℤ) := by have : ((-z : ℤ) : ℝ) ≤ 1 := by rw [← e1]; linarith
                                   exact_mod_cast this
      rcases (by omega : -z = 0 ∨ -z = 1) with h | h <;> rw [h] at e1 <;> push_cast at e1
      · left; have : s = 0 := by linarith
        subst this; dsimp only; rw [add_zero, v_coe]
      · right; have : s = n / N := by linarith
        subst this; rw [mem_singleton_iff, v_succ]
    · rintro (rfl | h)
      · exact ⟨⟨0, ⟨le_rfl, by positivity⟩, by dsimp only; rw [add_zero, v_coe]⟩, ⟨0, ⟨le_rfl, by positivity⟩, by dsimp only; rw [sub_zero, v_coe]⟩⟩
      · rw [mem_singleton_iff.1 h]
        exact ⟨⟨n / N, ⟨by positivity, le_rfl⟩, (v_succ A j).symm⟩, ⟨m / N, ⟨by positivity, le_rfl⟩, hv⟩⟩
  · rw [v_coe, v_succ] at e
    obtain ⟨z, hz⟩ := coe_eq_iff.1 (A.γ_inj e)
    have p1 : (0 : ℝ) < n / N := by positivity
    have p2 : (0 : ℝ) < m / N := by positivity
    have z0 : (-1 : ℝ) < z ∧ (z : ℝ) < 1 ∧ (z : ℝ) ≠ 0 := ⟨by linarith, by linarith, fun h => by rw [h] at hz; linarith⟩
    have z1 : -1 < z := by exact_mod_cast z0.1
    have z2 : z < 1 := by exact_mod_cast z0.2.1
    exact z0.2.2 (by rw [(by omega : z = 0)]; simp)
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    rw [A.R_g, A.R_g] at e; rw [e]

end corners

section corners
open GasketSystem
variable {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m)

theorem K_not_crit {w l} {x : J} (hx : x ∈ S.K (w ++ [l])) {B : Set J} (hB : x ∈ S.G w '' B) : x ∈ S.G w '' (B \ range S.c) := S.corners_interior w l hx hB

/-- **Corners at level one** (Lemma 4.3): `U_j` has `N` corners, the points of `g_j(Crit)`; exactly `n` of them lie on `β`, inside `a_j` (not at its ends), and exactly `m` on
`τ`, inside `e_j`. -/
theorem corners_one (j : ZMod N) : (S.g j '' range S.c).ncard = N ∧
    (S.g j '' range S.c ∩ ((range (S.g j) ∩ S.β) \ range S.c)).ncard = n ∧ (S.g j '' range S.c ∩ ((range (S.g j) ∩ S.τ) \ range S.c)).ncard = m ∧
    ∀ x ∈ S.g j '' range S.c, x ∈ S.β ∨ x ∈ S.τ := by
  have hK : S.K ([] ++ [j]) = S.g j '' range S.c := rfl
  have hb := S.theoremB_b [] j; have hc := S.theoremB_c [] j
  have hx : ∀ x ∈ S.g j '' range S.c, x ∉ range S.c := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := K_not_crit S (w := []) (l := j) hx (B := univ) ⟨x, mem_univ _, rfl⟩; exact hy.2
  have hβτ : ∀ x ∈ S.g j '' range S.c, x ∈ S.β ∨ x ∈ S.τ := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; rw [← S.pre_β, S.R_g]; exact S.c_mem_β i
  refine ⟨by rw [← hK, S.ncard_K], ?_, ?_, hβτ⟩
  · refine Eq.trans (congrArg ncard ?_) hc.1; rw [hK]; ext x; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h4 => h3 (by rw [← S.contact]; exact ⟨h2.2, h4⟩)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ⟨image_subset_range _ _ h1, (hβτ x h1).resolve_right h2⟩, hx x h1⟩
  · refine Eq.trans (congrArg ncard ?_) hb.1; rw [hK]; ext x; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ⟨image_subset_range _ _ h1, h2⟩, hx x h1⟩

/-- **Corners at all levels** (Theorem B): `U_{wl}` has `N` corners, the points of `G_{wl}(Crit)`. Exactly `m` of them lie on the boundary `G_w(τ)` of the parent, all inside
the edge `G_w(e_l)`. The other `n` lie on `β` or on the boundary of a component of depth less than `|w|`. -/
theorem corners_all (w : List (ZMod N)) (l : ZMod N) : (S.K (w ++ [l])).ncard = N ∧
    (S.K (w ++ [l]) ∩ S.bd (some w)).ncard = m ∧ S.K (w ++ [l]) ∩ S.bd (some w) ⊆ S.G w '' ((S.τ ∩ range (S.g l)) \ range S.c) ∧
    (S.K (w ++ [l]) \ S.bd (some w)).ncard = n ∧
    ∀ x ∈ S.K (w ++ [l]) \ S.bd (some w), x ∈ S.β ∨ ∃ u : List (ZMod N), u.length < w.length ∧ x ∈ S.bd (some u) := by
  have key : ∀ x ∈ S.K (w ++ [l]), x ∈ S.bd (some w) ↔ S.R^[w.length] x ∈ S.τ := by
    rintro _ ⟨y, -, rfl⟩
    rw [S.G_append]
    constructor
    · rintro ⟨z, hz, e⟩; rw [← e, S.R_iter_G]; exact hz
    · intro h; rw [S.R_iter_G] at h; exact ⟨_, h, rfl⟩
  have e1 : S.K (w ++ [l]) ∩ S.bd (some w) = S.K (w ++ [l]) ∩ {x | S.R^[w.length] x ∈ S.τ} := by
    ext x; constructor
    · rintro ⟨a, b⟩; exact ⟨a, (key x a).1 b⟩
    · rintro ⟨a, b⟩; exact ⟨a, (key x a).2 b⟩
  have e2 : S.K (w ++ [l]) \ S.bd (some w) = S.K (w ++ [l]) \ {x | S.R^[w.length] x ∈ S.τ} := by
    ext x; constructor
    · rintro ⟨a, b⟩; exact ⟨a, fun c => b ((key x a).2 c)⟩
    · rintro ⟨a, b⟩; exact ⟨a, fun c => b ((key x a).1 c)⟩
  have hb := S.theoremB_b w l; have hc := S.theoremB_c w l
  refine ⟨S.ncard_K _, by rw [e1]; exact hb.1, fun x hx => ?_, by rw [e2]; exact hc.1, fun x hx => ?_⟩
  · exact K_not_crit S hx.1 (hb.2 (e1 ▸ hx))
  · refine (hc.2.2 (e2 ▸ hx)).imp_right ?_
    rintro ⟨i, hi, h⟩
    obtain ⟨u, hu, e⟩ := S.G_cover i x
    exact ⟨u, by omega, ⟨_, h, e⟩⟩

end corners

/-! ## Theorem C -/

section contacts
open GasketSystem
variable {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m)

/-- **The critical time** (Theorem C): at most one iterate of a point is a critical point. -/
theorem critical_time {x : J} {i j : ℕ} (hi : S.R^[i] x ∈ range S.c) (hj : S.R^[j] x ∈ range S.c) : i = j := S.level_unique hi hj

/-- **Theorem C, Block 1**, different depths: at the time `|w|` the older curve has arrived at `β`, and `∂U_w` is just
arriving at `τ`. -/
theorem theoremC_block1_depths {E : Comp N} {w : List (ZMod N)} (h : dep E ≤ w.length) {x : J} (h1 : x ∈ S.bd E) (h2 : x ∈ S.bd (some w)) :
    S.R^[w.length] x ∈ range S.c := by
  have a : S.R^[w.length] x ∈ S.β := S.bd_subset h h1
  obtain ⟨y, hy, rfl⟩ := h2
  rw [S.R_iter_G] at a ⊢
  rw [← S.contact]; exact ⟨a, hy⟩

/-- **Theorem C, Block 1**, equal depths: components of equal depth do not touch. -/
theorem theoremC_block1_equal {w w' : List (ZMod N)} (hl : w.length = w'.length) (hne : w ≠ w') {x : J}
    (h1 : x ∈ S.bd (some w)) (h2 : x ∈ S.bd (some w')) : False := by
  induction w generalizing w' x with
  | nil => exact hne (List.length_eq_zero_iff.1 hl.symm).symm
  | cons l u ih =>
    cases w' with
    | nil => simp at hl
    | cons l' u' =>
      obtain ⟨y, hy, rfl⟩ := h1
      obtain ⟨y', hy', e⟩ := h2
      have hl' : u.length = u'.length := by simpa using hl
      by_cases hll : l = l'
      · subst hll
        refine ih hl' (fun h => hne (h ▸ rfl)) ⟨y, hy, rfl⟩ ⟨y', hy', ?_⟩
        have := congrArg S.R e
        rwa [G_cons, G_cons, S.R_g, S.R_g] at this
      · -- the point lies in two sectors, so it is critical; its iterates stay on `β`, but one of them lies on `τ`
        have c0 : S.G (l :: u) y ∈ range S.c := S.inter_crit hll ⟨_, rfl⟩ ⟨S.G u' y', e⟩
        have hβ : S.R^[(l :: u).length] (S.G (l :: u) y) ∈ S.β := by
          obtain ⟨i, hi⟩ := c0
          rw [← hi]; exact S.R_iter_β (S.c_mem_β i) _
        have c1 : S.R^[(l :: u).length] (S.G (l :: u) y) ∈ range S.c := by
          rw [← S.contact]; exact ⟨hβ, by rw [S.R_iter_G]; exact hy⟩
        have := critical_time S (i := 0) c0 c1
        simp at this

/-- **Theorem C, Block 1** (Contacts are corners of the younger component): two different components with a common boundary point `x` have different depths, and the critical time of `x` is the
depth of the younger one. Here `dep` is the depth plus `1`: `0` for `B`, and `|w| + 1` for `U_w`. -/
theorem theoremC_block1 {E E' : Comp N} (hne : E ≠ E') {x} (h1 : x ∈ S.bd E) (h2 : x ∈ S.bd E') :
    dep E ≠ dep E' ∧ ∃ k, k + 1 = max (dep E) (dep E') ∧ S.R^[k] x ∈ range S.c := by
  have hd : dep E ≠ dep E' := by
    intro hd
    cases E with
    | none => cases E' with
      | none => exact hne rfl
      | some w => simp [dep] at hd
    | some w => cases E' with
      | none => simp [dep] at hd
      | some w' => exact theoremC_block1_equal S (by simpa [dep] using hd) (fun h => hne (by rw [h])) h1 h2
  refine ⟨hd, ?_⟩
  rcases lt_or_gt_of_ne hd with h | h
  · cases E' with
    | none => simp [dep] at h
    | some w => exact ⟨w.length, by rw [max_eq_right h.le]; rfl, theoremC_block1_depths S (Nat.lt_succ_iff.1 h) h1 h2⟩
  · cases E with
    | none => simp [dep] at h
    | some w => exact ⟨w.length, by rw [max_eq_left h.le]; rfl, theoremC_block1_depths S (Nat.lt_succ_iff.1 h) h2 h1⟩

/-- **Theorem C, Block 2** (No point on three boundaries) -/
theorem theoremC_block2 {E₁ E₂ E₃ : Comp N} (h12 : E₁ ≠ E₂) (h13 : E₁ ≠ E₃) (h23 : E₂ ≠ E₃) {x}
    (h1 : x ∈ S.bd E₁) (h2 : x ∈ S.bd E₂) (h3 : x ∈ S.bd E₃) : False := by
  obtain ⟨d12, a, ha, ha'⟩ := theoremC_block1 S h12 h1 h2
  obtain ⟨d13, b, hb, hb'⟩ := theoremC_block1 S h13 h1 h3
  obtain ⟨d23, e, he, he'⟩ := theoremC_block1 S h23 h2 h3
  have := critical_time S ha' hb'
  have := critical_time S ha' he'
  omega

/-- **Theorem C, Block 3** (Contact numbers): all contact sets are finite; `N` for the pair `B, T`; `m` for a component and its parent; at most `n` for any other two components; and `B, T` is the only
pair with `N` contacts, because `max n m < N`. -/
theorem theoremC_block3 : (∀ E E' : Comp N, E ≠ E' → (S.bd E ∩ S.bd E').Finite) ∧ S.cn none (some []) = N ∧ (∀ w l, S.cn (some w) (some (w ++ [l])) = m) ∧
    (∀ E E' : Comp N, E ≠ E' → ¬(E = none ∧ E' = some []) → ¬(E = some [] ∧ E' = none) → (∀ w l, ¬(E = some w ∧ E' = some (w ++ [l]))) →
      (∀ w l, ¬(E' = some w ∧ E = some (w ++ [l]))) → S.cn E E' ≤ n) ∧
    max n m < N ∧ ∀ E E' : Comp N, E ≠ E' → (S.cn E E' = N ↔ (E = none ∧ E' = some []) ∨ (E = some [] ∧ E' = none)) := by
  have half : ∀ E E' : Comp N, dep E ≤ dep E' → E ≠ E' → ¬(E = none ∧ E' = some []) → (∀ w l, ¬(E = some w ∧ E' = some (w ++ [l]))) → S.cn E E' ≤ n := by
    intro E E' hd hne h1 h2
    cases E' with
    | none => cases E with
      | none => exact absurd rfl hne
      | some w => simp [dep] at hd
    | some w' =>
      obtain rfl | ⟨w, l, hwl⟩ := w'.eq_nil_or_concat
      · cases E with
        | none => exact absurd ⟨rfl, rfl⟩ h1
        | some w =>
          have h0 : w.length + 1 ≤ 0 + 1 := hd
          exact absurd (by rw [List.length_eq_zero_iff.1 (by omega : w.length = 0)]) hne
      · replace hwl : w' = w ++ [l] := by simpa using hwl
        subst hwl
        by_cases hw : dep E ≤ w.length + 1
        · have h3 : E ≠ some w := fun e => h2 w l ⟨e, rfl⟩
          exact S.cn_other h3 hw
        · have he : dep E = dep (some (w ++ [l])) := by
            have h0 : dep (some (w ++ [l])) = w.length + 1 + 1 := by simp [dep]
            omega
          have : S.bd E ∩ S.bd (some (w ++ [l])) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; rintro x ⟨a, b⟩; exact (theoremC_block1 S hne a b).1 he
          rw [cn, this, ncard_empty]; exact Nat.zero_le _
  have fin : ∀ E E' : Comp N, dep E ≤ dep E' → E ≠ E' → (S.bd E ∩ S.bd E').Finite := by
    intro E E' hd hne
    cases E' with
    | none => cases E with
      | none => exact absurd rfl hne
      | some w => simp [dep] at hd
    | some w =>
      by_cases hw : dep E ≤ w.length
      · exact (S.K_finite w).subset (S.contacts_corners hw)
      · refine finite_empty.subset fun x hx => (theoremC_block1 S hne hx.1 hx.2).1 ?_
        have h0 : dep (some w) = w.length + 1 := rfl
        omega
  refine ⟨fun E E' hne => (le_total (dep E) (dep E')).elim (fun h => fin E E' h hne) (fun h => inter_comm _ _ ▸ fin E' E h hne.symm),
    S.cn_B_T, S.cn_parent, fun E E' hne h1 h2 h3 h4 => ?_, S.max_lt_N, fun E E' hne => ⟨fun h => ?_, ?_⟩⟩
  · rcases le_total (dep E) (dep E') with h | h
    · exact half E E' h hne h1 h3
    · rw [S.cn_comm]; exact half E' E h hne.symm (fun h => h2 ⟨h.2, h.1⟩) h4
  · by_contra hc; push Not at hc
    have := S.cn_le hne (fun h => hc.1 h.1 h.2) (fun h => hc.2 h.1 h.2)
    have := S.max_lt_N; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact S.cn_B_T
    · rw [S.cn_comm]; exact S.cn_B_T

/-- **Theorem C, Block 4** (The contact graph is connected) -/
theorem theoremC_block4 (E : Comp N) : Relation.ReflTransGen (fun E E' => E ≠ E' ∧ (S.bd E ∩ S.bd E').Nonempty) none E :=
  S.contact_graph_connected E

end contacts

end Gasket.BlocksABC
