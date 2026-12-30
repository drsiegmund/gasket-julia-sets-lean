import Gasket.Arcs
import Gasket.TheoremDb

/-!
# From the angles to the corners: Theorem A + Proposition 4.2 ⇒ `GasketSystem`

`AngleData` contains the statements of Theorem A, Corollary 3.4, Lemma 2.8 and Proposition 4.2 themselves. The counts in
Lemma 4.3, formula (6.1) and the arcs needed for Theorem D(c) are *derived* here.
-/

namespace Gasket

open Function Set

/-- `j ↦ j/N`, `ℤ/N → 𝕋` -/
noncomputable def ang (N : ℕ) [NeZero N] (j : ZMod N) : UnitAddCircle := ((j.val / N : ℝ) : UnitAddCircle)

theorem coe_eq_iff {x y : ℝ} : (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ z : ℤ, x = y + z := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩; simp at hz; linarith
  · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩; simp; linarith

theorem ang_intCast (N : ℕ) [NeZero N] (k : ℤ) : ang N (k : ZMod N) = ((k / N : ℝ) : UnitAddCircle) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [ang, coe_eq_iff]
  have h : (((k : ZMod N).val : ℤ) : ZMod N) = (k : ZMod N) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨q, hq⟩ := h
  refine ⟨-q, ?_⟩
  have : (k : ℝ) - ((k : ZMod N).val : ℝ) = N * q := by exact_mod_cast hq
  push_cast; field_simp; linarith

theorem ang_add (N : ℕ) [NeZero N] (i j : ZMod N) : ang N (i + j) = ang N i + ang N j := by
  have hi : ((i.val : ℤ) : ZMod N) = i := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hj : ((j.val : ℤ) : ZMod N) = j := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hi, ← hj, ← Int.cast_add, ang_intCast, ang_intCast, ang_intCast, ← AddCircle.coe_add]
  congr 1; push_cast; ring

theorem ang_injective (N : ℕ) [NeZero N] : Injective (ang N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  intro i j h
  rw [ang, ang, coe_eq_iff] at h
  obtain ⟨z, hz⟩ := h
  have h1 : (i.val : ℤ) = j.val + N * z := by
    have : (i.val : ℝ) = j.val + N * z := by field_simp at hz; linarith
    exact_mod_cast this
  have : ((i.val : ℤ) : ZMod N) = ((j.val : ℤ) : ZMod N) := by rw [h1]; push_cast; simp
  rwa [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this

/-- The critical angles in an arc of angular length `p/N` starting at `x`, where `x` is not a critical angle: there are
exactly `p` of them. -/
theorem window_count {N p : ℕ} [NeZero N] (hp : p < N) (x θ₀ : ℝ) (hx : ∀ k : ℤ, x ≠ θ₀ + k / N) :
    {i : ZMod N | ∃ s ∈ Icc (0 : ℝ) (1 / N),
      (θ₀ : UnitAddCircle) + ang N i = ((x + p * s : ℝ) : UnitAddCircle)}.ncard = p := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have e : {i : ZMod N | ∃ s ∈ Icc (0 : ℝ) (1 / N),
      (θ₀ : UnitAddCircle) + ang N i = ((x + p * s : ℝ) : UnitAddCircle)}
      = (fun k : ℤ => (k : ZMod N)) '' {k : ℤ | x < θ₀ + k / N ∧ θ₀ + (k : ℝ) / N < x + p / N} := by
    ext i; constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, h⟩
      rw [ang, ← AddCircle.coe_add, coe_eq_iff] at h
      obtain ⟨z, hz⟩ := h
      refine ⟨i.val - z * N, ⟨?_, ?_⟩, ?_⟩
      · have h1 : θ₀ + ((i.val - z * N : ℤ) : ℝ) / N = x + p * s := by push_cast; field_simp at hz ⊢; linarith
        rw [h1]
        refine lt_of_le_of_ne (by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) ?_
        intro h2; exact hx (i.val - z * N) (by rw [h1, ← h2])
      · have h1 : θ₀ + ((i.val - z * N : ℤ) : ℝ) / N = x + p * s := by push_cast; field_simp at hz ⊢; linarith
        rw [h1]
        have h3 : (p : ℝ) * s ≤ p / N := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg p)
        refine lt_of_le_of_ne (by linarith) ?_
        intro h2
        apply hx (i.val - z * N - p)
        push_cast at h1 ⊢
        rw [h2] at h1
        field_simp at h1 ⊢; linarith
      · push_cast; simp
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      have hp0 : (0 : ℝ) < p := by
        by_contra h
        have : (p : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg p)
        rw [this, zero_div, add_zero] at h2; linarith
      refine ⟨(θ₀ + k / N - x) / p, ⟨by apply div_nonneg <;> linarith, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hp0]; have : 1 / (N : ℝ) * p = p / N := by ring
        rw [this]; linarith
      · rw [ang_intCast, ← AddCircle.coe_add]; congr 1; field_simp; ring
  have hinj : InjOn (fun k : ℤ => (k : ZMod N)) {k : ℤ | x < θ₀ + k / N ∧ θ₀ + (k : ℝ) / N < x + p / N} := by
    rintro k ⟨h1, h2⟩ k' ⟨h1', h2'⟩ h
    change (k : ZMod N) = (k' : ZMod N) at h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨q, hq⟩ := h
    have hqr : (k' : ℝ) - k = N * q := by exact_mod_cast hq
    have hpN : (p : ℝ) < N := by exact_mod_cast hp
    have a1 : (k' : ℝ) - k < N := by
      have : (k' : ℝ) / N - k / N < p / N := by linarith
      rw [← sub_div, div_lt_div_iff_of_pos_right hN] at this; linarith
    have a2 : (k : ℝ) - k' < N := by
      have : (k : ℝ) / N - k' / N < p / N := by linarith
      rw [← sub_div, div_lt_div_iff_of_pos_right hN] at this; linarith
    have q1 : (q : ℝ) < 1 := by rw [hqr] at a1; nlinarith
    have q2 : (-1 : ℝ) < q := by nlinarith
    have q1' : q < 1 := by exact_mod_cast q1
    have q2' : -1 < q := by exact_mod_cast q2
    have : q = 0 := by omega
    subst this; simp at hq; omega
  rw [e, hinj.ncard_image, count_interval (Nat.pos_of_ne_zero (NeZero.ne N)) x θ₀ hx]

/-- The statements of Theorem A, Corollary 3.4, Lemma 2.8 and Proposition 4.2, restricted to the Julia set `J`.
The critical points are `c_j = γ(θ₀ + j/N) = δ(t₀ - j/N)`. -/
structure AngleData (J : Type*) (N n m : ℕ) [NeZero N] where
  hn : 2 ≤ n
  hm : 1 ≤ m
  hN : N = n + m
  R : J → J
  g : ZMod N → J → J
  γ : UnitAddCircle → J
  δ : UnitAddCircle → J
  θ₀ : ℝ
  t₀ : ℝ
  /-- Theorem A(a) -/
  γ_inj : Injective γ
  δ_inj : Injective δ
  /-- (2.3), (2.4) -/
  R_γ : ∀ θ, R (γ θ) = γ (n • θ)
  R_δ : ∀ t, R (δ t) = γ (m • t)
  /-- `c_j = γ(θ_j) = δ(t_j)` with `θ_j = θ₀ + j/N`, `t_j = t₀ - j/N` -/
  corner : ∀ j, γ ((θ₀ : UnitAddCircle) + ang N j) = δ ((t₀ : UnitAddCircle) - ang N j)
  /-- Corollary 3.4: `β ∩ τ = Crit` -/
  contact : range γ ∩ range δ = range fun j => γ ((θ₀ : UnitAddCircle) + ang N j)
  /-- Proposition 4.2(a) -/
  pre_β : ∀ x, R x ∈ range γ ↔ x ∈ range γ ∨ x ∈ range δ
  /-- Proposition 4.2(b) -/
  R_g : ∀ j x, R (g j x) = x
  /-- Proposition 4.2(d) -/
  cover : ∀ x, ∃ j, g j (R x) = x
  inter : ∀ i j, i ≠ j → range (g i) ∩ range (g j)
    = {γ (θ₀ + ang N i), γ (θ₀ + ang N (i + 1))} ∩ {γ (θ₀ + ang N j), γ (θ₀ + ang N (j + 1))}
  /-- Proposition 4.2(c): `J_j ∩ β = a_j = γ([θ_j, θ_{j+1}])` -/
  arc_β : ∀ j, range (g j) ∩ range γ = (fun s : ℝ => γ (θ₀ + ang N j + (s : UnitAddCircle))) '' Icc 0 (1 / N)
  /-- Proposition 4.2(c): `J_j ∩ τ = e_j = δ([t_{j+1}, t_j])` -/
  arc_τ : ∀ j, range (g j) ∩ range δ = (fun s : ℝ => δ (t₀ - ang N j - (s : UnitAddCircle))) '' Icc 0 (1 / N)
  /-- Lemma 2.8 -/
  norel : ∀ k, 1 ≤ k → ∀ i, R^[k] (γ (θ₀ + ang N i)) ∉ range fun j => γ ((θ₀ : UnitAddCircle) + ang N j)

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

/-- the critical points -/
noncomputable def c (j : ZMod N) : J := A.γ (A.θ₀ + ang N j)

/-- a real representative of the critical angle `θ_j` -/
noncomputable def th (j : ZMod N) : ℝ := A.θ₀ + j.val / N

theorem th_coe (j : ZMod N) : ((A.th j : ℝ) : UnitAddCircle) = A.θ₀ + ang N j := by
  rw [th, AddCircle.coe_add]; rfl

theorem N_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

/-- the critical value `v_j = γ(nθ_j)` is not a critical point -/
theorem v_ne_crit (j : ZMod N) (k : ℤ) : (n : ℝ) * A.th j ≠ A.θ₀ + k / N := by
  intro h
  apply A.norel 1 le_rfl j
  refine ⟨(k : ZMod N), ?_⟩
  change A.γ (A.θ₀ + ang N (k : ZMod N)) = A.R (A.γ (A.θ₀ + ang N j))
  rw [A.R_γ, ← A.th_coe j, ← AddCircle.coe_nsmul, nsmul_eq_mul, h, AddCircle.coe_add, ang_intCast]

theorem c_injective : Injective A.c := fun _ _ h => ang_injective N (add_left_cancel (A.γ_inj h))

/-- **Lemma 4.1** for `a_j`: `R(γ(θ_j + s)) = γ(nθ_j + ns)`. -/
theorem R_arc_β (j) (s : ℝ) :
    A.R (A.γ (A.θ₀ + ang N j + (s : UnitAddCircle))) = A.γ ((n * A.th j + n * s : ℝ) : UnitAddCircle) := by
  rw [A.R_γ, ← A.th_coe, ← AddCircle.coe_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_add]

/-- **Lemma 4.1** for `e_j`: `R(δ(t_j - s)) = γ(nθ_j - ms)`; so `R(e_j)` is the arc complementary to `R(a_j)`. -/
theorem R_arc_τ (j) (s : ℝ) :
    A.R (A.δ (A.t₀ - ang N j - (s : UnitAddCircle))) = A.γ ((n * A.th j - m * s : ℝ) : UnitAddCircle) := by
  have h : m • ((A.t₀ : UnitAddCircle) - ang N j) = ((n * A.th j : ℝ) : UnitAddCircle) := by
    apply A.γ_inj
    rw [← A.R_δ, ← A.corner, A.R_γ, ← A.th_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [A.R_δ, nsmul_sub, h, ← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_sub]

/-- `g_j y ∈ β` iff `y ∈ R(a_j)`. -/
theorem g_mem_β_iff (j) (y : J) : A.g j y ∈ range A.γ ↔
    ∃ s ∈ Icc (0 : ℝ) (1 / N), y = A.γ ((n * A.th j + n * s : ℝ) : UnitAddCircle) := by
  constructor
  · intro h
    have : A.g j y ∈ range (A.g j) ∩ range A.γ := ⟨⟨y, rfl⟩, h⟩
    rw [A.arc_β] at this
    obtain ⟨s, hs, h⟩ := this
    refine ⟨s, hs, ?_⟩
    rw [← A.R_arc_β, ← A.R_g j y, ← h]
  · rintro ⟨s, hs, rfl⟩
    have : A.γ (A.θ₀ + ang N j + (s : UnitAddCircle)) ∈ range (A.g j) ∩ range A.γ := by
      rw [A.arc_β]; exact ⟨s, hs, rfl⟩
    obtain ⟨⟨z, hz⟩, h2⟩ := this
    rw [← A.R_arc_β, ← hz, A.R_g, hz]; exact h2

/-- `g_j y ∈ τ` iff `y ∈ R(e_j)`. -/
theorem g_mem_τ_iff (j) (y : J) : A.g j y ∈ range A.δ ↔
    ∃ s ∈ Icc (0 : ℝ) (1 / N), y = A.γ ((n * A.th j - m * s : ℝ) : UnitAddCircle) := by
  constructor
  · intro h
    have : A.g j y ∈ range (A.g j) ∩ range A.δ := ⟨⟨y, rfl⟩, h⟩
    rw [A.arc_τ] at this
    obtain ⟨s, hs, h⟩ := this
    refine ⟨s, hs, ?_⟩
    rw [← A.R_arc_τ, ← A.R_g j y, ← h]
  · rintro ⟨s, hs, rfl⟩
    have : A.δ (A.t₀ - ang N j - (s : UnitAddCircle)) ∈ range (A.g j) ∩ range A.δ := by
      rw [A.arc_τ]; exact ⟨s, hs, rfl⟩
    obtain ⟨⟨z, hz⟩, h2⟩ := this
    rw [← A.R_arc_τ, ← hz, A.R_g, hz]; exact h2

/-- **Lemma 4.3**: exactly `n` corners of `U_j` lie on `β`. -/
theorem count_β (j) : {y ∈ range A.c | A.g j y ∈ range A.γ}.ncard = n := by
  have hn := A.hn; have hm := A.hm; have hN := A.hN
  have e : {y ∈ range A.c | A.g j y ∈ range A.γ} = A.c '' {i : ZMod N | ∃ s ∈ Icc (0 : ℝ) (1 / N),
      (A.θ₀ : UnitAddCircle) + ang N i = ((n * A.th j + n * s : ℝ) : UnitAddCircle)} := by
    ext y; constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      obtain ⟨s, hs, h'⟩ := (A.g_mem_β_iff j _).1 h
      exact ⟨i, ⟨s, hs, A.γ_inj h'⟩, rfl⟩
    · rintro ⟨i, ⟨s, hs, h⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, (A.g_mem_β_iff j _).2 ⟨s, hs, by rw [c, h]⟩⟩
  rw [e, ncard_image_of_injective _ A.c_injective, window_count (by omega) _ _ (A.v_ne_crit j)]

/-- **Lemma 4.3**: exactly `m` corners of `U_j` lie on `τ`. -/
theorem count_τ (j) : {y ∈ range A.c | A.g j y ∈ range A.δ}.ncard = m := by
  have hn := A.hn; have hm := A.hm; have hN := A.hN
  have hNp := N_pos (N := N)
  have e : {y ∈ range A.c | A.g j y ∈ range A.δ} = A.c '' {i : ZMod N | ∃ s ∈ Icc (0 : ℝ) (1 / N),
      (A.θ₀ : UnitAddCircle) + ang N i = ((n * A.th j - m / N + m * s : ℝ) : UnitAddCircle)} := by
    ext y; constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      obtain ⟨s, hs, h'⟩ := (A.g_mem_τ_iff j _).1 h
      refine ⟨i, ⟨1 / N - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩, rfl⟩
      rw [A.γ_inj h']; congr 1; ring
    · rintro ⟨i, ⟨s, hs, h⟩, rfl⟩
      refine ⟨⟨i, rfl⟩, (A.g_mem_τ_iff j _).2 ⟨1 / N - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩⟩
      rw [c, h]; congr 2; ring
  rw [e, ncard_image_of_injective _ A.c_injective, window_count (by omega)]
  intro k h
  apply A.v_ne_crit j (k + m)
  push_cast; rw [add_div]; linarith

/-- The combinatorial system of Section 4, derived from the angles. -/
noncomputable def toSystem : GasketSystem J N n m where
  hn := A.hn
  hm := A.hm
  hN := A.hN
  R := A.R
  g := A.g
  c := A.c
  β := range A.γ
  τ := range A.δ
  R_g := A.R_g
  cover := A.cover
  inter := A.inter
  c_inj := A.c_injective
  contact := A.contact
  pre_β := A.pre_β
  count_β := A.count_β
  count_τ := A.count_τ
  norel := A.norel

/-- (6.1), derived from the angles. -/
theorem shift : Shift A.toSystem := by
  intro j l h
  have hv : ∀ i, A.toSystem.v i = A.γ ((n * A.th i : ℝ) : UnitAddCircle) := by
    intro i
    change A.R (A.γ (A.θ₀ + ang N i)) = _
    rw [A.R_γ, ← A.th_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have h1 : A.toSystem.v j ∈ range (A.g l) ∩ range A.γ := ⟨h, by rw [hv]; exact ⟨_, rfl⟩⟩
  rw [A.arc_β] at h1
  obtain ⟨s, hs, h1⟩ := h1
  have h2 : A.toSystem.v (j + 1) = A.γ (A.θ₀ + ang N (l + n) + (s : UnitAddCircle)) := by
    have k1 : ((n * A.th j : ℝ) : UnitAddCircle) = A.θ₀ + ang N l + (s : UnitAddCircle) := by
      apply A.γ_inj; rw [← hv]; exact h1.symm
    have k2 : ∀ i, ((n * A.th i : ℝ) : UnitAddCircle) = n • ((A.θ₀ : UnitAddCircle) + ang N i) := by
      intro i; rw [← A.th_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    have k3 : n • ang N (1 : ZMod N) = ang N (n : ZMod N) := by
      have e1 := ang_intCast N 1
      have e2 := ang_intCast N n
      push_cast at e1 e2
      rw [e1, e2, ← AddCircle.coe_nsmul]; congr 1; simp [div_eq_mul_inv]
    rw [hv, k2, ang_add, ← add_assoc, nsmul_add, ← k2, k1, k3, ang_add]
    congr 1; abel
  have h3 : A.toSystem.v (j + 1) ∈ range (A.g (l + n)) ∩ range A.γ := by
    rw [A.arc_β, h2]; exact ⟨s, hs, rfl⟩
  exact h3.1

/-- The geometric input for Theorem D(c): `R(a_j)` contains one of the arcs `a_l` (uses `n ≥ 2`). -/
theorem exists_arc (j : ZMod N) : ∃ l, ∀ y ∈ A.toSystem.β, y ∈ range (A.toSystem.g l) → A.toSystem.g j y ∈ A.toSystem.β := by
  have hNp := N_pos (N := N)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast A.hn
  set x := (n : ℝ) * A.th j with hx
  set k : ℤ := ⌈N * (x - A.θ₀)⌉ with hk
  have hk1 : N * (x - A.θ₀) ≤ k := Int.le_ceil _
  have hk2 : (k : ℝ) < N * (x - A.θ₀) + 1 := Int.ceil_lt_add_one _
  refine ⟨(k : ZMod N), fun y hy hyl => ?_⟩
  have h1 : y ∈ range (A.g (k : ZMod N)) ∩ range A.γ := ⟨hyl, hy⟩
  rw [A.arc_β] at h1
  obtain ⟨s, hs, rfl⟩ := h1
  refine (A.g_mem_β_iff j _).2 ⟨(A.θ₀ + k / N + s - x) / n, ⟨?_, ?_⟩, ?_⟩
  · apply div_nonneg _ (by linarith)
    have : x - A.θ₀ ≤ k / N := by rw [le_div_iff₀ hNp]; linarith
    linarith [hs.1]
  · rw [div_le_iff₀ (by linarith)]
    have h3 : (k : ℝ) / N < x - A.θ₀ + 1 / N := by
      rw [div_lt_iff₀ hNp]; field_simp; linarith
    have h4 : (0 : ℝ) < 1 / N := by positivity
    have := hs.2
    nlinarith
  · change A.γ _ = _
    rw [ang_intCast, ← AddCircle.coe_add, ← AddCircle.coe_add]
    congr 2; field_simp; ring

end AngleData

/-- **Theorem D(c)** with all combinatorial inputs derived from Theorem A and Proposition 4.2. -/
theorem theoremD_c' {J J' : Type*} {N n m N' n' m' : ℕ} [NeZero N] [NeZero N'] (A : AngleData J N n m)
    (A' : AngleData J' N' n' m') (Φ : GasketSystem.Comp N ≃ GasketSystem.Comp N')
    (hΦ : ∀ E E', A'.toSystem.cn (Φ E) (Φ E') = A.toSystem.cn E E') :
    (n = n' ∧ m = m') ∧ (n ≠ m → Φ none = none ∧ Φ (some []) = some []) :=
  theoremD_c A.toSystem A'.toSystem ⟨0, A.exists_arc 0⟩ Φ hΦ

end Gasket
