import Gasket.AngleData

/-!
# A split word, and a second proof of Theorem D(b) for MS maps

That a piece meets a boundary curve in a connected set is used in the form of angles: for a non-empty word `u` the parameters `s ∈ [0,1/N]`
with `γ(x + a s) ∈ J_u` form an interval (`window_ord`).
-/

namespace Gasket

open Function Set

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

theorem R_iter_γ (k : ℕ) (x : ℝ) : A.R^[k] (A.γ (x : UnitAddCircle)) = A.γ (((n : ℝ) ^ k * x : ℝ) : UnitAddCircle) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, A.R_γ, ← AddCircle.coe_nsmul, nsmul_eq_mul, pow_succ']; congr 2; ring

theorem γ_eq_iff {x y : ℝ} : A.γ (x : UnitAddCircle) = A.γ (y : UnitAddCircle) ↔ ∃ z : ℤ, x = y + z := by
  rw [A.γ_inj.eq_iff, coe_eq_iff]

theorem arc_β_mem {j : ZMod N} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / N)) :
    A.γ ((A.th j + s : ℝ) : UnitAddCircle) ∈ range (A.g j) := by
  have : A.γ (A.θ₀ + ang N j + (s : UnitAddCircle)) ∈ range (A.g j) ∩ range A.γ := by
    rw [A.arc_β]; exact ⟨s, hs, rfl⟩
  rw [← A.th_coe, ← AddCircle.coe_add] at this; exact this.1

theorem of_mem_piece {j : ZMod N} {x : ℝ} (h : A.γ (x : UnitAddCircle) ∈ range (A.g j)) :
    ∃ s ∈ Icc (0 : ℝ) (1 / N), ∃ z : ℤ, x = A.th j + s + z := by
  have : A.γ (x : UnitAddCircle) ∈ range (A.g j) ∩ range A.γ := ⟨h, _, rfl⟩
  rw [A.arc_β] at this
  obtain ⟨s, hs, h⟩ := this
  change A.γ _ = _ at h
  rw [← A.th_coe, ← AddCircle.coe_add, eq_comm, A.γ_eq_iff] at h
  exact ⟨s, hs, h⟩

theorem g_R_of_mem {j : ZMod N} {x : J} (h : x ∈ range (A.g j)) : A.g j (A.R x) = x := by
  obtain ⟨y, rfl⟩ := h; rw [A.R_g]

/-- A piece meets `β` in a connected set, in the form of angles. -/
theorem window_ord (u : List (ZMod N)) : ∀ (x a : ℝ), (∀ k : ℤ, x ≠ A.θ₀ + k / N) → |a| ≤ N - 1 →
    OrdConnected {s ∈ Icc (0 : ℝ) (1 / N) | A.γ ((x + a * s : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G u)} := by
  have hNp := N_pos (N := N)
  induction u with
  | nil =>
    intro x a _ _
    have : {s ∈ Icc (0 : ℝ) (1 / N) | A.γ ((x + a * s : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G [])}
        = Icc (0 : ℝ) (1 / N) := by
      ext s; exact ⟨fun h => h.1, fun h => ⟨h, _, rfl⟩⟩
    rw [this]; exact ordConnected_Icc
  | cons i u ih =>
    intro x a hx ha
    have hn1 : |(n : ℝ)| ≤ N - 1 := by
      have : n + 1 ≤ N := by have := A.hm; have := A.hN; omega
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast this
      rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith
    have hΨ := ih (n * A.th i) n (A.v_ne_crit i) hn1
    -- membership in `J_{iu}` in terms of the parameter on `a_i`
    have mem : ∀ s ∈ Icc (0 : ℝ) (1 / N), (A.γ ((A.th i + s : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G (i :: u)) ↔
        A.γ ((n * A.th i + n * s : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G u)) := by
      intro s hs
      have e : A.R (A.γ ((A.th i + s : ℝ) : UnitAddCircle)) = A.γ ((n * A.th i + n * s : ℝ) : UnitAddCircle) := by
        rw [A.R_γ, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_add]
      rw [← e]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        rw [← hy]; exact (A.R_g i _).symm
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        change A.g i (A.toSystem.G u y) = _
        rw [hy]; exact A.g_R_of_mem (A.arc_β_mem hs)
    refine ⟨fun s₁ h₁ s₂ h₂ s hs => ?_⟩
    obtain ⟨⟨h10, h11⟩, h1⟩ := h₁
    obtain ⟨⟨h20, h21⟩, h2⟩ := h₂
    have sub : range (A.toSystem.G (i :: u)) ⊆ range (A.g i) := by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩
    obtain ⟨r₁, hr₁, z₁, e₁⟩ := A.of_mem_piece (sub h1)
    obtain ⟨r₂, hr₂, z₂, e₂⟩ := A.of_mem_piece (sub h2)
    have hsI : s ∈ Icc (0 : ℝ) (1 / N) := ⟨h10.trans hs.1, hs.2.trans h21⟩
    have shift : ∀ (r : ℝ) (z : ℤ), A.γ ((A.th i + r + z : ℝ) : UnitAddCircle) = A.γ ((A.th i + r : ℝ) : UnitAddCircle) :=
      fun r z => A.γ_eq_iff.2 ⟨z, rfl⟩
    have hz : z₁ = z₂ := by
      by_contra hne
      have h1z : (1 : ℝ) ≤ |(z₁ : ℝ) - z₂| := by
        have : (1 : ℤ) ≤ |z₁ - z₂| := Int.one_le_abs (sub_ne_zero.2 hne)
        exact_mod_cast this
      have hd0 : 0 ≤ s₂ - s₁ := by linarith [hs.1, hs.2]
      have hNi : (N : ℝ) * (1 / N) = 1 := by field_simp
      have eq : (z₁ : ℝ) - z₂ = a * (s₁ - s₂) + (r₂ - r₁) := by linarith
      have b1 : |a * (s₁ - s₂)| ≤ (N - 1) * (s₂ - s₁) := by
        rw [abs_mul, abs_of_nonpos (by linarith : s₁ - s₂ ≤ 0)]
        nlinarith
      have b2 : |r₂ - r₁| ≤ 1 / N := by rw [abs_le]; constructor <;> linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
      have b3 := abs_add_le (a * (s₁ - s₂)) (r₂ - r₁)
      rw [← eq] at b3
      have hN1 : (0 : ℝ) < N - 1 := by
        have : 3 ≤ N := A.toSystem.N_ge
        have : (3 : ℝ) ≤ N := by exact_mod_cast this
        linarith
      have b4 : (N - 1) * (s₂ - s₁) ≤ (N - 1) * (1 / N) := by
        apply mul_le_mul_of_nonneg_left _ hN1.le; linarith
      have hs1 : s₁ = 0 := by
        have : (N - 1) * (1 / N : ℝ) ≤ (N - 1) * (s₂ - s₁) := by linarith
        have := le_of_mul_le_mul_left this hN1
        linarith
      have b5 : 1 / N ≤ |r₂ - r₁| := by linarith
      have hr : r₁ = 0 ∨ r₁ = 1 / N := by
        rcases le_abs.1 b5 with h | h
        · left; linarith [hr₁.1, hr₂.2]
        · right; linarith [hr₁.2, hr₂.1]
      rw [hs1, mul_zero, add_zero] at e₁
      rcases hr with h | h
      · apply hx (i.val + z₁ * N); rw [e₁, h, th]; push_cast; field_simp; ring
      · apply hx (i.val + z₁ * N + 1); rw [e₁, h, th]; push_cast; field_simp; ring
    subst hz
    refine ⟨hsI, ?_⟩
    -- the parameter of the point in between
    set r := x + a * s - A.th i - z₁ with hrdef
    have hr : r ∈ uIcc r₁ r₂ := by
      have e1 : r₁ = x + a * s₁ - A.th i - z₁ := by linarith
      have e2 : r₂ = x + a * s₂ - A.th i - z₁ := by linarith
      rw [mem_uIcc, e1, e2, hrdef]
      rcases le_total 0 a with h | h
      · left; constructor <;> nlinarith [hs.1, hs.2]
      · right; constructor <;> nlinarith [hs.1, hs.2]
    have e : x + a * s = A.th i + r + z₁ := by rw [hrdef]; ring
    have m₁ : r₁ ∈ {s ∈ Icc (0 : ℝ) (1 / N) | A.γ ((n * A.th i + n * s : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G u)} :=
      ⟨hr₁, (mem r₁ hr₁).1 (by rw [← shift r₁ z₁, ← e₁]; exact h1)⟩
    have m₂ : r₂ ∈ {s ∈ Icc (0 : ℝ) (1 / N) | A.γ ((n * A.th i + n * s : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G u)} :=
      ⟨hr₂, (mem r₂ hr₂).1 (by rw [← shift r₂ z₁, ← e₂]; exact h2)⟩
    have m := hΨ.uIcc_subset m₁ m₂ hr
    rw [e, shift]
    exact (mem r m.1).2 m.2

/-- the points of `β` between two corners on the arc `a_l`, seen through `G_{ju}` -/
theorem core (j : ZMod N) (u : List (ZMod N)) {pt : ℝ → J} {a : ℝ} {Z : Set J}
    (h1 : ∀ s ∈ Icc (0 : ℝ) (1 / N), A.g j (A.γ ((n * A.th j + a * s : ℝ) : UnitAddCircle)) = pt s)
    (h2 : |a| ≤ N - 1) (h3 : ∀ s ∈ Ioo (0 : ℝ) (1 / N), pt s ∉ range A.c)
    (h4 : ∀ s ∈ Icc (0 : ℝ) (1 / N), pt s ∈ Z)
    (h5 : ∀ p ∈ Z, p ∈ range (A.g j) → ∃ s ∈ Icc (0 : ℝ) (1 / N), p = pt s)
    (l : ZMod N) {r₁ r r₂ : ℝ} (h01 : 0 < r₁) (h12 : r₁ < r) (h23 : r < r₂) (h34 : r₂ < 1 / N)
    (hz1 : A.toSystem.G (j :: u) (A.γ ((A.th l + r₁ : ℝ) : UnitAddCircle)) ∈ Z)
    (hz2 : A.toSystem.G (j :: u) (A.γ ((A.th l + r₂ : ℝ) : UnitAddCircle)) ∈ Z) :
    (A.toSystem.G (j :: u) (A.γ ((A.th l + r : ℝ) : UnitAddCircle)) ∈ Z ∧
      A.toSystem.G (j :: u) (A.γ ((A.th l + r : ℝ) : UnitAddCircle)) ∉ range A.c) ∨
    ∀ i, A.toSystem.G (j :: u) (A.c i) ∈ Z := by
  have hNp := N_pos (N := N)
  set k := u.length
  let X : ℝ → ℝ := fun s => (n : ℝ) ^ k * (n * A.th j + a * s)
  have hXc : Continuous X := by fun_prop
  have hW := A.window_ord u (n * A.th j) a (A.v_ne_crit j) h2
  -- a point of `Z` over the angle `x`
  have start : ∀ x : ℝ, A.toSystem.G (j :: u) (A.γ (x : UnitAddCircle)) ∈ Z →
      ∃ s ∈ {s ∈ Icc (0 : ℝ) (1 / N) | A.γ ((n * A.th j + a * s : ℝ) : UnitAddCircle) ∈ range (A.toSystem.G u)},
        ∃ z : ℤ, X s = x + z := by
    intro x hx
    obtain ⟨s, hs, h⟩ := h5 _ hx ⟨_, rfl⟩
    rw [← h1 s hs] at h
    have h' : A.toSystem.G u (A.γ (x : UnitAddCircle)) = A.γ ((n * A.th j + a * s : ℝ) : UnitAddCircle) := by
      have := congrArg A.R h
      rw [A.R_g] at this
      rw [← this]; exact (A.R_g j _).symm
    refine ⟨s, ⟨hs, _, h'⟩, ?_⟩
    have := A.toSystem.R_iter_G u (A.γ (x : UnitAddCircle))
    rw [h'] at this
    change A.R^[k] _ = _ at this
    rw [A.R_iter_γ, A.γ_eq_iff] at this
    exact this
  obtain ⟨s₁, hs₁, z₁, e₁⟩ := start _ hz1
  obtain ⟨s₂, hs₂, z₂, e₂⟩ := start _ hz2
  -- every angle between is realised
  have fill : ∀ v ∈ uIcc (X s₁) (X s₂), ∃ s ∈ Icc (0 : ℝ) (1 / N), s ∈ uIcc s₁ s₂ ∧ X s = v ∧
      A.toSystem.G (j :: u) (A.γ (v : UnitAddCircle)) = pt s := by
    intro v hv
    obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc (hXc.continuousOn (s := uIcc s₁ s₂)) hv
    have hsW := hW.uIcc_subset hs₁ hs₂ hs
    refine ⟨s, hsW.1, hs, hsv, ?_⟩
    obtain ⟨y, hy⟩ := hsW.2
    have hy' : y = A.γ (v : UnitAddCircle) := by
      rw [← A.toSystem.R_iter_G u y, hy, ← hsv]; exact A.R_iter_γ k _
    rw [← h1 s hsW.1, ← hy, hy']; rfl
  have shift : ∀ (y : ℝ) (z : ℤ), A.γ ((y + z : ℝ) : UnitAddCircle) = A.γ (y : UnitAddCircle) :=
    fun y z => A.γ_eq_iff.2 ⟨z, rfl⟩
  rcases le_or_gt z₁ z₂ with hz | hz
  · left
    have hzr : (z₁ : ℝ) ≤ z₂ := by exact_mod_cast hz
    obtain ⟨s, hs, hsu, hsv, h⟩ := fill (A.th l + r + z₁) (by
      rw [e₁, e₂]; exact mem_uIcc_of_le (by linarith) (by linarith))
    rw [shift] at h
    rw [h]
    refine ⟨h4 s hs, h3 s ?_⟩
    have n1 : s ≠ s₁ := by rintro rfl; rw [e₁] at hsv; linarith
    have n2 : s ≠ s₂ := by rintro rfl; rw [e₂] at hsv; linarith
    have := hs₁.1.1; have := hs₁.1.2; have := hs₂.1.1; have := hs₂.1.2
    rcases mem_uIcc.1 hsu with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · have := lt_of_le_of_ne q1 n1.symm; have := lt_of_le_of_ne q2 n2; constructor <;> linarith
    · have := lt_of_le_of_ne q1 n2.symm; have := lt_of_le_of_ne q2 n1; constructor <;> linarith
  · right
    intro i
    have hzr : (z₂ : ℝ) + 1 ≤ z₁ := by exact_mod_cast hz
    set h := (i - l - 1).val with hh
    have hhN : (h : ℝ) + 1 ≤ N := by exact_mod_cast ZMod.val_lt (i - l - 1)
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have b1 : 1 / (N : ℝ) ≤ (h + 1) / N := by gcongr; linarith
    have b2 : ((h : ℝ) + 1) / N ≤ 1 := by rw [div_le_one hNp]; exact hhN
    obtain ⟨s, hs, _, _, hf⟩ := fill (A.th l + (h + 1) / N + z₂) (by
      rw [e₁, e₂, uIcc_comm]; exact mem_uIcc_of_le (by linarith) (by linarith))
    rw [shift] at hf
    have hc : A.c i = A.γ ((A.th l + (h + 1) / N : ℝ) : UnitAddCircle) := by
      have hi : i = ((l.val + h + 1 : ℤ) : ZMod N) := by
        push_cast; rw [hh, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [c, hi, ang_intCast, ← AddCircle.coe_add, th]; congr 2; push_cast; ring
    rw [hc, hf]; exact h4 s hs

include A in
theorem abs_n : |(n : ℝ)| ≤ N - 1 := by
  have : n + 1 ≤ N := by have := A.hm; have := A.hN; omega
  have : (n : ℝ) + 1 ≤ N := by exact_mod_cast this
  rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith

include A in
theorem abs_m : |(-(m : ℝ))| ≤ N - 1 := by
  have : m + 1 ≤ N := by have := A.hn; have := A.hN; omega
  have : (m : ℝ) + 1 ≤ N := by exact_mod_cast this
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]; linarith

theorem not_int_shift {i j : ZMod N} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / N)) :
    (s : UnitAddCircle) ≠ ang N i - ang N j := by
  have hNp := N_pos (N := N)
  rw [ang, ang, ← AddCircle.coe_sub, Ne, coe_eq_iff]
  rintro ⟨z, hz⟩
  have h : (N : ℝ) * s = ((i.val - j.val + z * N : ℤ) : ℝ) := by rw [hz]; push_cast; field_simp
  have h1 : (0 : ℝ) < N * s := mul_pos hNp hs.1
  have h2 : (N : ℝ) * s < 1 := by
    have := mul_lt_mul_of_pos_left hs.2 hNp
    rwa [mul_one_div_cancel hNp.ne'] at this
  rw [h] at h1 h2
  have h1' : (0 : ℤ) < i.val - j.val + z * N := by exact_mod_cast h1
  have h2' : (i.val - j.val + z * N : ℤ) < 1 := by exact_mod_cast h2
  omega

theorem arc_γ_not_crit {j : ZMod N} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / N)) :
    A.γ (A.θ₀ + ang N j + (s : UnitAddCircle)) ∉ range A.c := by
  rintro ⟨i, hi⟩
  apply not_int_shift (i := i) (j := j) hs
  have := A.γ_inj hi
  rw [add_assoc] at this
  rw [add_left_cancel this]; abel

theorem arc_δ_not_crit {j : ZMod N} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / N)) :
    A.δ (A.t₀ - ang N j - (s : UnitAddCircle)) ∉ range A.c := by
  rintro ⟨i, hi⟩
  apply not_int_shift (i := i) (j := j) hs
  rw [c, A.corner] at hi
  have := A.δ_inj hi
  rw [sub_sub] at this
  have := sub_right_injective this
  rw [this]; abel

/-- `core` for `β` -/
theorem core_β (j : ZMod N) (u : List (ZMod N)) (l : ZMod N) {r₁ r r₂ : ℝ} (h01 : 0 < r₁) (h12 : r₁ < r) (h23 : r < r₂)
    (h34 : r₂ < 1 / N)
    (hz1 : A.toSystem.G (j :: u) (A.γ ((A.th l + r₁ : ℝ) : UnitAddCircle)) ∈ range A.γ)
    (hz2 : A.toSystem.G (j :: u) (A.γ ((A.th l + r₂ : ℝ) : UnitAddCircle)) ∈ range A.γ) :
    (A.toSystem.G (j :: u) (A.γ ((A.th l + r : ℝ) : UnitAddCircle)) ∈ range A.γ ∧
      A.toSystem.G (j :: u) (A.γ ((A.th l + r : ℝ) : UnitAddCircle)) ∉ range A.c) ∨
    ∀ i, A.toSystem.G (j :: u) (A.c i) ∈ range A.γ := by
  refine A.core j u (pt := fun s => A.γ (A.θ₀ + ang N j + (s : UnitAddCircle))) (a := n) ?_ A.abs_n
    (fun s hs => A.arc_γ_not_crit hs) (fun s _ => mem_range_self _) ?_ l h01 h12 h23 h34 hz1 hz2
  · intro s hs
    rw [← A.R_arc_β]; apply A.g_R_of_mem
    have : A.γ (A.θ₀ + ang N j + (s : UnitAddCircle)) ∈ range (A.g j) ∩ range A.γ := by
      rw [A.arc_β]; exact ⟨s, hs, rfl⟩
    exact this.1
  · intro p hp hpj
    have : p ∈ range (A.g j) ∩ range A.γ := ⟨hpj, hp⟩
    rw [A.arc_β] at this
    obtain ⟨s, hs, h⟩ := this
    exact ⟨s, hs, h.symm⟩

/-- `core` for `τ` -/
theorem core_τ (j : ZMod N) (u : List (ZMod N)) (l : ZMod N) {r₁ r r₂ : ℝ} (h01 : 0 < r₁) (h12 : r₁ < r) (h23 : r < r₂)
    (h34 : r₂ < 1 / N)
    (hz1 : A.toSystem.G (j :: u) (A.γ ((A.th l + r₁ : ℝ) : UnitAddCircle)) ∈ range A.δ)
    (hz2 : A.toSystem.G (j :: u) (A.γ ((A.th l + r₂ : ℝ) : UnitAddCircle)) ∈ range A.δ) :
    (A.toSystem.G (j :: u) (A.γ ((A.th l + r : ℝ) : UnitAddCircle)) ∈ range A.δ ∧
      A.toSystem.G (j :: u) (A.γ ((A.th l + r : ℝ) : UnitAddCircle)) ∉ range A.c) ∨
    ∀ i, A.toSystem.G (j :: u) (A.c i) ∈ range A.δ := by
  refine A.core j u (pt := fun s => A.δ (A.t₀ - ang N j - (s : UnitAddCircle))) (a := -m) ?_ A.abs_m
    (fun s hs => A.arc_δ_not_crit hs) (fun s _ => mem_range_self _) ?_ l h01 h12 h23 h34 hz1 hz2
  · intro s hs
    have e : (n * A.th j + -m * s : ℝ) = n * A.th j - m * s := by ring
    rw [e, ← A.R_arc_τ]; apply A.g_R_of_mem
    have : A.δ (A.t₀ - ang N j - (s : UnitAddCircle)) ∈ range (A.g j) ∩ range A.δ := by
      rw [A.arc_τ]; exact ⟨s, hs, rfl⟩
    exact this.1
  · intro p hp hpj
    have : p ∈ range (A.g j) ∩ range A.δ := ⟨hpj, hp⟩
    rw [A.arc_τ] at this
    obtain ⟨s, hs, h⟩ := this
    exact ⟨s, hs, h.symm⟩

end AngleData

open GasketSystem

/-- Two different points on the boundary of `U_v` in the cell of a longer word `u`: after removing the common prefix they
lie on `τ`. -/
theorem peel {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m) (v : List (ZMod N)) : ∀ (u : List (ZMod N)) {x y : J},
    v.length < u.length → x ≠ y → S.G u x ∈ S.G v '' S.τ → S.G u y ∈ S.G v '' S.τ →
    ∃ p j u', u = p ++ j :: u' ∧ S.G (j :: u') x ∈ S.τ ∧ S.G (j :: u') y ∈ S.τ := by
  induction v with
  | nil =>
    intro u x y hl _ hx hy
    cases u with
    | nil => simp at hl
    | cons j u' =>
      obtain ⟨a, ha, h⟩ := hx; obtain ⟨b, hb, h'⟩ := hy
      exact ⟨[], j, u', rfl, h ▸ ha, h' ▸ hb⟩
  | cons i v ih =>
    intro u x y hl hxy hx hy
    cases u with
    | nil => simp at hl
    | cons j u =>
      obtain ⟨a, ha, h⟩ := hx; obtain ⟨b, hb, h'⟩ := hy
      by_cases hij : i = j
      · subst hij
        have hinj : Injective (S.g i) := fun x y h => by rw [← S.R_g i x, h, S.R_g]
        obtain ⟨p, j', u', rfl, h1, h2⟩ := ih u (by simpa using hl) hxy ⟨a, ha, hinj h⟩ ⟨b, hb, hinj h'⟩
        exact ⟨i :: p, j', u', rfl, h1, h2⟩
      · exfalso
        apply hxy
        apply S.G_injective (j :: u)
        have c1 := common_point (S := S) hij (x := S.G (j :: u) x) ⟨_, h⟩ ⟨_, rfl⟩
        have c2 := common_point (S := S) hij (x := S.G (j :: u) y) ⟨_, h'⟩ ⟨_, rfl⟩
        rcases c1 with ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> rcases c2 with ⟨e2, c2⟩ | ⟨e2, c2⟩
        · rw [c1, c2]
        · exfalso; rw [e2, add_assoc] at e1; exact two_ne (S := S) (left_eq_add.1 e1)
        · exfalso; rw [e2, add_assoc] at e1; exact two_ne (S := S) (left_eq_add.1 e1)
        · rw [c1, c2]

/-- Not all corners of `U_u`, `u ≠ ∅`, lie on `β`, and not all lie on `τ`. -/
theorem not_all_corners {J : Type*} {N n m : ℕ} (S : GasketSystem J N n m) (j : ZMod N) (u : List (ZMod N)) :
    (¬ ∀ i, S.G (j :: u) (S.c i) ∈ S.β) ∧ ¬ ∀ i, S.G (j :: u) (S.c i) ∈ S.τ := by
  have key : ∀ E : Comp N, dep E ≤ (j :: u).length → S.K (j :: u) ⊆ S.bd E → E ≠ some (j :: u) → False := by
    intro E hd hK hne
    have h1 : S.bd E ∩ S.bd (some (j :: u)) = S.K (j :: u) :=
      subset_antisymm (S.contacts_corners hd) fun x hx => ⟨hK hx, (S.mem_K_iff.1 hx).1⟩
    have h2 : S.cn E (some (j :: u)) = N := by rw [cn, h1, S.ncard_K]
    have h3 := S.cn_le hne (by rintro ⟨_, h⟩; simp at h) (by rintro ⟨_, h⟩; simp at h)
    have := S.max_lt_N
    omega
  constructor
  · intro h
    exact key none (by simp [dep]) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h i) (by simp)
  · intro h
    exact key (some []) (by simp [dep]) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨_, h i, rfl⟩) (by simp)

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

/-- The dynamical part: some `R^k(c₀)`, `k ≥ 1`, lies on an arc `a_l` strictly between two points of
`R⁻¹(Crit)`. The finiteness of the critical orbit (MS map) is used here. -/
theorem exists_between (hfin : (range fun k => A.R^[k] (A.c 0)).Finite) :
    ∃ k ≥ 1, ∃ l : ZMod N, ∃ r₁ r r₂ : ℝ, 0 < r₁ ∧ r₁ < r ∧ r < r₂ ∧ r₂ < 1 / N ∧
      A.R^[k] (A.c 0) = A.γ ((A.th l + r : ℝ) : UnitAddCircle) ∧
      A.R (A.γ ((A.th l + r₁ : ℝ) : UnitAddCircle)) ∈ range A.c ∧
      A.R (A.γ ((A.th l + r₂ : ℝ) : UnitAddCircle)) ∈ range A.c := by
  have hNp := N_pos (N := N)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by have := A.hn; omega : 0 < n)
  set κ : ℝ := N * (n - 1) * A.θ₀ with hκ
  let f : UnitAddCircle → UnitAddCircle := fun t => n • t + (κ : UnitAddCircle)
  have crit_iff : ∀ x : ℝ, A.γ (x : UnitAddCircle) ∈ range A.c ↔ ∃ z : ℤ, N * (x - A.θ₀) = z := by
    intro x; constructor
    · rintro ⟨i, hi⟩
      rw [c, ← A.th_coe, A.γ_eq_iff] at hi
      obtain ⟨z, hz⟩ := hi
      refine ⟨i.val - z * N, ?_⟩
      have : x = A.θ₀ + i.val / N - z := by rw [th] at hz; linarith
      rw [this]; push_cast; field_simp; ring
    · rintro ⟨z, hz⟩
      refine ⟨(z : ZMod N), ?_⟩
      rw [c, ang_intCast, ← AddCircle.coe_add]; congr 2; field_simp; linarith
  -- the orbit in the coordinate `q(γ(x)) = N(x - θ₀)`
  have orb : ∀ k : ℕ, ∃ x : ℝ, A.R^[k] (A.c 0) = A.γ (x : UnitAddCircle) ∧
      f^[k] 0 = ((N * (x - A.θ₀) : ℝ) : UnitAddCircle) := by
    intro k
    induction k with
    | zero =>
      refine ⟨A.th 0, by rw [A.th_coe]; rfl, ?_⟩
      simp [th]
    | succ k ih =>
      obtain ⟨x, h1, h2⟩ := ih
      refine ⟨n * x, ?_, ?_⟩
      · rw [iterate_succ_apply', h1, A.R_γ, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      · rw [iterate_succ_apply', h2]
        change n • _ + _ = _
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_add]; congr 1; rw [hκ]; ring
  have zero_iff : ∀ y : ℝ, (y : UnitAddCircle) = 0 ↔ ∃ z : ℤ, y = z := by
    intro y
    have := coe_eq_iff (x := y) (y := 0)
    simpa using this
  have hper : ∀ k ≥ 1, f^[k] 0 ≠ 0 := by
    intro k hk h
    obtain ⟨x, h1, h2⟩ := orb k
    rw [h2, zero_iff] at h
    apply A.norel k hk 0
    change A.R^[k] (A.c 0) ∈ range A.c
    rw [h1]; exact (crit_iff x).2 h
  have hf0 : ¬ ∃ z : ℤ, κ = z := by
    rw [← zero_iff]; have := hper 1 le_rfl
    simpa [f] using this
  have hfin' : (range fun k => f^[k] 0).Finite := by
    choose x hx1 hx2 using orb
    have hq : ∀ i j, A.R^[i] (A.c 0) = A.R^[j] (A.c 0) → f^[i] 0 = f^[j] 0 := by
      intro i j h
      rw [hx1, hx1, A.γ_eq_iff] at h
      obtain ⟨z, hz⟩ := h
      rw [hx2, hx2, coe_eq_iff]
      exact ⟨N * z, by rw [hz]; push_cast; ring⟩
    obtain ⟨F, hF⟩ : ∃ F : J → UnitAddCircle, ∀ k, F (A.R^[k] (A.c 0)) = f^[k] 0 := by
      classical
      refine ⟨fun p => if h : ∃ k, A.R^[k] (A.c 0) = p then f^[h.choose] 0 else 0, fun k => ?_⟩
      have h : ∃ k', A.R^[k'] (A.c 0) = A.R^[k] (A.c 0) := ⟨k, rfl⟩
      exact (dif_pos h).trans (hq _ _ h.choose_spec)
    refine (hfin.image F).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, hF k⟩
  -- the fractional part of `κ`
  set κ' := Int.fract κ with hκ'
  have k0 : 0 < κ' := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => hf0 ⟨⌊κ⌋, ?_⟩
    have := Int.fract_add_floor κ; rw [← hκ', ← h] at this; linarith
  have k1 : κ' < 1 := Int.fract_lt_one _
  have kf : κ = κ' + ⌊κ⌋ := (Int.fract_add_floor κ).symm
  obtain ⟨k, hk⟩ := exists_orbit_outside f 0
    ((fun r : ℝ => (r : UnitAddCircle)) '' {r : ℝ | 0 < n * r + κ' ∧ n * r + κ' < 1}) (by
      rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩ _ ⟨r', ⟨h1', h2'⟩, rfl⟩ h
      change n • (r : UnitAddCircle) + _ = n • (r' : UnitAddCircle) + _ at h
      have h := add_right_cancel h
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul, coe_eq_iff] at h
      obtain ⟨z, hz⟩ := h
      have z1 : (z : ℝ) < 1 := by linarith
      have z2 : (-1 : ℝ) < z := by linarith
      have z1' : z < 1 := by exact_mod_cast z1
      have z2' : -1 < z := by exact_mod_cast z2
      have : z = 0 := by omega
      subst this
      have : r = r' := by
        have : (n : ℝ) * r = n * r' := by simpa using hz
        exact mul_left_cancel₀ hnp.ne' this
      rw [this]) hfin' hper
  have hk1 : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    subst this
    exact hk ⟨0, ⟨by simpa using k0, by simpa using k1⟩, by simp⟩
  obtain ⟨x, hx1, hx2⟩ := orb k
  -- `x = θ_l + r/N + z`
  set y := N * (x - A.θ₀) with hy
  set ρ := Int.fract y with hρ
  have ρ0 : 0 ≤ ρ := Int.fract_nonneg _
  have ρ1 : ρ < 1 := Int.fract_lt_one _
  have hyρ : y = ρ + ⌊y⌋ := (Int.fract_add_floor y).symm
  have hcoe : (y : UnitAddCircle) = (ρ : UnitAddCircle) := by rw [coe_eq_iff]; exact ⟨⌊y⌋, hyρ⟩
  have hcoe' : (y : UnitAddCircle) = ((ρ - 1 : ℝ) : UnitAddCircle) := by
    rw [coe_eq_iff]; exact ⟨⌊y⌋ + 1, by push_cast; linarith⟩
  have hnotint : ¬ ∃ z : ℤ, n * ρ + κ' = z := by
    rintro ⟨z, hz⟩
    apply hper (k + 1) (by omega)
    rw [iterate_succ_apply', hx2, hcoe]
    change n • _ + _ = _
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_add, zero_iff]
    exact ⟨z + ⌊κ⌋, by push_cast; linarith⟩
  have o1 : 1 < n * ρ + κ' := by
    by_contra h
    apply hk
    refine ⟨ρ, ⟨by nlinarith, lt_of_le_of_ne (not_lt.1 h) fun e => hnotint ⟨1, by simpa using e⟩⟩, ?_⟩
    change (ρ : UnitAddCircle) = _
    rw [hx2, hcoe]
  have o2 : n * ρ + κ' < n := by
    by_contra h
    apply hk
    refine ⟨ρ - 1, ⟨?_, by nlinarith⟩, ?_⟩
    · have := lt_of_le_of_ne (not_lt.1 h) fun e => hnotint ⟨n, by rw [← e]; simp⟩
      linarith
    · change ((ρ - 1 : ℝ) : UnitAddCircle) = _
      rw [hx2, hcoe']
  set h := ⌊n * ρ + κ'⌋ with hh
  have f1 : (h : ℝ) ≤ n * ρ + κ' := Int.floor_le _
  have f1' : (h : ℝ) < n * ρ + κ' := lt_of_le_of_ne f1 fun e => hnotint ⟨h, e.symm⟩
  have f2 : n * ρ + κ' < h + 1 := Int.lt_floor_add_one _
  have f3 : (1 : ℝ) ≤ h := by
    have : (1 : ℤ) ≤ h := Int.le_floor.2 (by push_cast; exact o1.le)
    exact_mod_cast this
  have f4 : (h : ℝ) + 1 ≤ n := by
    have : h < (n : ℤ) := by rw [hh, Int.floor_lt]; exact_mod_cast o2
    exact_mod_cast this
  -- the two neighbours
  have crit : ∀ z : ℤ, A.R (A.γ ((A.th ((⌊y⌋ : ℤ) : ZMod N) + (z - κ') / n / N : ℝ) : UnitAddCircle)) ∈ range A.c := by
    intro z
    rw [A.R_γ, ← AddCircle.coe_nsmul, nsmul_eq_mul, crit_iff]
    refine ⟨n * (((⌊y⌋ : ℤ) : ZMod N).val : ℤ) + z + ⌊κ⌋, ?_⟩
    rw [th]
    have : (N : ℝ) * (n * (A.θ₀ + (((⌊y⌋ : ℤ) : ZMod N).val : ℝ) / N + (z - κ') / n / N) - A.θ₀)
        = κ + n * (((⌊y⌋ : ℤ) : ZMod N).val : ℝ) + (z - κ') := by rw [hκ]; field_simp; ring
    rw [this]; push_cast; linarith
  refine ⟨k, hk1, ((⌊y⌋ : ℤ) : ZMod N), (h - κ') / n / N, ρ / N, ((h + 1 : ℤ) - κ') / n / N, ?_, ?_, ?_, ?_, ?_,
    crit h, crit (h + 1)⟩
  · apply div_pos (div_pos _ hnp) hNp; linarith
  · apply (div_lt_div_iff_of_pos_right hNp).2; rw [div_lt_iff₀ hnp]; linarith
  · apply (div_lt_div_iff_of_pos_right hNp).2; rw [lt_div_iff₀ hnp]; push_cast; linarith
  · apply (div_lt_div_iff_of_pos_right hNp).2; rw [div_lt_one hnp]; push_cast; linarith
  · rw [hx1, AddCircle.coe_add, A.th_coe, ang_intCast, ← AddCircle.coe_add, ← AddCircle.coe_add]
    congr 2
    have : x = A.θ₀ + y / N := by rw [hy]; field_simp; ring
    rw [this, hyρ]
    have : ⌊ρ + (⌊y⌋ : ℝ)⌋ = ⌊y⌋ := by rw [← hyρ]
    rw [this]; ring

/-- **A split word** exists, for maps with a finite critical orbit. -/
theorem split [TopologicalSpace J] (H : A.toSystem.Plane) (hfin : (range fun k => A.R^[k] (A.c 0)).Finite) :
    A.toSystem.Split := by
  obtain ⟨k, hk, l, r₁, r, r₂, h01, h12, h23, h34, hy, hx₁, hx₂⟩ := A.exists_between hfin
  set S := A.toSystem with hS
  set x₁ := A.γ ((A.th l + r₁ : ℝ) : UnitAddCircle) with hx₁d
  set x₂ := A.γ ((A.th l + r₂ : ℝ) : UnitAddCircle) with hx₂d
  obtain ⟨u, hu, hGu⟩ := S.G_cover k (A.c 0)
  change S.G u (A.R^[k] (A.c 0)) = A.c 0 at hGu
  rw [hy] at hGu
  have hne : x₁ ≠ x₂ := by
    intro h
    rw [A.γ_eq_iff] at h
    obtain ⟨z, hz⟩ := h
    have hNi : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one N_pos]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have z1 : (z : ℝ) < 0 := by linarith
    have z2 : (-1 : ℝ) < z := by linarith
    have z1' : z < 0 := by exact_mod_cast z1
    have z2' : -1 < z := by exact_mod_cast z2
    omega
  have hτ : ∀ x : J, x ∈ range A.γ → A.R x ∈ range A.c → x ∉ range A.δ := by
    intro x h1 h2 h3
    have h4 : x ∈ S.β ∩ S.τ := ⟨h1, h3⟩
    rw [S.contact] at h4
    have := S.level_unique (i := 0) (j := 1) h4 h2
    omega
  have mem : ∀ ρ : ℝ, 0 < ρ → ρ < 1 / N → A.R (A.γ ((A.th l + ρ : ℝ) : UnitAddCircle)) ∈ range A.c →
      S.G u (A.γ ((A.th l + ρ : ℝ) : UnitAddCircle)) ∈ S.offParent u l := by
    intro ρ h0 h1 h2
    refine ⟨⟨_, h2, ?_⟩, ?_⟩
    · rw [S.G_append]
      change S.G u (A.g l (A.R _)) = _
      rw [A.g_R_of_mem (A.arc_β_mem ⟨h0.le, h1.le⟩)]
    · change ¬ S.R^[u.length] (S.G u _) ∈ S.τ
      rw [S.R_iter_G]; exact hτ _ ⟨_, rfl⟩ h2
  have m₁ := mem r₁ h01 (by linarith) hx₁
  have m₂ := mem r₂ (by linarith) h34 hx₂
  have hGne : S.G u x₁ ≠ S.G u x₂ := fun h => hne (S.G_injective u h)
  refine ⟨u, l, _, m₁, _, m₂, hGne, ?_⟩
  intro hcut
  obtain ⟨E, E', hEE, p1, p2, p3, p4⟩ := (H.cut _ _ hGne).1 hcut
  -- one of the two components is not `U_{ul}`
  obtain ⟨F, hF, q1, q2⟩ : ∃ F : Comp N, F ≠ some (u ++ [l]) ∧ S.G u x₁ ∈ S.bd F ∧ S.G u x₂ ∈ S.bd F := by
    by_cases h : E = some (u ++ [l])
    · exact ⟨E', fun h' => hEE (h.trans h'.symm), p3, p4⟩
    · exact ⟨E, h, p1, p2⟩
  have c0 : A.c 0 ∈ range A.c := ⟨0, rfl⟩
  have hbd := (S.mem_K_iff.1 m₁.1)
  -- the depth of `F`
  obtain ⟨hd, k', hk', hcr⟩ := S.contact_level hF q1 hbd.1
  have hk'' := S.level_unique hcr hbd.2
  have hdF : dep F ≤ u.length + 1 := by
    rw [hk''] at hk'
    have h1 : dep (some (u ++ [l]) : Comp N) = u.length + 2 := by simp [dep]
    have h2 : (u ++ [l]).length = u.length + 1 := by simp
    rw [h1] at hd hk'; rw [h2] at hk'
    have := le_max_left (dep F) (u.length + 2)
    omega
  have hune : u ≠ [] := by rintro rfl; simp at hu; omega
  cases F with
  | none =>
    obtain ⟨j, u', rfl⟩ := List.exists_cons_of_ne_nil hune
    rcases A.core_β j u' l h01 h12 h23 h34 q1 q2 with ⟨_, h⟩ | h
    · exact h (hGu ▸ c0)
    · exact (not_all_corners S j u').1 h
  | some v =>
    have hv : v.length < u.length := by
      have h1 : v.length ≤ u.length := by simpa [dep] using hdF
      refine lt_of_le_of_ne h1 fun h => ?_
      -- equal length: `x₁ ∈ τ`
      obtain ⟨a, ha, h'⟩ := q1
      have := congrArg (S.R^[u.length]) h'
      rw [S.R_iter_G, ← h, S.R_iter_G] at this
      exact hτ x₁ ⟨_, rfl⟩ hx₁ (this ▸ ha)
    obtain ⟨p, j, u', rfl, s1, s2⟩ := peel S v u hv hne q1 q2
    rcases A.core_τ j u' l h01 h12 h23 h34 s1 s2 with ⟨h1, h2⟩ | h
    · -- the point `R^{|p|}(c₀)` would lie on `β ∩ τ = Crit`
      apply h2
      have e : S.G (j :: u') (A.γ ((A.th l + r : ℝ) : UnitAddCircle)) = S.R^[p.length] (A.c 0) := by
        rw [← hGu, S.G_append, S.R_iter_G]
      change _ ∈ range S.c
      rw [← S.contact]
      refine ⟨?_, h1⟩
      rw [e]; exact S.R_iter_β (S.c_mem_β 0) _
    · exact (not_all_corners S j u').2 h

end AngleData

/-- **Theorem D(a)** for angle data. -/
theorem theoremD_a' {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
    [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] {N n m N' n' m' : ℕ} [NeZero N] [NeZero N']
    (A : AngleData J N n m) (A' : AngleData J' N' n' m') (H : A.toSystem.Plane) (H' : A'.toSystem.Plane) (h : J ≃ₜ J') :
    h '' range A.c = range A'.c ∧ ((n = n' ∧ m = m') ∨ (n = m' ∧ m = n')) :=
  theoremD_a H H' A.shift A'.shift h

/-- **Theorem D(b)** for angle data; `R` has a finite critical orbit (MS map). -/
theorem theoremD_b' {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
    [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J'] {N n m N' n' m' : ℕ} [NeZero N] [NeZero N']
    (A : AngleData J N n m) (A' : AngleData J' N' n' m') (H : A.toSystem.Plane) (H' : A'.toSystem.Plane)
    (hfin : (range fun k => A.R^[k] (A.c 0)).Finite) (h : J ≃ₜ J') : n = n' ∧ m = m' :=
  theoremD_b H H' A.shift A'.shift (A.split H hfin) h

end Gasket
