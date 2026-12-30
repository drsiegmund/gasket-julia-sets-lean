import Gasket.Sectors
import Gasket.Main

/-!
# The curve `τ` and the sectors: `Input` from the disc coordinate

`δ` is glued from the branches: `δ(t) = b_j(γ(mt))` on the arc `t ∈ t₀ - j/N - [0, 1/N]` (Lemma 2.4 and Proposition 4.2(c)).
Together with `Gasket/Sectors.lean` this gives all fields of `Input`, the continuity of the branches and the connectedness of `J`
(Lemma 5.1(a)).
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

theorem ang_cast_div (N : ℕ) [NeZero N] (x : ℝ) (j : ZMod N) : (N • (ang N j + (x : UnitAddCircle)) : UnitAddCircle) = ((N * x : ℝ) : UnitAddCircle) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have : N • ang N j = 0 := by
    rw [ang, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hN]; exact_mod_cast coe_int (j.val : ℤ)
  rw [nsmul_add, this, zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul]

theorem coe_eq_one {x : ℝ} (h : (x : UnitAddCircle) = 0) (h1 : 0 < x) (h2 : x ≤ 1) : x = 1 := by
  by_contra h3
  exact h1.ne' (coe_small h (by linarith) (lt_of_le_of_ne h2 h3))

/-- coincidences between closed arcs of length `1/N` -/
theorem arc_overlap (N : ℕ) [NeZero N] {i j : ZMod N} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / N)) (ht : t ∈ Icc (0 : ℝ) (1 / N))
    (h : ang N i + (s : UnitAddCircle) = ang N j + (t : UnitAddCircle)) :
    (i = j ∧ s = t) ∨ (j = i + 1 ∧ s = 1 / N ∧ t = 0) ∨ (i = j + 1 ∧ t = 1 / N ∧ s = 0) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : ((N * (s - t) : ℝ) : UnitAddCircle) = 0 := by
    have := congrArg (fun x => N • x) h
    simp only [ang_cast_div] at this
    rw [mul_sub, AddCircle.coe_sub, this, sub_self]
  have hs1 : N * s ≤ 1 := by have := (le_div_iff₀ hN).1 hs.2; linarith
  have ht1 : N * t ≤ 1 := by have := (le_div_iff₀ hN).1 ht.2; linarith
  have hs0 : 0 ≤ N * s := mul_nonneg hN.le hs.1
  have ht0 : 0 ≤ N * t := mul_nonneg hN.le ht.1
  rcases lt_trichotomy s t with h2 | h2 | h2
  · have h3 : ((N * (t - s) : ℝ) : UnitAddCircle) = 0 := by
      rw [← neg_sub s t, mul_neg, AddCircle.coe_neg, h1, neg_zero]
    have h4 := coe_eq_one h3 (mul_pos hN (sub_pos.2 h2)) (by rw [mul_sub]; linarith)
    rw [mul_sub] at h4
    have h5 : s = 0 := by have : N * s = 0 := by linarith
                          exact (mul_eq_zero.1 this).resolve_left hN.ne'
    have h6 : t = 1 / N := by rw [eq_div_iff hN.ne']; linarith
    refine Or.inr (Or.inr ⟨?_, h6, h5⟩)
    rw [h5, h6, AddCircle.coe_zero, add_zero, ← ang_one', ← ang_add] at h
    exact ang_injective N h
  · subst h2; exact Or.inl ⟨ang_injective N (add_right_cancel h), rfl⟩
  · have h4 := coe_eq_one h1 (mul_pos hN (sub_pos.2 h2)) (by rw [mul_sub]; linarith)
    rw [mul_sub] at h4
    have h5 : t = 0 := by have : N * t = 0 := by linarith
                          exact (mul_eq_zero.1 this).resolve_left hN.ne'
    have h6 : s = 1 / N := by rw [eq_div_iff hN.ne']; linarith
    refine Or.inr (Or.inl ⟨?_, h6, h5⟩)
    rw [h5, h6, AddCircle.coe_zero, add_zero, ← ang_one', ← ang_add] at h
    exact (ang_injective N h).symm

theorem nm_ang [NeZero (n + m)] (j : ZMod (n + m)) : n • ang (n + m) j + m • ang (n + m) j = 0 := by
  rw [← add_nsmul]; have := ang_cast_div (n + m) 0 j
  simpa using this

namespace Sectors

variable {Φ : ℂ → Sph} [NeZero (n + m)] {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)

/-- the angle `t₀` with `m t₀ = n θ₀` -/
noncomputable def t0 (n m : ℕ) (θ₀ : ℝ) : ℝ := n * θ₀ / m

/-- the parameter of a point of the arc `e_j` -/
noncomputable def pa (n m : ℕ) [NeZero (n + m)] (θ₀ : ℝ) (j : ZMod (n + m)) (s : ℝ) : UnitAddCircle :=
  (t0 n m θ₀ : UnitAddCircle) - ang (n + m) j - (s : UnitAddCircle)

theorem pa_cont (j : ZMod (n + m)) : Continuous (pa n m θ₀ j) :=
  (continuous_const (y := (t0 n m θ₀ : UnitAddCircle) - ang (n + m) j)).sub
    (show Continuous fun t : ℝ => (t : UnitAddCircle) from AddCircle.continuous_mk' 1)

include hm in
theorem m_pa (j : ZMod (n + m)) (s : ℝ) :
    m • pa n m θ₀ j s = n • ((θ₀ : UnitAddCircle) + ang (n + m) j) - ((m * s : ℝ) : UnitAddCircle) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : m • (t0 n m θ₀ : UnitAddCircle) = n • (θ₀ : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul, t0, mul_div_cancel₀ _ hm0]
  have h2 : m • ang (n + m) j = -(n • ang (n + m) j) := (neg_eq_of_add_eq_zero_right (nm_ang j)).symm
  rw [pa, nsmul_sub, nsmul_sub, h1, h2, sub_neg_eq_add, nsmul_add, ← AddCircle.coe_nsmul (n := m), nsmul_eq_mul]

theorem pa_surj (n m : ℕ) [NeZero (n + m)] (θ₀ : ℝ) (t : UnitAddCircle) :
    ∃ j, ∃ s ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)), t = pa n m θ₀ j s := by
  obtain ⟨j, s, h0, h1, h⟩ := angle_decomp (n + m) 0 ((t0 n m θ₀ : UnitAddCircle) - t)
  refine ⟨j, s, ⟨h0, h1.le⟩, ?_⟩
  rw [AddCircle.coe_zero, zero_add] at h
  rw [pa, sub_sub, ← h, sub_sub_cancel]

/-- the branch on the arc `e_j` -/
noncomputable def dl (Φ : ℂ → Sph) (b : ZMod (n + m) → ℂ → ℂ) (j : ZMod (n + m)) (t : UnitAddCircle) : ℂ := b j (gam Φ (m • t))

theorem pa_corner (j : ZMod (n + m)) : pa n m θ₀ j (1 / (n + m : ℕ)) = pa n m θ₀ (j + 1) 0 := by
  rw [pa, pa, ang_add, ang_one', AddCircle.coe_zero]; abel

/-- the landing map of `τ` -/
noncomputable def del (Φ : ℂ → Sph) (b : ZMod (n + m) → ℂ → ℂ) (θ₀ : ℝ) (t : UnitAddCircle) : ℂ :=
  dl Φ b (pa_surj n m θ₀ t).choose t

include T hm in
theorem dl_zero (j : ZMod (n + m)) : dl Φ b j (pa n m θ₀ j 0) = gam Φ (θ₀ + ang (n + m) j) := by
  have := T.arc j 0 ⟨le_rfl, by positivity⟩
  rw [AddCircle.coe_zero, add_zero] at this
  rw [dl, m_pa hm, mul_zero, AddCircle.coe_zero, sub_zero, this]

include T hm in
theorem dl_one (j : ZMod (n + m)) : dl Φ b j (pa n m θ₀ j (1 / (n + m : ℕ))) = gam Φ (θ₀ + ang (n + m) (j + 1)) := by
  have := T.arc j (1 / (n + m : ℕ)) ⟨by positivity, le_rfl⟩
  rw [← ang_one', add_assoc, ← ang_add] at this
  rw [dl, pa_corner, m_pa hm, mul_zero, AddCircle.coe_zero, sub_zero, this]

include T hm in
theorem del_pa (j : ZMod (n + m)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / (n + m : ℕ))) :
    del Φ b θ₀ (pa n m θ₀ j s) = dl Φ b j (pa n m θ₀ j s) := by
  obtain ⟨s', hs', h⟩ := (pa_surj n m θ₀ (pa n m θ₀ j s)).choose_spec
  rw [del]
  generalize (pa_surj n m θ₀ (pa n m θ₀ j s)).choose = i at h
  have h' : ang (n + m) i + (s' : UnitAddCircle) = ang (n + m) j + (s : UnitAddCircle) := by
    rw [pa, pa, sub_sub, sub_sub] at h; exact (sub_right_injective h).symm
  rcases arc_overlap (n + m) hs' hs h' with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · rw [T.dl_zero hm, ← T.dl_one hm, pa_corner]
  · rw [T.dl_one hm, pa_corner, T.dl_zero hm]

include D hlam hn hm

theorem dl_R (T : Sectors lam n m Φ b θ₀) (j : ZMod (n + m)) (t : UnitAddCircle) : dl Φ b j t ≠ 0 ∧ R lam n m (dl Φ b j t) = gam Φ (m • t) :=
  ⟨T.ne _ _ (D.gam_K hlam hn hm _), T.R_b _ _ (D.gam_K hlam hn hm _)⟩

include T

theorem del_cont : Continuous (del Φ b θ₀) := by
  have hcl : ∀ j, IsClosed (pa n m θ₀ j '' Icc (0 : ℝ) (1 / (n + m : ℕ))) := fun j => (isCompact_Icc.image (pa_cont j)).isClosed
  refine (locallyFinite_of_finite fun j => pa n m θ₀ j '' Icc (0 : ℝ) (1 / (n + m : ℕ))).continuous ?_ hcl fun j => ?_
  · refine eq_univ_of_forall fun t => ?_
    obtain ⟨j, s, hs, rfl⟩ := pa_surj n m θ₀ t
    exact mem_iUnion.2 ⟨j, s, hs, rfl⟩
  · have h1 : Continuous (dl Φ b j) := (T.cont j).comp_continuous ((D.gam_cont hlam hn hm).comp (continuous_nsmul m))
      fun t => D.gam_K hlam hn hm _
    refine h1.continuousOn.congr ?_
    rintro _ ⟨s, hs, rfl⟩; exact T.del_pa hm j hs

include hS

/-- a point of the arc `e_j` which is a corner has the parameter of this corner -/
theorem corner_param {j k : ZMod (n + m)} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)))
    (h : dl Φ b j (pa n m θ₀ j s) = gam Φ (θ₀ + ang (n + m) k)) : pa n m θ₀ j s = pa n m θ₀ k 0 := by
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hms : (m : ℝ) * s ≤ m / (n + m : ℕ) := by
    have := mul_le_mul_of_nonneg_left hs.2 hmr.le; rwa [mul_one_div] at this
  have hlt : (m : ℝ) / (n + m : ℕ) < 1 := by rw [div_lt_one hNr]; exact_mod_cast (by omega : m < n + m)
  have hR := congrArg (R lam n m) h
  rw [(dl_R D hlam hn hm T j _).2, D.R_gam hlam hn hm] at hR
  have h1 := D.gam_inj hlam hn hm hS hR
  rw [m_pa hm] at h1
  rcases T.corner_sectors D hlam hn hm hS (D.gam_K hlam hn hm _) h with rfl | rfl
  · rw [sub_eq_self] at h1
    have := coe_small h1 (by linarith [mul_nonneg hmr.le hs.1]) (by linarith)
    rw [(mul_eq_zero.1 this).resolve_left hmr.ne']
  · rw [← pa_corner]
    have h2 : ((m * (1 / (n + m : ℕ) - s) : ℝ) : UnitAddCircle) = 0 := by
      have e : n • ((θ₀ : UnitAddCircle) + ang (n + m) (j + 1)) = n • ((θ₀ : UnitAddCircle) + ang (n + m) j) - ((m * (1 / (n + m : ℕ)) : ℝ) : UnitAddCircle) := by
        rw [← m_pa hm, pa_corner, m_pa hm, mul_zero, AddCircle.coe_zero, sub_zero]
      rw [e] at h1
      rw [mul_sub, AddCircle.coe_sub, sub_right_injective h1, sub_self]
    have h3 : 0 ≤ m * (1 / (n + m : ℕ) - s) := mul_nonneg hmr.le (sub_nonneg.2 hs.2)
    have h4 := coe_small h2 (by linarith) (by
      rw [mul_sub, mul_one_div]; linarith [mul_nonneg hmr.le hs.1])
    have h5 := (mul_eq_zero.1 h4).resolve_left hmr.ne'
    rw [show s = 1 / (n + m : ℕ) by linarith]

theorem del_inj : Injective (del Φ b θ₀) := by
  intro x y h
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (m : ℝ) / (n + m : ℕ) < 1 := by rw [div_lt_one hNr]; exact_mod_cast (by omega : m < n + m)
  obtain ⟨i, s, hs, rfl⟩ := pa_surj n m θ₀ x
  obtain ⟨j, t, ht, rfl⟩ := pa_surj n m θ₀ y
  rw [T.del_pa hm i hs, T.del_pa hm j ht] at h
  have hR := congrArg (R lam n m) h
  rw [(dl_R D hlam hn hm T i _).2, (dl_R D hlam hn hm T j _).2] at hR
  have h1 := D.gam_inj hlam hn hm hS hR
  by_cases hij : i = j
  · subst hij
    rw [m_pa hm, m_pa hm] at h1
    have h2 : ((m * (s - t) : ℝ) : UnitAddCircle) = 0 := by rw [mul_sub, AddCircle.coe_sub, sub_right_injective h1, sub_self]
    have a1 := mul_le_mul_of_nonneg_left hs.2 hmr.le
    have a2 := mul_le_mul_of_nonneg_left ht.2 hmr.le
    rw [mul_one_div] at a1 a2
    have a3 := mul_nonneg hmr.le hs.1
    have a4 := mul_nonneg hmr.le ht.1
    have h3 := coe_small h2 (by rw [mul_sub]; linarith) (by rw [mul_sub]; linarith)
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hmr.ne')]
  · have hK := D.gam_K hlam hn hm (m • pa n m θ₀ i s)
    have h2 : b i (gam Φ (m • pa n m θ₀ i s)) = b j (gam Φ (m • pa n m θ₀ i s)) := by
      rw [show b i (gam Φ (m • pa n m θ₀ i s)) = _ from h, dl, ← h1]
    obtain ⟨k, hk⟩ := (D.crit_iff hlam hn hm T.crit₀ _).1 (T.toBranches.common_crit hlam (by omega) hm hK hij h2)
    rw [T.corner_param D hlam hn hm hS hs hk, T.corner_param D hlam hn hm hS ht (h.symm.trans hk)]

/-- **Proposition 4.2(c)**: `S̄_j ∩ τ = e_j`. -/
theorem trap_arc {j : ZMod (n + m)} {φ : UnitAddCircle} (h : (b j (gam Φ φ) : Sph) ∈ frontier (Trap lam n m)) :
    ∃ s ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)), φ = m • pa n m θ₀ j s := by
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum : (n : ℝ) / (n + m : ℕ) + m / (n + m : ℕ) = 1 := by rw [← add_div]; push_cast; exact div_self (by push_cast at hNr; exact hNr.ne')
  obtain ⟨x, hx : (x : UnitAddCircle) = n • ((θ₀ : UnitAddCircle) + ang (n + m) j) - φ⟩ :=
    QuotientAddGroup.mk_surjective (n • ((θ₀ : UnitAddCircle) + ang (n + m) j) - φ)
  set u := Int.fract x with hu
  have hu' : (u : UnitAddCircle) = n • ((θ₀ : UnitAddCircle) + ang (n + m) j) - φ := by
    rw [hu, Int.fract, AddCircle.coe_sub, hx, coe_int, sub_zero]
  have hφ : φ = n • ((θ₀ : UnitAddCircle) + ang (n + m) j) - (u : UnitAddCircle) := by rw [hu', sub_sub_cancel]
  rcases le_or_gt u (m / (n + m : ℕ)) with h1 | h1
  · refine ⟨u / m, ⟨div_nonneg (Int.fract_nonneg _) hmr.le, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hmr, one_div_mul_eq_div]; exact h1
    · rw [m_pa hm, mul_div_cancel₀ _ hmr.ne', hφ]
  · exfalso
    have hs0 : 0 < (1 - u) / n := div_pos (sub_pos.2 (Int.fract_lt_one _)) hnr
    have hs1 : (1 - u) / n < 1 / (n + m : ℕ) := by rw [div_lt_iff₀ hnr, one_div_mul_eq_div]; linarith
    have h2 := T.arc j ((1 - u) / n) ⟨hs0.le, hs1.le⟩
    have h3 : φ = n • ((θ₀ : UnitAddCircle) + ang (n + m) j + (((1 - u) / n : ℝ) : UnitAddCircle)) := by
      have e1 : ((1 : ℝ) : UnitAddCircle) = 0 := by have := coe_int 1; exact_mod_cast this
      rw [nsmul_add ((θ₀ : UnitAddCircle) + _) (((1 - u) / n : ℝ) : UnitAddCircle) n, ← AddCircle.coe_nsmul (n := n), nsmul_eq_mul,
        mul_div_cancel₀ _ hnr.ne', AddCircle.coe_sub, e1, zero_sub, ← sub_eq_add_neg, ← hφ]
    rw [← h3] at h2
    rw [h2] at h
    exact D.not_crit hlam hn hm hS T.crit₀ j hs0 hs1 (inter_subset_crit D hlam hn hm hS h)

theorem del_mem (t : UnitAddCircle) : (del Φ b θ₀ t : Sph) ∈ frontier (Trap lam n m) := by
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum : (n : ℝ) / (n + m : ℕ) + m / (n + m : ℕ) = 1 := by rw [← add_div]; push_cast; exact div_self (by push_cast at hNr; exact hNr.ne')
  obtain ⟨j, s, hs, rfl⟩ := pa_surj n m θ₀ t
  rw [T.del_pa hm j hs]
  obtain ⟨h0, hR⟩ := dl_R D hlam hn hm T j (pa n m θ₀ j s)
  have h1 : Rhat lam n m (dl Φ b j (pa n m θ₀ j s)) ∈ frontier (Bas lam n m) := by
    rw [Rhat_coe h0, hR, ← D.range_gam hlam hn hm]; exact ⟨_, rfl⟩
  rcases (preimage_frontier_Bas hlam hn hm _).1 h1 with h2 | h2
  · rw [← D.range_gam hlam hn hm] at h2
    obtain ⟨θ, hθ⟩ := h2
    have hθ' : dl Φ b j (pa n m θ₀ j s) = gam Φ θ := coe_injective hθ.symm
    refine T.crit_mem_trap D hlam hn hm hS ((D.crit_iff hlam hn hm T.crit₀ _).2 ?_)
    obtain ⟨s', hs', rfl⟩ := T.mem_arc D hlam hn hm hS (D.gam_K hlam hn hm _) hθ'
    rw [hθ', D.R_gam hlam hn hm, m_pa hm] at hR
    have h4 := D.gam_inj hlam hn hm hS hR
    rw [nsmul_add ((θ₀ : UnitAddCircle) + _) (s' : UnitAddCircle) n, sub_eq_add_neg, add_right_inj, ← sub_eq_zero, sub_neg_eq_add,
      ← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul] at h4
    have a1 := mul_le_mul_of_nonneg_left hs.2 hmr.le
    have a2 := mul_le_mul_of_nonneg_left hs'.2 hnr.le
    rw [mul_one_div] at a1 a2
    have a3 := mul_nonneg hmr.le hs.1
    have a4 := mul_nonneg hnr.le hs'.1
    rw [hθ']
    rcases eq_or_lt_of_le hs'.1 with h5 | h5
    · exact ⟨j, by rw [← h5, AddCircle.coe_zero, add_zero]⟩
    · have h6 := coe_eq_one h4 (by have := mul_pos hnr h5; linarith) (by linarith)
      have h7 : n * s' = n * (1 / (n + m : ℕ)) := by rw [mul_one_div]; linarith
      exact ⟨j + 1, by rw [mul_left_cancel₀ hnr.ne' h7, ← ang_one', add_assoc, ← ang_add]⟩
  · exact h2

theorem range_del : range (fun t => (del Φ b θ₀ t : Sph)) = frontier (Trap lam n m) := by
  refine Subset.antisymm (range_subset_iff.2 fun t => T.del_mem D hlam hn hm hS t) fun x hx => ?_
  have h1 := (preimage_frontier_Bas hlam hn hm x).2 (Or.inr hx)
  induction x using OnePoint.rec with
  | infty => exact absurd infty_mem_basin (frontier_component_disjoint (isOpen_basin hlam hn hm) _ hx)
  | coe z =>
    have hz : z ≠ 0 := by rintro rfl; exact absurd zero_mem_basin (frontier_component_disjoint (isOpen_basin hlam hn hm) _ hx)
    rw [Rhat_coe hz, ← D.range_gam hlam hn hm] at h1
    obtain ⟨φ, hφ⟩ := h1
    have hφ' : gam Φ φ = R lam n m z := coe_injective hφ
    obtain ⟨j, hj⟩ := T.toBranches.surj hlam (by omega) hm hz (hφ' ▸ D.gam_K hlam hn hm φ)
    rw [← hφ'] at hj
    rw [← hj] at hx ⊢
    obtain ⟨s, hs, rfl⟩ := T.trap_arc D hlam hn hm hS hx
    exact ⟨pa n m θ₀ j s, congrArg _ (T.del_pa hm j hs)⟩

theorem rays : RayData lam n m (gam Φ) (del Φ b θ₀) where
  cont_γ := D.gam_cont hlam hn hm
  cont_δ := T.del_cont D hlam hn hm
  ne_γ := D.gam_ne hlam hn hm
  ne_δ t := (dl_R D hlam hn hm T _ _).1
  R_γ := D.R_gam hlam hn hm
  R_δ t := (dl_R D hlam hn hm T _ _).2
  rot_γ := D.rot_gam hlam hn hm
  rot_δ t := by
    obtain ⟨j, s, hs, rfl⟩ := pa_surj n m θ₀ t
    have e : pa n m θ₀ j s - ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle) = pa n m θ₀ (j + 1) s := by
      rw [pa, pa, ang_add, ang_one']; abel
    rw [e, T.del_pa hm j hs, T.del_pa hm (j + 1) hs, dl, dl, ← T.rot _ _ (D.gam_K hlam hn hm _)]
    congr 1
    rw [m_pa hm, m_pa hm]
    have := rot_iterate (D.rot_gam hlam hn hm) n (n • ((θ₀ : UnitAddCircle) + ang (n + m) j) - ((m * s : ℝ) : UnitAddCircle))
    rw [← this]; congr 1
    rw [ang_add, ang_one', ← add_assoc, nsmul_add _ (((1 / (n + m : ℕ) : ℝ)) : UnitAddCircle) n, ← AddCircle.coe_nsmul (n := n), nsmul_eq_mul, mul_one_div]
    abel
  unl_γ := D.gam_unlinked hlam hn hm hS
  unl_δ := by
    rintro a b' a' b'' h1 - - ⟨x, s, u, v, h0, h2, h3, h4, rfl, h5, -⟩
    have h6 := T.del_inj D hlam hn hm hS h1
    rw [h5, AddCircle.coe_add, left_eq_add] at h6
    exact (h0.trans h2).ne' (coe_small h6 (by linarith) (by linarith))

omit T hS [NeZero (n + m)] in
set_option linter.unusedSectionVars false in
theorem julia_K {x : Sph} (hx : x ∈ Julia lam n m) : low x ∈ KC lam n m ∧ (low x : Sph) = x := by
  have h1 : x ∉ basin lam n m := fun h => by
    have : x ∈ frontier (basin lam n m) := hx
    rw [(isOpen_basin hlam hn hm).frontier_eq] at this; exact this.2 h
  have h2 : (low x : Sph) = x := coe_low fun h => h1 (h ▸ infty_mem_basin)
  exact ⟨fun h => h1 (h2 ▸ connectedComponentIn_subset _ _ h), h2⟩

omit T hS [NeZero (n + m)] in
theorem gam_J (θ : UnitAddCircle) : (gam Φ θ : Sph) ∈ Julia lam n m :=
  frontier_Bas_subset hlam hn hm (D.range_gam hlam hn hm ▸ ⟨θ, rfl⟩)

/-- **All fields of `Input`** (Lemmas 2.1, 2.4, 3.2, Proposition 4.2(b)-(d)) from the disc coordinate, Schoenflies and (G). -/
noncomputable def input (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) : Input lam n m where
  γ := gam Φ
  δ := del Φ b θ₀
  rays := T.rays D hlam hn hm hS
  range_γ := D.range_gam hlam hn hm
  range_δ := T.range_del D hlam hn hm hS
  G := hG
  θ₀ := θ₀
  t₀ := t0 n m θ₀
  crit₀ := T.crit₀
  crit₀' := by
    have h1 := T.del_pa hm 0 (s := 0) ⟨le_rfl, by positivity⟩
    rw [T.dl_zero hm] at h1
    simpa [pa, ang] using h1.symm
  g j x := (b j (low x) : Sph)
  R_g j x hx := by
    obtain ⟨h1, h2⟩ := julia_K D hlam hn hm hx
    rw [Rhat_coe (T.ne j _ h1), T.R_b j _ h1, h2]
  cover x hx := by
    have hR := (R_mem_Julia hlam hn hm x).2 hx
    obtain ⟨h1, h2⟩ := julia_K D hlam hn hm hR
    obtain ⟨h3, h4⟩ := julia_K D hlam hn hm hx
    have h5 : low x ≠ 0 := fun h => by
      rw [h] at h4; rw [← h4, Rhat_zero] at h2; exact coe_ne_infty _ h2
    have h6 : Rhat lam n m x = (R lam n m (low x) : Sph) := by rw [← Rhat_coe h5, h4]
    rw [h6, low_coe] at h1
    obtain ⟨j, hj⟩ := T.toBranches.surj hlam (by omega) hm h5 h1
    exact ⟨j, by rw [h6, low_coe, hj, h4]⟩
  inter i j hij := by
    rintro x ⟨⟨y, hy, rfl⟩, ⟨y', hy', h⟩⟩
    obtain ⟨h1, h2⟩ := julia_K D hlam hn hm hy
    obtain ⟨h1', h2'⟩ := julia_K D hlam hn hm hy'
    have h3 : b j (low y') = b i (low y) := coe_injective h
    have h4 : low y' = low y := by rw [← T.R_b j _ h1', h3, T.R_b i _ h1]
    rw [h4] at h3
    obtain ⟨k, hk⟩ := (D.crit_iff hlam hn hm T.crit₀ _).1 (T.toBranches.common_crit hlam (by omega) hm h1 hij h3.symm)
    have key : ∀ i, b i (low y) = gam Φ (θ₀ + ang (n + m) k) → (b i (low y) : Sph) ∈
        ({(gam Φ (θ₀ + ang (n + m) i) : Sph), (gam Φ (θ₀ + ang (n + m) i + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) : Sph)} : Set Sph) := by
      intro i hi
      rcases T.corner_sectors D hlam hn hm hS h1 hi with rfl | rfl
      · exact Or.inl (congrArg _ hi)
      · refine Or.inr ?_
        rw [← ang_one', add_assoc, ← ang_add]; exact congrArg _ hi
    exact ⟨key i hk, by have := key j (h3.trans hk); rw [h3] at this; exact this⟩
  arc_β j := by
    ext x; constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := julia_K D hlam hn hm hy
      rw [← D.range_gam hlam hn hm] at h
      obtain ⟨θ, hθ⟩ := h
      obtain ⟨s, hs, rfl⟩ := T.mem_arc D hlam hn hm hS h1 (coe_injective hθ.symm)
      exact ⟨s, hs, hθ⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨_, gam_J D hlam hn hm _, congrArg _ (T.arc j s hs)⟩, D.range_gam hlam hn hm ▸ ⟨_, rfl⟩⟩
  arc_τ j := by
    ext x; constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := julia_K D hlam hn hm hy
      have h3 := (preimage_frontier_Bas hlam hn hm _).2 (Or.inr h)
      rw [Rhat_coe (T.ne j _ h1), T.R_b j _ h1, ← D.range_gam hlam hn hm] at h3
      obtain ⟨φ, hφ⟩ := h3
      have hφ' : gam Φ φ = low y := coe_injective hφ
      beta_reduce at h ⊢
      rw [← hφ'] at h ⊢
      obtain ⟨s, hs, rfl⟩ := T.trap_arc D hlam hn hm hS h
      exact ⟨s, hs, congrArg _ (T.del_pa hm j hs)⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨_, gam_J D hlam hn hm (m • pa n m θ₀ j s), (congrArg _ (T.del_pa hm j hs)).symm⟩, T.del_mem D hlam hn hm hS _⟩

/-- the branches are continuous on `J` -/
theorem input_cont (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (j : ZMod (n + m)) :
    ContinuousOn ((T.input D hlam hn hm hS hG).g j) (Julia lam n m) :=
  continuous_coe.comp_continuousOn ((T.cont j).comp (low_continuousOn continuousOn_id fun x hx h => by
    obtain ⟨-, h2⟩ := julia_K D hlam hn hm hx
    exact coe_ne_infty _ (h2.trans h)) fun x hx => (julia_K D hlam hn hm hx).1)

end Sectors

/-- the preimages of `β` -/
def Lk (lam : ℂ) (n m k : ℕ) : Set Sph := (Rhat lam n m)^[k] ⁻¹' frontier (Bas lam n m)

/-- The preimages of `β` are dense in `J`. -/
theorem julia_dense (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {x : Sph} (hx : x ∈ Julia lam n m) : x ∈ closure (⋃ k, Lk lam n m k) := by
  have hxb : x ∉ basin lam n m := by
    have : x ∈ frontier (basin lam n m) := hx
    rw [(isOpen_basin hlam hn hm).frontier_eq] at this; exact this.2
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨V, hVW, hV, hxV, hVc⟩ : ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected V := by
    induction x using OnePoint.rec with
    | infty => exact absurd infty_mem_basin hxb
    | coe z =>
      have h1 : ((↑) : ℂ → Sph) ⁻¹' W ∈ 𝓝 z := continuous_coe.continuousAt hW
      obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
      exact ⟨(↑) '' Metric.ball z ε, image_subset_iff.2 h2, isOpen_image_coe.2 Metric.isOpen_ball, ⟨z, Metric.mem_ball_self hε, rfl⟩,
        (convex_ball z ε).isPreconnected.image _ continuous_coe.continuousOn⟩
  obtain ⟨y, hyV, hyb⟩ := mem_closure_iff.1 (frontier_subset_closure hx) V hV hxV
  have h1 : ∀ᶠ k in atTop, (Rhat lam n m)^[k] y ∈ Bas lam n m :=
    (show Tendsto (fun k => (Rhat lam n m)^[k] y) atTop (𝓝 ∞) from hyb) ((isOpen_Bas hlam hn hm).mem_nhds
      (mem_connectedComponentIn infty_mem_basin))
  obtain ⟨k, hk⟩ := h1.exists
  have hxk : (Rhat lam n m)^[k] x ∉ Bas lam n m := fun h =>
    hxb ((R_iter_mem_basin k x).1 (connectedComponentIn_subset _ _ h))
  -- the connected set `V` meets the boundary of the preimage of `B`
  have hcont := (Rhat_continuous hlam (show 1 ≤ n by omega) hm).iterate k
  by_contra hcon
  have hno : V ∩ Lk lam n m k = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro w ⟨h1, h2⟩
    exact hcon ⟨w, hVW h1, mem_iUnion.2 ⟨k, h2⟩⟩
  have hsub := hVc.subset_left_of_subset_union ((isOpen_Bas hlam hn hm).preimage hcont)
    (isClosed_closure.isOpen_compl.preimage hcont) (disjoint_left.2 fun w h1 h2 => h2 (subset_closure h1)) (fun w hw => by
      by_cases h : (Rhat lam n m)^[k] w ∈ closure (Bas lam n m)
      · by_cases h' : (Rhat lam n m)^[k] w ∈ Bas lam n m
        · exact Or.inl h'
        · exfalso; rw [eq_empty_iff_forall_notMem] at hno
          refine hno w ⟨hw, ?_⟩
          change _ ∈ frontier _
          rw [(isOpen_Bas hlam hn hm).frontier_eq]; exact ⟨h, h'⟩
      · exact Or.inr h) ⟨y, hyV, hk⟩
  exact hxk (hsub hxV)

/-- **Connectedness of `J`** (Lemma 5.1(a)), given `Input` and the continuity of the branches. -/
theorem julia_connected [NeZero (n + m)] (I : Input lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hc : ∀ j, ContinuousOn (I.g j) (Julia lam n m)) : IsPreconnected (Julia lam n m) := by
  have hLJ : ∀ k, Lk lam n m k ⊆ Julia lam n m := by
    intro k x hx
    have h1 : (Rhat lam n m)^[k] x ∈ Julia lam n m := frontier_Bas_subset hlam hn hm hx
    clear hx
    induction k with
    | zero => exact h1
    | succ k ih => rw [iterate_succ_apply', R_mem_Julia hlam hn hm] at h1; exact ih h1
  have hβ : ∀ k, frontier (Bas lam n m) ⊆ Lk lam n m k := by
    intro k x hx
    change (Rhat lam n m)^[k] x ∈ frontier (Bas lam n m)
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply']; exact (preimage_frontier_Bas hlam hn hm _).2 (Or.inl ih)
  have hβc : IsPreconnected (frontier (Bas lam n m)) := by
    rw [← I.range_γ]; exact isPreconnected_range (continuous_coe.comp I.rays.cont_γ)
  have hLc : ∀ k, IsPreconnected (Lk lam n m k) := by
    intro k
    induction k with
    | zero => exact hβc
    | succ k ih =>
      have hx0 : (I.γ I.θ₀ : Sph) ∈ frontier (Bas lam n m) := I.range_γ ▸ ⟨_, rfl⟩
      have e : Lk lam n m (k + 1) = ⋃ j, (frontier (Bas lam n m) ∪ I.g j '' Lk lam n m k) := by
        ext x; constructor
        · intro hx
          have hx' : Rhat lam n m x ∈ Lk lam n m k := by
            change (Rhat lam n m)^[k] (Rhat lam n m x) ∈ frontier (Bas lam n m); rw [← iterate_succ_apply]; exact hx
          obtain ⟨j, hj⟩ := I.cover x ((R_mem_Julia hlam hn hm x).1 (hLJ k hx'))
          exact mem_iUnion.2 ⟨j, Or.inr ⟨_, hx', hj⟩⟩
        · intro hx
          obtain ⟨j, hx | ⟨y, hy, rfl⟩⟩ := mem_iUnion.1 hx
          · exact hβ _ hx
          · change (Rhat lam n m)^[k + 1] (I.g j y) ∈ frontier (Bas lam n m)
            rw [iterate_succ_apply, I.R_g j y (hLJ k hy)]; exact hy
      rw [e]
      refine isPreconnected_iUnion ⟨_, mem_iInter.2 fun j => Or.inl hx0⟩ fun j => ?_
      -- the corner `c_j` lies in both sets
      have h1 : (I.γ (I.θ₀ + (j.val / (n + m : ℕ) : ℝ) + ((0 : ℝ) : UnitAddCircle)) : Sph) ∈
          I.g j '' Julia lam n m ∩ frontier (Bas lam n m) := by
        rw [I.arc_β j]; exact ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩
      obtain ⟨⟨y, hy, hyx⟩, h2⟩ := h1
      refine IsPreconnected.union _ h2 ⟨y, ?_, hyx⟩ hβc (ih.image _ ((hc j).mono (hLJ k)))
      refine hβ k ?_
      rw [← I.R_g j y hy, hyx]
      exact (preimage_frontier_Bas hlam hn hm _).2 (Or.inl h2)
  have hU : IsPreconnected (⋃ k, Lk lam n m k) := by
    have hx0 : (I.γ I.θ₀ : Sph) ∈ frontier (Bas lam n m) := I.range_γ ▸ ⟨_, rfl⟩
    exact isPreconnected_iUnion ⟨_, mem_iInter.2 fun k => hβ k hx0⟩ hLc
  exact hU.subset_closure (iUnion_subset hLJ) fun x hx => julia_dense hlam hn hm hx

end Gasket
