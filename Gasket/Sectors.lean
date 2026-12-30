import Gasket.Branches
import Gasket.AngleData

/-!
# Proposition 4.2(b)-(d): the arcs of the sectors

The branches are numbered such that the `j`-th one contains the arc `a_j = γ([θ_j, θ_{j+1}])`. Every point of `β` which is not critical
lies in exactly one closed sector, a critical point in exactly two (multiplicities of the roots of `P_y`).
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

namespace Branches

variable [NeZero (n + m)] {b : ZMod (n + m) → ℂ → ℂ} (h : Branches lam n m b)
include h

theorem mult {y : ℂ} (hy : y ∈ KC lam n m) (x : ℂ) :
    (P lam n m y).rootMultiplicity x = (Finset.univ.filter fun j => x = b j y).card := by
  classical
  rw [h.fact y hy, ← count_roots, Finset.prod,
    show (fun j => X - C (b j y)) = (fun a => X - C a) ∘ (fun j => b j y) from rfl,
    ← Multiset.map_map (fun a => X - C a) (fun j => b j y), roots_multiset_prod_X_sub_C, Multiset.count_map]
  rfl

/-- a common point of two sectors is critical -/
theorem common_crit (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {y : ℂ} (hy : y ∈ KC lam n m) {i j : ZMod (n + m)} (hij : i ≠ j)
    (he : b i y = b j y) : b i y ∈ Crit lam n m := by
  classical
  refine (multiple_iff hlam hn hm (y := y) ((root_iff hlam hn hm).2 ⟨h.ne i y hy, h.R_b i y hy⟩)).1 ?_
  rw [h.mult hy, Finset.one_lt_card]
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, j, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, hij⟩

/-- a critical point lies in at most two sectors -/
theorem not_three (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {y : ℂ} (hy : y ∈ KC lam n m) {i j k : ZMod (n + m)} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (h1 : b i y = b j y) (h2 : b i y = b k y) : False := by
  classical
  have hc := h.common_crit hlam (by omega) hm hy hij h1
  set c := b i y with hcd
  have hc0 : c ≠ 0 := h.ne i y hy
  have hR : R lam n m c = y := h.R_b i y hy
  have hmon := monic_P (lam := lam) (m := m) (show 1 ≤ n by omega) y
  have hr : 2 < (P lam n m y).rootMultiplicity c := by
    rw [h.mult hy, Finset.two_lt_card]
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
      k, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, hij, hik, hjk⟩
  have hd := (lt_rootMultiplicity_iff_isRoot_iterate_derivative hmon.ne_zero).1 hr 2 le_rfl
  -- the second derivative at `c`
  have hd' : ((n + m : ℕ) : ℂ) * ((n + m - 1 : ℕ) : ℂ) * c ^ (n + m - 2) - y * (m * ((m - 1 : ℕ) : ℂ) * c ^ (m - 2)) = 0 := by
    have e : (derivative^[2] (P lam n m y)).eval c = 0 := hd
    rw [← e]
    simp only [P, iterate_succ, iterate_zero, Function.comp_apply, id_eq, derivative_add, derivative_sub, derivative_C,
      derivative_C_mul, derivative_X_pow, derivative_mul, derivative_natCast, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      eval_natCast, zero_mul, zero_add, zero_sub, eval_neg, map_natCast, eval_zero, derivative_neg]
    have e1 : n + m - 1 - 1 = n + m - 2 := by omega
    have e2 : m - 1 - 1 = m - 2 := by omega
    simp only [e1, e2]; ring
  have hv := crit_value (show 1 ≤ n by omega) hm hc0 hc
  rw [hR] at hv
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : (((n + m : ℕ) : ℂ) * n) * c ^ (n + m) = 0 := by
    have a1 : c ^ (n + m) = c ^ 2 * c ^ (n + m - 2) := by rw [← pow_add]; congr 1; omega
    have a2 : (((m - 1 : ℕ) : ℂ)) * c ^ m = c ^ 2 * (((m - 1 : ℕ) : ℂ) * c ^ (m - 2)) := by
      rcases Nat.lt_or_ge m 2 with h3 | h3
      · have : m - 1 = 0 := by omega
        rw [this]; simp
      · have : c ^ m = c ^ 2 * c ^ (m - 2) := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
    have a3 : ((n + m - 1 : ℕ) : ℂ) = n + m - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have a4 : ((m - 1 : ℕ) : ℂ) = m - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have a5 : y * m = ((n + m : ℕ) : ℂ) * c ^ n := by rw [hv]; field_simp
    have a6 : c ^ (n + m) = c ^ n * c ^ m := pow_add _ _ _
    calc (((n + m : ℕ) : ℂ) * n) * c ^ (n + m)
        = c ^ 2 * (((n + m : ℕ) : ℂ) * ((n + m - 1 : ℕ) : ℂ) * c ^ (n + m - 2) - y * (m * ((m - 1 : ℕ) : ℂ) * c ^ (m - 2))) := by
          have b1 : c ^ 2 * (((n + m : ℕ) : ℂ) * ((n + m - 1 : ℕ) : ℂ) * c ^ (n + m - 2))
              = ((n + m : ℕ) : ℂ) * ((n + m - 1 : ℕ) : ℂ) * c ^ (n + m) := by rw [a1]; ring
          have b2 : c ^ 2 * (y * (m * ((m - 1 : ℕ) : ℂ) * c ^ (m - 2)))
              = ((n + m : ℕ) : ℂ) * (((m - 1 : ℕ) : ℂ)) * c ^ (n + m) := by
            calc c ^ 2 * (y * (m * ((m - 1 : ℕ) : ℂ) * c ^ (m - 2)))
                = (y * m) * (c ^ 2 * (((m - 1 : ℕ) : ℂ) * c ^ (m - 2))) := by ring
              _ = _ := by rw [← a2, a5, a6]; ring
          rw [mul_sub, b1, b2, a3, a4]; ring
      _ = 0 := by rw [hd', mul_zero]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN0 : ((n + m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact mul_ne_zero (mul_ne_zero hN0 hn0) (pow_ne_zero _ hc0) key

theorem surj (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {z : ℂ} (hz : z ≠ 0) (hK : R lam n m z ∈ KC lam n m) :
    ∃ j, b j (R lam n m z) = z := by
  have h1 : (P lam n m (R lam n m z)).IsRoot z := (root_iff hlam hn hm).2 ⟨hz, rfl⟩
  rw [IsRoot, h.fact _ hK, eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨j, -, hj⟩ := h1
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj.symm⟩

theorem shift (k : ZMod (n + m)) : Branches lam n m fun j => b (j + k) where
  cont j := h.cont _
  ne j := h.ne _
  R_b j := h.R_b _
  rot j y hy := by
    have := h.rot (j + k) y hy
    rwa [show j + k + 1 = j + 1 + k by ring] at this
  fact y hy := by
    rw [h.fact y hy]
    exact (Equiv.prod_comp (Equiv.addRight k) fun j => X - C (b j y)).symm

end Branches

theorem ang_one' (N : ℕ) [NeZero N] : ang N 1 = ((1 / N : ℝ) : UnitAddCircle) := by
  have := ang_intCast N 1
  rw [Int.cast_one, Int.cast_one] at this; exact this

/-- real numbers with the same class differ by an integer; small ones are equal -/
theorem coe_small {x : ℝ} (h : (x : UnitAddCircle) = 0) (h1 : -1 < x) (h2 : x < 1) : x = 0 := by
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hk
  rw [← hk] at h1 h2
  have a1 : -1 < k := by exact_mod_cast h1
  have a2 : k < 1 := by exact_mod_cast h2
  have : k = 0 := by omega
  rw [← hk, this, Int.cast_zero]

/-- every angle is `θ₀ + i/N + s` with `0 ≤ s < 1/N` -/
theorem angle_decomp (N : ℕ) [NeZero N] (θ₀ : ℝ) (θ : UnitAddCircle) :
    ∃ (i : ZMod N) (s : ℝ), 0 ≤ s ∧ s < 1 / N ∧ θ = θ₀ + ang N i + (s : UnitAddCircle) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨x, hx' : (x : UnitAddCircle) = θ - (θ₀ : UnitAddCircle)⟩ := QuotientAddGroup.mk_surjective (θ - (θ₀ : UnitAddCircle))
  refine ⟨((⌊N * x⌋ : ℤ) : ZMod N), x - ⌊N * x⌋ / N, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hN]; have := Int.floor_le (N * x); linarith
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN]; have := Int.lt_floor_add_one (N * x); linarith
  · rw [ang_intCast, add_assoc, ← AddCircle.coe_add, add_sub_cancel, hx']; abel

/-- The numbered sectors. -/
structure Sectors (lam : ℂ) (n m : ℕ) [NeZero (n + m)] (Φ : ℂ → Sph) (b : ZMod (n + m) → ℂ → ℂ) (θ₀ : ℝ) : Prop
    extends Branches lam n m b where
  crit₀ : gam Φ θ₀ ∈ Crit lam n m
  arc : ∀ j, ∀ s ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)), b j (gam Φ (n • ((θ₀ : UnitAddCircle) + ang (n + m) j + (s : UnitAddCircle)))) =
    gam Φ ((θ₀ : UnitAddCircle) + ang (n + m) j + (s : UnitAddCircle))

namespace DiscCoord

variable {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include D hlam hn hm

theorem gam_K (θ : UnitAddCircle) : gam Φ θ ∈ KC lam n m := fun h => by
  have h1 : (gam Φ θ : Sph) ∈ frontier (Bas lam n m) := D.range_gam hlam hn hm ▸ ⟨θ, rfl⟩
  rw [(isOpen_Bas hlam hn hm).frontier_eq] at h1; exact h1.2 h

theorem gam_add_ang [NeZero (n + m)] (θ : UnitAddCircle) (j : ZMod (n + m)) :
    gam Φ (θ + ang (n + m) j) = omega (n + m) ^ j.val * gam Φ θ := rot_iterate (D.rot_gam hlam hn hm) j.val θ

theorem crit_iff [NeZero (n + m)] {θ₀ : ℝ} (hc : gam Φ θ₀ ∈ Crit lam n m) (z : ℂ) :
    z ∈ Crit lam n m ↔ ∃ j : ZMod (n + m), z = gam Φ (θ₀ + ang (n + m) j) := by
  have hN : n + m ≠ 0 := by omega
  have hc0 := crit_ne_zero hlam (show 1 ≤ n by omega) hm hc
  constructor
  · intro hz
    have h1 : (z / gam Φ θ₀) ^ (n + m) = 1 := by
      have a1 : z ^ (n + m) = m * lam / n := hz
      have a2 : gam Φ θ₀ ^ (n + m) = m * lam / n := hc
      rw [div_pow, a1, a2, div_self]; rw [← a2]; exact pow_ne_zero _ hc0
    obtain ⟨k, hk, h2⟩ := (omega_prim hN).eq_pow_of_pow_eq_one h1
    refine ⟨(k : ZMod (n + m)), ?_⟩
    rw [D.gam_add_ang hlam hn hm, ZMod.val_natCast, Nat.mod_eq_of_lt hk, h2, div_mul_cancel₀ _ hc0]
  · rintro ⟨j, rfl⟩
    rw [D.gam_add_ang hlam hn hm]
    change (_ * gam Φ θ₀) ^ (n + m) = _
    rw [mul_pow, ← pow_mul, mul_comm j.val, pow_mul, omega_pow_self hN, one_pow, one_mul]; exact hc

/-- the points of `β` between two neighbouring critical points are not critical -/
theorem not_crit [NeZero (n + m)] (hS : Schoenflies) {θ₀ : ℝ} (hc : gam Φ θ₀ ∈ Crit lam n m) (j : ZMod (n + m)) {s : ℝ}
    (h0 : 0 < s) (h1 : s < 1 / (n + m : ℕ)) : gam Φ (θ₀ + ang (n + m) j + (s : UnitAddCircle)) ∉ Crit lam n m := by
  intro h
  obtain ⟨i, hi⟩ := (D.crit_iff hlam hn hm hc _).1 h
  have h2 := D.gam_inj hlam hn hm hS hi
  have hN : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  rw [add_assoc, add_right_inj] at h2
  have h3 : ((((n + m : ℕ) : ℝ) * s : ℝ) : UnitAddCircle) = 0 := by
    have hz : ∀ j : ZMod (n + m), (n + m) • ang (n + m) j = 0 := fun j => by
      rw [ang, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne']; exact_mod_cast coe_int (j.val : ℤ)
    have h4 := congrArg (fun t => (n + m) • t) h2
    simp only [nsmul_add, hz, zero_add] at h4
    rwa [← AddCircle.coe_nsmul, nsmul_eq_mul] at h4
  have h5 := coe_small h3 (by have := mul_pos hN h0; linarith) (by rwa [mul_comm, ← lt_div_iff₀ hN])
  exact (mul_pos hN h0).ne' h5

theorem exists_sectors [NeZero (n + m)] (hS : Schoenflies) (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) :
    ∃ b θ₀, Sectors lam n m Φ b θ₀ := by
  obtain ⟨b, hb⟩ := D.exists_branches hlam hn hm hS hG
  have hN : n + m ≠ 0 := by omega
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (m * lam / n : ℂ) (Nat.pos_of_ne_zero hN)
  have hc' : c ∈ Crit lam n m := hc
  have h1 := hG c hc'
  rw [← D.range_gam hlam hn hm] at h1
  obtain ⟨θ, hθ⟩ := h1
  obtain ⟨θ₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hθ' : gam Φ (θ₀ : UnitAddCircle) = c := coe_injective hθ
  have hcr : gam Φ (θ₀ : UnitAddCircle) ∈ Crit lam n m := hθ' ▸ hc'
  -- membership of `γ(θ)` in the `j`-th sector
  let M : ZMod (n + m) → UnitAddCircle → Prop := fun j θ => b j (gam Φ (n • θ)) = gam Φ θ
  have hγ := D.gam_cont hlam hn hm
  have hMc : ∀ j, IsClosed {θ | M j θ} := fun j =>
    isClosed_eq ((hb.cont j).comp_continuous (hγ.comp (continuous_nsmul n)) fun θ => D.gam_K hlam hn hm _) hγ
  have hMcov : ∀ θ, ∃ j, M j θ := fun θ => by
    obtain ⟨j, hj⟩ := hb.surj hlam (by omega) hm (D.gam_ne hlam hn hm θ) (by rw [D.R_gam hlam hn hm]; exact D.gam_K hlam hn hm _)
    rw [D.R_gam hlam hn hm] at hj; exact ⟨j, hj⟩
  have hMu : ∀ i j θ, i ≠ j → M i θ → M j θ → gam Φ θ ∈ Crit lam n m := fun i j θ hij h1 h2 => by
    have := hb.common_crit hlam (by omega) hm (D.gam_K hlam hn hm _) hij (h1.trans h2.symm)
    rwa [show b i (gam Φ (n • θ)) = gam Φ θ from h1] at this
  have hMr : ∀ j θ, M j θ → M (j + 1) (θ + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) := fun j θ h1 => by
    change b (j + 1) _ = _
    have e : gam Φ (n • (θ + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle))) = omega (n + m) ^ n * gam Φ (n • θ) := by
      rw [nsmul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]
      exact rot_iterate (D.rot_gam hlam hn hm) n _
    rw [e, hb.rot j _ (D.gam_K hlam hn hm _), D.rot_gam hlam hn hm]
    exact congrArg _ h1
  -- the first arc lies in one sector
  let p : ℝ → UnitAddCircle := fun s => (θ₀ : UnitAddCircle) + (s : UnitAddCircle)
  have hp : Continuous p := continuous_const.add (AddCircle.continuous_mk' 1)
  have hnc : ∀ s ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ)), gam Φ (p s) ∉ Crit lam n m := fun s hs => by
    have := D.not_crit hlam hn hm hS hcr 0 hs.1 hs.2
    rwa [show ang (n + m) 0 = 0 by simp [ang], add_zero] at this
  have hmid : (1 : ℝ) / (n + m : ℕ) / 2 ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ)) := by
    have : (0 : ℝ) < 1 / (n + m : ℕ) := by positivity
    constructor <;> linarith
  obtain ⟨k, hk⟩ := hMcov (p ((1 : ℝ) / (n + m : ℕ) / 2))
  have hIoo : ∀ s ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ)), M k (p s) := by
    intro s hs
    by_contra hcon
    obtain ⟨i, hi⟩ := hMcov (p s)
    have hik : i ≠ k := by rintro rfl; exact hcon hi
    have hcl : IsClosed (⋃ i ∈ {i | i ≠ k}, {s | M i (p s)}) :=
      (Set.toFinite _).isClosed_biUnion fun i _ => (hMc i).preimage hp
    obtain ⟨t, ht, h1, h2⟩ := isPreconnected_closed_iff.1 (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1 / (n + m : ℕ))) _ _
      ((hMc k).preimage hp) hcl (fun t _ => by
        obtain ⟨j, hj⟩ := hMcov (p t)
        by_cases h : j = k
        · subst h; exact Or.inl hj
        · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)) ⟨_, hmid, hk⟩ ⟨s, hs, mem_iUnion₂.2 ⟨i, hik, hi⟩⟩
    obtain ⟨j, hj, h2⟩ := mem_iUnion₂.1 h2
    exact hnc t ht (hMu j k _ hj h2 h1)
  have hIcc : ∀ s ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)), M k (p s) := by
    intro s hs
    have : (0 : ℝ) ≠ 1 / (n + m : ℕ) := by positivity
    rw [← closure_Ioo this] at hs
    exact closure_minimal (t := {s | M k (p s)}) hIoo ((hMc k).preimage hp) hs
  refine ⟨fun j => b (j + k), θ₀, { hb.shift k with crit₀ := hcr, arc := ?_ }⟩
  have hnat : ∀ (i : ℕ), ∀ s ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)),
      M ((i : ZMod (n + m)) + k) ((θ₀ : UnitAddCircle) + ((i / (n + m : ℕ) : ℝ) : UnitAddCircle) + (s : UnitAddCircle)) := by
    intro i s hs
    induction i with
    | zero => simpa using hIcc s hs
    | succ i ih =>
      have h2 := hMr _ _ ih
      have e1 : ((i + 1 : ℕ) : ZMod (n + m)) + k = (i : ZMod (n + m)) + k + 1 := by push_cast; ring
      have e2 : ((((i + 1 : ℕ) : ℝ) / (n + m : ℕ) : ℝ) : UnitAddCircle)
          = ((i / (n + m : ℕ) : ℝ) : UnitAddCircle) + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_add]; congr 1; push_cast; ring
      rw [e1, e2]
      convert h2 using 1; abel
  intro j s hs
  have h2 := hnat j.val s hs
  rwa [ZMod.natCast_zmod_val] at h2

end DiscCoord

namespace Sectors

variable {Φ : ℂ → Sph} [NeZero (n + m)] {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
include T D hlam hn hm hS

/-- the corner `c_i` lies in the sectors `i` and `i - 1` and in no other -/
theorem corner_sectors {i j : ZMod (n + m)} {y : ℂ} (hy : y ∈ KC lam n m) (h : b j y = gam Φ (θ₀ + ang (n + m) i)) :
    j = i ∨ j + 1 = i := by
  have hN : (0 : ℝ) ≤ 1 / (n + m : ℕ) := by positivity
  have hR : y = gam Φ (n • ((θ₀ : UnitAddCircle) + ang (n + m) i)) := by
    rw [← T.R_b j y hy, h, D.R_gam hlam hn hm]
  have h1 := T.arc i 0 ⟨le_rfl, hN⟩
  have h2 := T.arc (i - 1) (1 / (n + m : ℕ)) ⟨hN, le_rfl⟩
  have e : (θ₀ : UnitAddCircle) + ang (n + m) (i - 1) + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle) = θ₀ + ang (n + m) i := by
    rw [← ang_one', add_assoc, ← ang_add, sub_add_cancel]
  rw [e, ← hR] at h2
  rw [AddCircle.coe_zero, add_zero, ← hR] at h1
  by_contra hcon
  push Not at hcon
  have hne : i ≠ i - 1 := fun h => by
    have : Fact (1 < n + m) := ⟨by omega⟩
    have : (1 : ZMod (n + m)) = 0 := by linear_combination h
    exact one_ne_zero this
  exact T.toBranches.not_three hlam hn hm hy hcon.1 (fun h => hcon.2 (by rw [h]; ring)) hne (h.trans h1.symm) (h.trans h2.symm)

/-- **Proposition 4.2(c)**: `S̄_j ∩ β = a_j`. -/
theorem mem_arc {j : ZMod (n + m)} {y : ℂ} (hy : y ∈ KC lam n m) {θ : UnitAddCircle} (h : b j y = gam Φ θ) :
    ∃ s ∈ Icc (0 : ℝ) (1 / (n + m : ℕ)), θ = θ₀ + ang (n + m) j + (s : UnitAddCircle) := by
  have hN : (0 : ℝ) ≤ 1 / (n + m : ℕ) := by positivity
  obtain ⟨i, s, h0, h1, rfl⟩ := angle_decomp (n + m) θ₀ θ
  have hR : y = gam Φ (n • ((θ₀ : UnitAddCircle) + ang (n + m) i + (s : UnitAddCircle))) := by
    rw [← T.R_b j y hy, h, D.R_gam hlam hn hm]
  by_cases hij : j = i
  · subst hij; exact ⟨s, ⟨h0, h1.le⟩, rfl⟩
  have h2 := T.arc i s ⟨h0, h1.le⟩
  rw [← hR] at h2
  have hcr := T.toBranches.common_crit hlam (by omega) hm hy hij (h.trans h2.symm)
  rw [h] at hcr
  have hs : s = 0 := by
    by_contra hs
    exact D.not_crit hlam hn hm hS T.crit₀ i (lt_of_le_of_ne h0 (Ne.symm hs)) h1 hcr
  subst hs
  rw [AddCircle.coe_zero, add_zero] at h ⊢
  rcases T.corner_sectors D hlam hn hm hS hy h with h3 | h3
  · exact absurd h3 hij
  · refine ⟨1 / (n + m : ℕ), ⟨hN, le_rfl⟩, ?_⟩
    rw [← ang_one', add_assoc, ← ang_add, h3]

/-- **`β ∩ τ = Crit`** (Corollary 3.4), first half -/
theorem crit_mem_trap {c : ℂ} (hc : c ∈ Crit lam n m) : (c : Sph) ∈ frontier (Trap lam n m) := by
  obtain ⟨j, rfl⟩ := (D.crit_iff hlam hn hm T.crit₀ c).1 hc
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  let v : ℝ → UnitAddCircle := fun t => n • ((θ₀ : UnitAddCircle) + ang (n + m) j) - (t : UnitAddCircle)
  have hv : Continuous v := (continuous_const (y := n • ((θ₀ : UnitAddCircle) + ang (n + m) j))).sub
    (show Continuous fun t : ℝ => (t : UnitAddCircle) from AddCircle.continuous_mk' 1)
  let x : ℝ → ℂ := fun t => b j (gam Φ (v t))
  have hx : Continuous x := (T.cont j).comp_continuous ((D.gam_cont hlam hn hm).comp hv) fun t => D.gam_K hlam hn hm _
  have hx0 : x 0 = gam Φ (θ₀ + ang (n + m) j) := by
    have := T.arc j 0 ⟨le_rfl, by positivity⟩
    change b j (gam Φ (_ - _)) = _
    rw [AddCircle.coe_zero, sub_zero]; rwa [AddCircle.coe_zero, add_zero] at this
  have hmem : ∀ t ∈ Ioo (0 : ℝ) (m / (n + m : ℕ)), (x t : Sph) ∈ frontier (Trap lam n m) := by
    intro t ht
    have hK := D.gam_K hlam hn hm (v t)
    have h1 : Rhat lam n m (x t) ∈ frontier (Bas lam n m) := by
      rw [Rhat_coe (T.ne j _ hK), T.R_b j _ hK, ← D.range_gam hlam hn hm]; exact ⟨_, rfl⟩
    rcases (preimage_frontier_Bas hlam hn hm _).1 h1 with h2 | h2
    · exfalso
      rw [← D.range_gam hlam hn hm] at h2
      obtain ⟨θ, hθ⟩ := h2
      have hθ' : b j (gam Φ (v t)) = gam Φ θ := coe_injective hθ.symm
      obtain ⟨s, hs, rfl⟩ := T.mem_arc D hlam hn hm hS hK hθ'
      have h3 := congrArg (R lam n m) hθ'
      rw [T.R_b j _ hK, D.R_gam hlam hn hm] at h3
      have h4 := D.gam_inj hlam hn hm hS h3
      change _ - _ = _ at h4
      rw [nsmul_add ((θ₀ : UnitAddCircle) + _) (s : UnitAddCircle) n, sub_eq_add_neg, add_right_inj, neg_eq_iff_add_eq_zero, ← AddCircle.coe_nsmul, ← AddCircle.coe_add,
        nsmul_eq_mul] at h4
      have hns : (n : ℝ) * s ≤ n / (n + m : ℕ) := by
        have := mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg (α := ℝ) n); rwa [mul_one_div] at this
      have hns0 : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs.1
      have hsum : (n : ℝ) / (n + m : ℕ) + m / (n + m : ℕ) = 1 := by
        rw [← add_div]; push_cast; exact div_self (by push_cast at hNr; exact hNr.ne')
      have := coe_small h4 (by linarith [ht.1]) (by linarith [ht.2])
      linarith [ht.1]
    · exact h2
  have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (m / (n + m : ℕ))) := by
    rw [closure_Ioo (by positivity)]; exact ⟨le_rfl, by positivity⟩
  have h1 := closure_minimal (t := (fun t => (x t : Sph)) ⁻¹' frontier (Trap lam n m)) hmem
    (isClosed_frontier.preimage (continuous_coe.comp hx)) h0
  have h1 : (x 0 : Sph) ∈ frontier (Trap lam n m) := h1
  rwa [hx0] at h1

omit T [NeZero (n + m)] in
/-- **`β ∩ τ = Crit`** (Corollary 3.4), second half: `R` is injective near a point `x ∈ β ∩ τ` which is not critical, but every
point of `B` near `R(x)` has a preimage in `B` near `x`. -/
theorem inter_subset_crit {θ : UnitAddCircle} (hx : (gam Φ θ : Sph) ∈ frontier (Trap lam n m)) : gam Φ θ ∈ Crit lam n m := by
  by_contra hcr
  obtain ⟨U, hU, hxU, hi⟩ := locally_injective (lam := lam) (m := m) (show 1 ≤ n by omega) (D.gam_ne hlam hn hm θ) hcr
  set e := ee (-θ) with he
  have hen : ‖e‖ = 1 := ee_norm _
  have hΦe : Φ e = (gam Φ θ : Sph) := (D.coe_gam hlam hn hm θ).symm
  have hcb : e ∈ Metric.closedBall (0 : ℂ) 1 := mem_cb.2 hen.le
  -- a neighbourhood of `e`
  obtain ⟨O, hO, heO, hOU⟩ := mem_nhdsWithin.1 ((D.cont e hcb) (hU.mem_nhds (hΦe ▸ hxU)))
  -- `n`-th powers of points of `O` fill a neighbourhood of `eⁿ`
  have hne : e ≠ 0 := norm_pos_iff.1 (by rw [hen]; exact one_pos)
  have hpow : (fun z : ℂ => z ^ n) '' O ∈ 𝓝 (e ^ n) := by
    have hd := hasStrictDerivAt_pow n e
    have hd0 : (n : ℂ) * e ^ (n - 1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hne)
    rw [← hd.map_nhds_eq hd0]; exact image_mem_map (hO.mem_nhds heO)
  obtain ⟨O', hO's, hO', heO'⟩ := mem_nhds_iff.1 hpow
  -- the complement of `O'` in the closed disc has a compact image which misses `R(x)`
  have hKc : IsCompact (Φ '' (Metric.closedBall 0 1 \ O')) :=
    ((isCompact_closedBall (0 : ℂ) 1).diff hO').image_of_continuousOn (D.cont.mono sdiff_subset)
  have hRx : Rhat lam n m (gam Φ θ) = Φ (e ^ n) := by rw [← hΦe, D.conj e hcb]
  have hen' : ‖e ^ n‖ = 1 := by rw [norm_pow, hen, one_pow]
  have hoff : Rhat lam n m (gam Φ θ) ∉ Φ '' (Metric.closedBall 0 1 \ O') := by
    rw [hRx]; rintro ⟨w, ⟨hw, hwO⟩, h⟩
    exact hwO (D.inj_closed hlam hn hm hS hw (mem_cb.2 hen'.le) h ▸ heO')
  have hW : IsOpen (U ∩ Rhat lam n m ⁻¹' (Φ '' (Metric.closedBall 0 1 \ O'))ᶜ) :=
    hU.inter (hKc.isClosed.isOpen_compl.preimage (Rhat_continuous hlam (by omega) hm))
  obtain ⟨x', ⟨hx'U, hx'⟩, hx'T⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _ hW ⟨hxU, hoff⟩
  have hR' : Rhat lam n m x' ∈ Bas lam n m := by
    have : x' ∈ Rhat lam n m ⁻¹' Bas lam n m := preimage_Bas hlam hn hm ▸ Or.inr hx'T
    exact this
  rw [← D.img] at hR'
  obtain ⟨w, hw, hwx⟩ := hR'
  have hwO : w ∈ O' := by
    by_contra h; exact hx' ⟨w, ⟨Metric.ball_subset_closedBall hw, h⟩, hwx⟩
  obtain ⟨u, huO, rfl⟩ := hO's hwO
  have hu1 : ‖u‖ < 1 := by
    have := mem_b.1 hw; rw [norm_pow] at this
    by_contra h; exact absurd this (not_lt.2 (one_le_pow₀ (not_lt.1 h)))
  have huU : Φ u ∈ U := hOU ⟨huO, mem_cb.2 hu1.le⟩
  have h1 : Φ u = x' := hi huU hx'U (by rw [D.conj u (mem_cb.2 hu1.le), ← hwx])
  -- but `B ∩ T = ∅`
  have h2 := D.mem_Bas hu1
  rw [h1] at h2
  have h3 : Bas lam n m = Trap lam n m := (connectedComponentIn_eq h2).trans (connectedComponentIn_eq hx'T).symm
  exact D.zero_mem_KC hn (h3 ▸ mem_connectedComponentIn zero_mem_basin)

end Sectors

end Gasket
