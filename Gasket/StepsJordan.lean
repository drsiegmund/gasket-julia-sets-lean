import Gasket.BlocksRest
import Gasket.BlocksABC
import Gasket.BlocksSectors
import Gasket.General

/-!
# Step-level refinement of Sections 3 and 4

As in `StepsSetting.lean`: steps of the reasons, one theorem each.
-/

namespace Gasket.StepsJordan

open Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-! ### Lemma "No rotational coincidences" -/

/-- `ω^k ≠ 1` if `N` does not divide `k` -/
theorem rot_2 {N : ℕ} (hN : N ≠ 0) {k : ℤ} (hk : ¬ (N : ℤ) ∣ k) : omega N ^ k ≠ 1 := fun h =>
  hk ((omega_prim hN).zpow_eq_one_iff_dvd k |>.1 h)

/-- `β` and `τ` contain neither `0` nor `∞` -/
theorem rot_3 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∞ ∉ frontier (Bas lam n m) ∧ ((0 : ℂ) : Sph) ∉ frontier (Bas lam n m) ∧ ∞ ∉ frontier (Trap lam n m) ∧ ((0 : ℂ) : Sph) ∉ frontier (Trap lam n m) := by
  refine ⟨infty_notMem_frontier hlam hn hm, zero_notMem_frontier hlam hn hm, fun h => ?_, fun h => ?_⟩
  · exact frontier_component_disjoint (isOpen_basin hlam hn hm) _ h infty_mem_basin
  · exact frontier_component_disjoint (isOpen_basin hlam hn hm) _ h zero_mem_basin

/-! ### Lemma "Rays do not cross" -/

/-- a point of a curve which is the boundary of two domains: every neighbourhood meets both -/
theorem unlinked_4 {W₁ W₂ Γ D : Set Sph} (h1 : frontier W₁ = Γ) (h2 : frontier W₂ = Γ) {x : Sph} (hx : x ∈ Γ) (hD : D ∈ 𝓝 x) :
    (D ∩ W₁).Nonempty ∧ (D ∩ W₂).Nonempty :=
  ⟨mem_closure_iff_nhds.1 (frontier_subset_closure (h1 ▸ hx)) D hD, mem_closure_iff_nhds.1 (frontier_subset_closure (h2 ▸ hx)) D hD⟩

/-- if `V ⊆ W` and `∂W = Γ`, then the closure of `V` lies in `W ∪ Γ` -/
theorem unlinked_5 {V W Γ : Set Sph} (h : V ⊆ W) (hΓ : frontier W = Γ) : closure V ⊆ W ∪ Γ := by
  rw [← hΓ, ← closure_eq_self_union_frontier]; exact closure_mono h

/-! ### Lemma "Co-landing angles are close" -/

/-- `a' = a + 1/N` and `b' = b + 1/N` are linked with `a`, `b = a + s`, if `1/N < s < 1 - 1/N` -/
theorem close_3 {N : ℕ} (hN : 0 < N) {x s : ℝ} (h1 : 1 / (N : ℝ) < s) (h2 : s < 1 - 1 / (N : ℝ)) :
    Linked (x : UnitAddCircle) ((x + s : ℝ) : UnitAddCircle) ((x : UnitAddCircle) + ((1 / N : ℝ) : UnitAddCircle))
      (((x + s : ℝ) : UnitAddCircle) + ((1 / N : ℝ) : UnitAddCircle)) := by
  have h0 : (0 : ℝ) < 1 / N := by positivity
  exact ⟨x, s, 1 / N, s + 1 / N, h0, h1, by linarith, by linarith, rfl, rfl, Or.inl ⟨(AddCircle.coe_add _ _ _).symm, by rw [← AddCircle.coe_add, add_assoc]⟩⟩

/-! ### Block "Rays of `B` do not land together" -/

/-- equation (pole): `1 - nd > 1 - n/N = m/N ≥ 1/N` -/
theorem gap_3 (hn : 1 ≤ n) (hm : 1 ≤ m) {d : ℝ} (hd : d < 1 / ((n + m : ℕ) : ℝ)) :
    1 - n * d > 1 - n / ((n + m : ℕ) : ℝ) ∧ 1 - n / ((n + m : ℕ) : ℝ) = m / ((n + m : ℕ) : ℝ) ∧ m / ((n + m : ℕ) : ℝ) ≥ 1 / ((n + m : ℕ) : ℝ) := by
  have h0 : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨?_, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left hd hn'
    rw [mul_one_div] at this; linarith
  · field_simp; push_cast; ring
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hm) h0.le

/-- the supremum argument: if `D` is a bounded nonempty set of numbers `≥ 0` with `n D ⊆ D`, then `sup D = 0` -/
theorem gap_5 (hn : 2 ≤ n) {D : Set ℝ} (hne : D.Nonempty) (hb : BddAbove D) (h0 : ∀ d ∈ D, 0 ≤ d) (hD : ∀ d ∈ D, n * d ∈ D) :
    n * sSup D ≤ sSup D ∧ sSup D = 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : n * sSup D ≤ sSup D := by
    rw [← le_div_iff₀' (by linarith)]
    exact csSup_le hne fun d hd => (le_div_iff₀' (by linarith)).2 (le_csSup hb (hD d hd))
  obtain ⟨d, hd⟩ := hne
  have h2 := (h0 d hd).trans (le_csSup hb hd)
  exact ⟨h1, by nlinarith⟩

/-! ### Block "Rays of `T` do not land together" -/

/-- if `ms = mt` and `s ≠ t`, then `|s - t| ≥ 1/m` -/
theorem follows_2 (hm : 1 ≤ m) {s t : UnitAddCircle} (h : m • s = m • t) (hst : s ≠ t) : 1 / (m : ℝ) ≤ ‖s - t‖ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra hcon
  have h1 : (m : ℝ) * ‖s - t‖ < 1 := by
    have := mul_lt_mul_of_pos_left (not_le.1 hcon) hm'
    rwa [mul_one_div_cancel hm'.ne'] at this
  have h2 := norm_nsmul_eq h1.le
  rw [nsmul_sub, h, sub_self, norm_zero] at h2
  have h3 : 0 < ‖s - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hst)
  rcases min_choice ((m : ℝ) * ‖s - t‖) (1 - m * ‖s - t‖) with h4 | h4
  · rw [h4] at h2; exact absurd h2 (mul_pos hm' h3).ne
  · rw [h4] at h2; linarith

/-! ### Block "The preimages of a point of `β`" -/

/-- the left-hand side is `z^m (R(z) - y)`, and it is `λ` at `z = 0` -/
theorem oneeq_1 (hn : 1 ≤ n) (hm : 1 ≤ m) (y : ℂ) :
    (∀ z : ℂ, z ≠ 0 → z ^ (n + m) - y * z ^ m + lam = z ^ m * (R lam n m z - y)) ∧ (0 : ℂ) ^ (n + m) - y * 0 ^ m + lam = lam := by
  refine ⟨fun z hz => ?_, by rw [zero_pow (by omega), zero_pow (by omega)]; ring⟩
  have := pow_ne_zero m hz
  rw [R, pow_add]; field_simp; ring

/-- a preimage of a point of `β` is not in `B ∪ T`, but it is a limit of points of `B ∪ T`, because `R` is open -/
theorem oneeq_2 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {x : Sph} (hx : Rhat lam n m x ∈ frontier (Bas lam n m)) :
    x ∉ Bas lam n m ∪ Trap lam n m ∧ x ∈ closure (Bas lam n m ∪ Trap lam n m) := by
  rw [← preimage_Bas hlam hn hm]
  refine ⟨fun h => ?_, ?_⟩
  · rw [(isOpen_Bas hlam hn hm).frontier_eq] at hx; exact hx.2 h
  · exact (Rhat_isOpenMap hlam (by omega) hm).preimage_closure_subset_closure_preimage (frontier_subset_closure hx)

/-- all but finitely many angles belong to a point which is not a critical value -/
theorem oneeq_5 (hn : 1 ≤ n) (hm : 1 ≤ m) {γ : UnitAddCircle → ℂ} (hγ : Injective γ) : {α | ∃ c ∈ Crit lam n m, R lam n m c = γ α}.Finite := by
  have hCrit : (Crit lam n m).Finite := by
    have h0 : (X ^ (n + m) - C (m * lam / n) : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by omega) _
    refine (((X ^ (n + m) - C (m * lam / n) : ℂ[X]).roots.toFinset).finite_toSet).subset fun z hz => ?_
    have hz' : z ^ (n + m) = m * lam / n := hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hz', sub_self]
  exact ((hCrit.image (R lam n m)).preimage hγ.injOn).subset fun α ⟨c, hc, h⟩ => ⟨c, hc, h⟩

/-! ### Blocks of Section 4 -/

/-- "One zero in each sector": the zeros of `R` are the solutions of `z^N = -λ` -/
theorem onezero_2 {z : ℂ} (hz : z ≠ 0) : R lam n m z = 0 ↔ z ^ (n + m) = -lam := by
  have := pow_ne_zero m hz
  rw [R, pow_add]
  constructor
  · intro h; field_simp at h; linear_combination h
  · intro h; field_simp; linear_combination h

/-- "The closed sectors which contain a given point": a root of `∏ (z - g_S(y))` lies in as many closed sectors as its multiplicity says -/
theorem roots_3 {ι : Type*} [Fintype ι] (g : ι → ℂ) (x : ℂ) :
    (∏ j, (X - C (g j))).rootMultiplicity x = {j | g j = x}.ncard := by
  classical
  rw [← count_roots, Finset.prod, show (fun i => X - C (g i)) = (fun a => X - C a) ∘ g from rfl, ← Multiset.map_map (fun a => X - C a) g,
    roots_multiset_prod_X_sub_C, Multiset.count_map, ncard_eq_toFinset_card']
  change (Finset.univ.filter fun i => x = g i).card = _
  congr 1; ext i; simp [eq_comm]

/-- "`S̄_j` meets `β` in `a_j`": a connected set which is covered by finitely many closed sets, every point lying in exactly one, lies in one of them -/
theorem onearc_2 {X ι : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι] {A : Set X} (hA : IsPreconnected A) {S : ι → Set X}
    (hS : ∀ j, IsClosed (S j)) (h : ∀ x ∈ A, ∃! j, x ∈ S j) : ∃ j, A ⊆ S j := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨Classical.arbitrary ι, empty_subset _⟩
  obtain ⟨j, hj, -⟩ := h a ha
  refine ⟨j, fun x hx => ?_⟩
  let F : Set X := ⋃ i ∈ {i | i ≠ j}, S i
  have hF : IsClosed F := (toFinite {i | i ≠ j}).isClosed_biUnion fun i _ => hS i
  by_contra hxj
  obtain ⟨i, hi, -⟩ := h x hx
  have hij : i ≠ j := fun e => hxj (e ▸ hi)
  obtain ⟨y, hy, h1, h2⟩ := (isPreconnected_closed_iff.1 hA) (S j) F (hS j) hF
    (fun y hy => by
      obtain ⟨k, hk, -⟩ := h y hy
      by_cases e : k = j
      · exact Or.inl (e ▸ hk)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, e, hk⟩)) ⟨a, ha, hj⟩ ⟨x, hx, mem_iUnion₂.2 ⟨i, hij, hi⟩⟩
  obtain ⟨k, hk, hky⟩ := mem_iUnion₂.1 h2
  exact hk ((h y hy).unique hky h1)

/-- "`S̄_j` meets `τ` in `e_j`": as `N ≥ 3`, the two endpoints determine the edge -/
theorem oneedge_5 {N : ℕ} (hN : 3 ≤ N) {i j : ZMod N} (h : ({i, i + 1} : Set (ZMod N)) = {j, j + 1}) : i = j := by
  have : Fact (2 < N) := ⟨hN⟩
  have h1 : i ∈ ({j, j + 1} : Set (ZMod N)) := h ▸ Or.inl rfl
  rcases h1 with h1 | h1
  · exact h1
  · have h2 : i + 1 ∈ ({j, j + 1} : Set (ZMod N)) := h ▸ Or.inr rfl
    rw [show i = j + 1 from h1] at h2
    exfalso
    rcases h2 with h2 | h2
    · have h2' : j + 1 + 1 = j := h2
      have h3 : (2 : ZMod N) = 0 := by linear_combination h2'
      have h4 : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h3
      rw [ZMod.natCast_eq_zero_iff] at h4
      have := Nat.le_of_dvd (by norm_num) h4; omega
    · have h2' : j + 1 + 1 = j + 1 := h2
      have h3 : (1 : ZMod N) = 0 := by linear_combination h2'
      have h4 : ((1 : ℕ) : ZMod N) = 0 := by exact_mod_cast h3
      rw [ZMod.natCast_eq_zero_iff] at h4
      have := Nat.le_of_dvd (by norm_num) h4; omega

end Gasket.StepsJordan
