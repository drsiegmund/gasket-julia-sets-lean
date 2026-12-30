import Gasket.General
import Gasket.Turn
import Mathlib.Analysis.Complex.Liouville

/-!
# Lemma 8.1: a criterion for MS maps, and Lemma 8.3(a)
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-- an orbit which avoids `∞` avoids `0` and stays in the plane -/
theorem orbit_plane {z : ℂ} (h : ∀ k, (Rhat lam n m)^[k] (z : Sph) ≠ ∞) (k : ℕ) :
    (R lam n m)^[k] z ≠ 0 ∧ (Rhat lam n m)^[k] (z : Sph) = (((R lam n m)^[k] z : ℂ) : Sph) := by
  have key : ∀ k, ∀ i < k, (R lam n m)^[i] z ≠ 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi h0
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
      · exact ih i h1 h0
      · refine h (i + 1) ?_
        rw [iterate_succ_apply', Rhat_iter_coe z i ih, h0, Rhat_zero]
  exact ⟨key (k + 1) k (by omega), Rhat_iter_coe z k (key k)⟩

theorem periodic_off_infty {z : ℂ} {q : ℕ} (hq : 1 ≤ q) (hper : (Rhat lam n m)^[q] (z : Sph) = (z : Sph)) (k : ℕ) : (Rhat lam n m)^[k] (z : Sph) ≠ ∞ := by
  intro h
  have h1 : (Rhat lam n m)^[q * k] (z : Sph) = (z : Sph) := by rw [iterate_mul]; exact iterate_fixed hper k
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left k hq)
  rw [hj, add_comm, iterate_add_apply, h, Rhat_iter_infty] at h1
  exact infty_ne_coe _ h1

/-- the chain rule along an orbit in the plane -/
theorem iterate_deriv (hn : 1 ≤ n) {z : ℂ} (h : ∀ k, (R lam n m)^[k] z ≠ 0) (k : ℕ) :
    ∃ d : ℂ, HasDerivAt (R lam n m)^[k] d z ∧ (d = 0 ↔ ∃ i < k, (R lam n m)^[i] z ∈ Crit lam n m) := by
  induction k with
  | zero => exact ⟨1, hasDerivAt_id z, by simp⟩
  | succ k ih =>
    obtain ⟨d, hd, hd0⟩ := ih
    have h1 := (hasDerivAt_R (lam := lam) (n := n) (m := m) (h k)).differentiableAt.hasDerivAt.comp z hd
    refine ⟨_, by rw [iterate_succ']; exact h1, ?_⟩
    rw [mul_eq_zero, hd0, deriv_eq_zero_iff hn (h k)]
    constructor
    · rintro (h2 | ⟨i, hi, h2⟩)
      · exact ⟨k, by omega, h2⟩
      · exact ⟨i, by omega, h2⟩
    · rintro ⟨i, hi, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
      · exact Or.inr ⟨i, h3, h2⟩
      · exact Or.inl h2

theorem multiplier_eq (hn : 1 ≤ n) {z : ℂ} (h : ∀ k, (R lam n m)^[k] z ≠ 0) (k : ℕ) : multiplier (Rhat lam n m) k z = deriv (R lam n m)^[k] z := by
  have hev : ∀ᶠ w in 𝓝 z, ∀ i < k, (R lam n m)^[i] w ≠ 0 := by
    have : ∀ i ∈ Finset.range k, ∀ᶠ w in 𝓝 z, (R lam n m)^[i] w ≠ 0 := fun i _ => by
      obtain ⟨d, hd, -⟩ := iterate_deriv hn h i
      exact hd.continuousAt.eventually_ne (h i)
    filter_upwards [(Finset.eventually_all _).2 this] with w hw i hi using hw i (Finset.mem_range.2 hi)
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [hev] with w hw
  rw [Rhat_iter_coe w k hw]; rfl

/-- **Repelling periodic points lie in the Julia set**, that is, on the boundary of the basin of `∞` -/
theorem repelling_mem_Julia (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {z : ℂ} {q : ℕ} (hq : 1 ≤ q) (hper : (Rhat lam n m)^[q] (z : Sph) = (z : Sph))
    (hrep : 1 < ‖multiplier (Rhat lam n m) q z‖) : (z : Sph) ∈ Julia lam n m := by
  have horb := orbit_plane (periodic_off_infty hq hper)
  have hfix : (R lam n m)^[q] z = z := coe_injective ((horb q).2.symm.trans hper)
  have hzb : (z : Sph) ∉ basin lam n m := fun h => by
    have h1 : Tendsto (fun k => (Rhat lam n m)^[k] (z : Sph)) atTop (𝓝 ∞) := h
    have h2 := h1.comp (tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero (by omega) : 0 < q))
    have h3 : Tendsto (fun _ : ℕ => (z : Sph)) atTop (𝓝 ∞) := h2.congr fun k => by
      change (Rhat lam n m)^[q * k] (z : Sph) = _; rw [iterate_mul]; exact iterate_fixed hper k
    exact coe_ne_infty _ (tendsto_nhds_unique tendsto_const_nhds h3)
  rw [Julia, (isOpen_basin hlam hn hm).frontier_eq]
  refine ⟨?_, hzb⟩
  by_contra hcl
  have ho : IsOpen {w : ℂ | (w : Sph) ∉ closure (basin lam n m)} := (isClosed_closure.preimage continuous_coe).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho z hcl
  have hoff : ∀ w ∈ Metric.ball z ε, ∀ k, (Rhat lam n m)^[k] (w : Sph) ≠ ∞ := fun w hw k h => by
    refine hball hw (subset_closure ((R_iter_mem_basin k _).1 ?_)); rw [h]; exact infty_mem_basin
  have hbd : ∀ w ∈ Metric.ball z ε, ∀ k, ‖(R lam n m)^[k] w‖ ≤ 3 + ‖lam‖ := fun w hw k => by
    by_contra h
    refine hball hw (subset_closure ((R_iter_mem_basin k _).1 (nbInf_subset_basin hn ?_)))
    rw [(orbit_plane (hoff w hw) k).2, coe_mem_nbInf]; exact not_le.1 h
  set M := multiplier (Rhat lam n m) q z with hM
  have hd1 : HasDerivAt (R lam n m)^[q] M z := by
    obtain ⟨d, hd, -⟩ := iterate_deriv (by omega) (fun k => (horb k).1) q
    rw [hM, multiplier_eq (by omega) (fun k => (horb k).1), hd.deriv]; exact hd
  have hdj : ∀ j : ℕ, HasDerivAt ((R lam n m)^[q])^[j] (M ^ j) z := fun j => HasDerivAt.iterate z hd1 hfix j
  have hle : ∀ j : ℕ, ‖M‖ ^ j ≤ (3 + ‖lam‖) / (ε / 2) := fun j => by
    rw [← norm_pow, ← (hdj j).deriv, ← iterate_mul]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hε) ?_ fun w hw => hbd w ?_ _
    · refine DifferentiableOn.diffContOnCl (fun w hw => ?_)
      have hw' : w ∈ Metric.ball z ε := Metric.closedBall_subset_ball (half_lt_self hε) (Metric.closure_ball_subset_closedBall hw)
      obtain ⟨d, hd, -⟩ := iterate_deriv (lam := lam) (m := m) (by omega : 1 ≤ n) (fun k => (orbit_plane (hoff w hw') k).1) (q * j)
      exact hd.differentiableAt.differentiableWithinAt
    · exact Metric.closedBall_subset_ball (half_lt_self hε) (Metric.sphere_subset_closedBall hw)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((3 + ‖lam‖) / (ε / 2)) hrep
  exact absurd (hle j) (not_le.2 hj)

theorem HolCoord.openCoord {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) (hn : 2 ≤ n) :
    OpenCoord lam n m (fun z => low (rcp (Φ z))) ∧ EqOn Φ (fun z => rcp (low (rcp (Φ z)))) (Metric.ball 0 1) := by
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hsub := Metric.ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, rcp (Φ z) ≠ ∞ := fun z hz h => by
    have h1 : Φ z = ((0 : ℂ) : Sph) := by rw [← rcp_rcp (Φ z), h, rcp_infty]
    have h2 := D.conj z (hsub hz)
    rw [h1, Rhat_zero] at h2
    have h3 := D.inj hb0 (OpenCoord.pow_ball (by omega) hz) (D.zero.trans h2)
    rw [(pow_eq_zero_iff (by omega)).1 h3.symm, D.zero] at h1; exact infty_ne_coe _ h1
  have e : EqOn Φ (fun z => rcp (low (rcp (Φ z)))) (Metric.ball 0 1) := fun z hz => by
    beta_reduce; rw [coe_low (hne z hz), rcp_rcp]
  refine ⟨⟨D.hol, fun z hz w hw h => D.inj hz hw ?_, ?_, D.norm, e.image_eq.symm.trans D.img, fun z hz => ?_⟩, e⟩
  · have h : low (rcp (Φ z)) = low (rcp (Φ w)) := h
    rw [e hz, e hw]; beta_reduce; rw [h]
  · rw [D.zero, rcp_infty, low_coe]
  · have := D.conj z (hsub hz)
    rw [e hz, e (OpenCoord.pow_ball (by omega) hz)] at this; exact this

/-- **Lemma 8.1** (A criterion). `c` is a free critical point whose forward orbit ends in a repelling cycle: `R^p(c) = z`, `R^q(z) = z`, and the multiplier of
`z` has modulus greater than one. Then every free critical point is strictly preperiodic and lies in `J`, no free critical value lies in `B`, `β` is locally connected,
and (i) `R` is an MS map, (ii) `c ∈ β`, (iii) `R(c) ∈ β` are equivalent. -/
theorem lemma_8_1 (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc : c ∈ Crit lam n m)
    {p q : ℕ} {z : ℂ} (hp : (Rhat lam n m)^[p] (c : Sph) = (z : Sph)) (hq : 1 ≤ q) (hper : (Rhat lam n m)^[q] (z : Sph) = (z : Sph))
    (hrep : 1 < ‖multiplier (Rhat lam n m) q z‖) :
    (∀ c' ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c' : Sph)).Finite ∧ (∀ k, 1 ≤ k → (Rhat lam n m)^[k] (c' : Sph) ≠ (c' : Sph)) ∧
      (c' : Sph) ∈ Julia lam n m) ∧ NoCV lam n m ∧ LocallyConnectedSpace (frontier (Bas lam n m)) ∧
    (IsMS lam n m ↔ (c : Sph) ∈ frontier (Bas lam n m)) ∧ ((c : Sph) ∈ frontier (Bas lam n m) ↔ (R lam n m c : Sph) ∈ frontier (Bas lam n m)) := by
  have hn1 : 1 ≤ n := by omega
  have hN : n + m ≠ 0 := by omega
  have hc0 := crit_ne_zero hlam hn1 hm hc
  have hcO : ∀ k, (Rhat lam n m)^[k] (c : Sph) ≠ ∞ := fun k h => by
    refine periodic_off_infty hq hper k ?_
    rw [← hp, ← iterate_add_apply, add_comm, iterate_add_apply, h, Rhat_iter_infty]
  have hzO := orbit_plane (periodic_off_infty hq hper)
  -- the orbit of `c` is finite
  have hcyc : ∀ k, (Rhat lam n m)^[k] (z : Sph) = (Rhat lam n m)^[k % q] (z : Sph) := fun k => by
    conv_lhs => rw [← Nat.mod_add_div k q, iterate_add_apply, iterate_mul, iterate_fixed hper]
  have hfc : (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite := by
    refine ((finite_lt_nat p).image (fun k => (Rhat lam n m)^[k] (c : Sph)) |>.union ((finite_lt_nat q).image fun k => (Rhat lam n m)^[k] (z : Sph))).subset ?_
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k p with h | h
    · exact Or.inl ⟨k, h, rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      refine Or.inr ⟨j % q, Nat.mod_lt _ hq, ?_⟩
      beta_reduce
      rw [← hcyc, ← hp, ← iterate_add_apply, add_comm]
  -- no free critical point on the cycle of `z`
  have hzc : ∀ k, (R lam n m)^[k] z ∉ Crit lam n m := fun k hk => by
    have h1 : (R lam n m)^[k % q] z ∈ Crit lam n m := by
      have := hcyc k
      rw [(hzO k).2, (hzO (k % q)).2] at this
      rwa [← coe_injective this]
    obtain ⟨d, hd, hd0⟩ := iterate_deriv hn1 (fun k => (hzO k).1) q
    rw [multiplier_eq hn1 (fun k => (hzO k).1), hd.deriv, hd0.2 ⟨_, Nat.mod_lt _ hq, h1⟩, norm_zero] at hrep
    exact absurd hrep (by norm_num)
  -- the other free critical points
  have hrot : ∀ c' ∈ Crit lam n m, ∃ u : ℂ, u ≠ 0 ∧ u ^ (n + m) = 1 ∧ ∀ k, (Rhat lam n m)^[k] (c' : Sph) = rot (u ^ n ^ k) ((Rhat lam n m)^[k] (c : Sph)) := by
    intro c' hc'
    have hu : (c' / c) ^ (n + m) = 1 := by
      have e1 : c ^ (n + m) = m * lam / n := hc
      have e2 : c' ^ (n + m) = m * lam / n := hc'
      rw [div_pow, e1, e2, div_self]
      rw [← e1]; exact pow_ne_zero _ hc0
    have hu0 : c' / c ≠ 0 := div_ne_zero (crit_ne_zero hlam hn1 hm hc') hc0
    refine ⟨_, hu0, hu, fun k => ?_⟩
    rw [← Rhat_rot_iterate hu0 hu, rot_coe, div_mul_cancel₀ _ hc0]
  have hfin : ∀ c' ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c' : Sph)).Finite := by
    intro c' hc'
    obtain ⟨u, hu0, hu, h⟩ := hrot c' hc'
    have h2 : (range fun k : ℕ => u ^ k).Finite := by
      refine ((finite_lt_nat (n + m)).image fun k => u ^ k).subset ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨k % (n + m), Nat.mod_lt _ (by omega), ?_⟩
      beta_reduce; conv_rhs => rw [← Nat.div_add_mod k (n + m), pow_add, pow_mul, hu, one_pow, one_mul]
    refine (h2.image2 rot hfc).subset ?_
    rintro _ ⟨k, rfl⟩
    beta_reduce; rw [h k]; exact ⟨_, ⟨_, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
  have hrat := ratMap_eq (lam := lam) hlam hn1 hm
  obtain ⟨hmon, hdeg⟩ := poly_facts (lam := lam) hn1 m
  have hNI' := hNI _ _ n hn hmon (monic_X_pow m) (coprime_PQ (n := n) (m := m) hlam) hdeg
  rw [hrat] at hNI'
  have hcs : ∀ a ∈ critSet (X ^ (n + m) + C lam) (X ^ m), (range fun k => (Rhat lam n m)^[k] a).Finite := by
    intro a ha
    rcases critSet_sub (lam := lam) hn1 hm a ha with rfl | ⟨a, rfl, rfl | ha⟩
    · refine (finite_singleton (∞ : Sph)).subset ?_
      rintro _ ⟨k, rfl⟩; exact Rhat_iter_infty k
    · refine (toFinite {((0 : ℂ) : Sph), ∞}).subset ?_
      rintro _ ⟨k, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k => right; change (Rhat lam n m)^[k + 1] _ = _; rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty]
    · exact hfin a ha
  have hNI'' := hNI' hcs
  have hJ : ∀ c' ∈ Crit lam n m, (c' : Sph) ∈ Julia lam n m := by
    intro c' hc'
    obtain ⟨u, hu0, hu, h⟩ := hrot c' hc'
    have hc'O : ∀ k, (Rhat lam n m)^[k] (c' : Sph) ≠ ∞ := fun k => by
      rw [h k, (orbit_plane hcO k).2, rot_coe]; exact coe_ne_infty _
    have hP := orbit_plane hc'O
    -- the orbit ends in a cycle
    obtain ⟨i, j, hij, he⟩ : ∃ i j, i < j ∧ (Rhat lam n m)^[i] (c' : Sph) = (Rhat lam n m)^[j] (c' : Sph) := by
      by_contra hcon
      push Not at hcon
      have hinj : Injective fun k => (Rhat lam n m)^[k] (c' : Sph) := fun a b hab => by
        rcases lt_trichotomy a b with h | h | h
        · exact absurd hab (hcon a b h)
        · exact h
        · exact absurd hab.symm (hcon b a h)
      exact infinite_range_of_injective hinj (hfin c' hc')
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_lt hij
    set w := (R lam n m)^[i] c' with hw
    have hwS : (Rhat lam n m)^[i] (c' : Sph) = (w : Sph) := (hP i).2
    have hwp : (Rhat lam n m)^[q' + 1] (w : Sph) = (w : Sph) := by
      rw [← hwS, ← iterate_add_apply, show q' + 1 + i = i + q' + 1 by omega, ← he]
    have hwO := orbit_plane (periodic_off_infty (by omega) hwp)
    have hmul : multiplier (Rhat lam n m) (q' + 1) w ≠ 0 := by
      obtain ⟨d, hd, hd0⟩ := iterate_deriv hn1 (fun k => (hwO k).1) (q' + 1)
      rw [multiplier_eq hn1 (fun k => (hwO k).1), hd.deriv]
      intro h0
      obtain ⟨l, -, hl⟩ := hd0.1 h0
      -- the point `R^l(w)` occurs again at a late time, when `R^k(c)` is on the cycle of `z`
      have h3 : (R lam n m)^[l + (q' + 1) * p + i] c' = (R lam n m)^[l] w := by
        apply coe_injective
        rw [← (hP _).2, ← (hwO _).2, iterate_add_apply, hwS, iterate_add_apply, iterate_mul, iterate_fixed hwp]
      have h4 : p ≤ l + (q' + 1) * p + i := by nlinarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h4
      have h5 := h (p + k)
      rw [← hk, (hP _).2, h3, hk, add_comm p k, iterate_add_apply, hp, (hzO k).2, rot_coe] at h5
      have h6 := coe_injective h5
      refine hzc k ?_
      have h7 : (R lam n m)^[l] w ^ (n + m) = m * lam / n := hl
      change _ ^ (n + m) = _
      rw [h6, mul_pow, ← pow_mul, mul_comm, pow_mul, mul_comm] at h7
      rw [show (u ^ n ^ (k + p)) ^ (n + m) = 1 by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]] at h7
      simpa using h7
    have hrep' := (hNI'' w (q' + 1) (by omega) hwp).resolve_left hmul
    have h3 := repelling_mem_Julia hlam hn hm (by omega) hwp hrep'
    rw [← hwS] at h3
    have key : ∀ i, (Rhat lam n m)^[i] (c' : Sph) ∈ Julia lam n m → (c' : Sph) ∈ Julia lam n m := by
      intro i
      induction i with
      | zero => exact id
      | succ i ih => intro h; rw [iterate_succ_apply', R_mem_Julia hlam hn hm] at h; exact ih h
    exact key i h3
  have hcv : NoCV lam n m := fun c' hc' h => by
    have h1 := (R_mem_Julia hlam hn hm _).2 (hJ c' hc')
    rw [Rhat_coe (crit_ne_zero hlam hn1 hm hc'), Julia, (isOpen_basin hlam hn hm).frontier_eq] at h1
    exact h1.2 (connectedComponentIn_subset _ _ h)
  obtain ⟨Φ, D⟩ := exists_holCoord_J hB hM hNI hlam hn hm hJ hfin
  obtain ⟨F, e⟩ := D.openCoord hn
  obtain ⟨Xc, Ψ, W⟩ := exists_twoCoords hlam hn hm hcv F D.toDiscCoord e
  have A := W.theoremA hlam hn hm hS
  have h23 : (c : Sph) ∈ frontier (Bas lam n m) → (R lam n m c : Sph) ∈ frontier (Bas lam n m) := fun h => by
    rw [← Rhat_coe hc0]; exact (preimage_frontier_Bas hlam hn hm _).2 (Or.inl h)
  have h31 : (R lam n m c : Sph) ∈ frontier (Bas lam n m) → IsMS lam n m := fun h => by
    have h1 : (c : Sph) ∈ frontier (Bas lam n m) ∩ frontier (Trap lam n m) := by rw [A.c]; exact ⟨c, ⟨hc, h⟩, rfl⟩
    rcases A.c_or with h2 | h2
    · rw [h2] at h1; exact absurd h1 (notMem_empty _)
    · exact ⟨fun c' hc' => (h2 ▸ ⟨c', hc', rfl⟩ : (c' : Sph) ∈ frontier (Bas lam n m) ∩ frontier (Trap lam n m)).1, hfin⟩
  exact ⟨fun c' hc' => ⟨hfin c' hc', fun k hk => lemma_2_8 hlam hn1 hm hJ hc' hc' hk, hJ c' hc'⟩, hcv, D.toDiscCoord.locallyConnected,
    ⟨fun h => h.crit c hc, fun h => h31 (h23 h)⟩, ⟨h23, fun h => (h31 h).crit c hc⟩⟩

/-! ### Lemma 8.3(a) -/

theorem OpenCoord.mirror {f : ℂ → ℂ} (F : OpenCoord lam n m f) : OpenCoord (conj lam) n m (fun w => conj (f (conj w))) := by
  have hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, conj w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_b, Complex.norm_conj]; exact mem_b.1 hw
  have hr : ∀ z : ℂ, rcp ((conj z : ℂ) : Sph) = refl 1 norm_one (rcp (z : Sph)) := fun z => by
    by_cases h : z = 0
    · rw [h, map_zero, rcp_zero, refl_infty]
    · rw [rcp_coe h, rcp_coe (by simpa using h), refl_coe, one_mul, map_inv₀]
  refine ⟨fun w hw => ?_, fun w hw w' hw' h => ?_, ?_, ?_, ?_, fun w hw => ?_⟩
  · have h2 := (F.hol.differentiableAt (Metric.isOpen_ball.mem_nhds (hb w hw))).conj_conj
    rw [conj_conj] at h2
    exact h2.differentiableWithinAt
  · exact (starRingEnd ℂ).injective (F.inj (hb w hw) (hb w' hw') ((starRingEnd ℂ).injective h))
  · rw [map_zero, F.zero, map_zero]
  · have h1 : Tendsto (fun w : ℂ => conj w) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using by simpa using hw⟩
      have : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 (conj 0)) := continuous_conj.tendsto 0
      rw [map_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have h2 := (continuous_conj.tendsto (1 : ℂ)).comp (F.norm.comp h1)
    rw [map_one] at h2
    refine h2.congr fun w => ?_
    simp only [comp_apply]; rw [map_div₀, conj_conj]
  · rw [← image_Bas (refl 1 norm_one) rfl (basin_mirror (lam := lam) (n := n) (m := m)), ← F.img]
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨_, hb w hw, rfl⟩, (hr _).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨conj w, hb w hw, by beta_reduce; rw [conj_conj, hr]⟩
  · have h1 := Rhat_mirror (lam := lam) (n := n) (m := m) 1 (rcp (f (conj w)))
    rw [iterate_one, iterate_one] at h1
    rw [hr, hr, h1, F.conj _ (hb w hw), map_pow]

/-- **Lemma 8.3(a)**: `λ` is real and no free critical value lies in `B`. Then `φ(z̄)` is the conjugate of `φ(z)` on `B` (stated for the inverse
`f(z) = 1/φ⁻¹(1/z)`), and the ray `R(1/2)`, that is, the set of the points `φ⁻¹(-r)`, `r > 1`, lies in the negative real axis. -/
theorem lemma_8_3_a (hB : Boettcher) {l : ℝ} (hl : l ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hcv : NoCV (l : ℂ) n m) :
    ∃ f, OpenCoord (l : ℂ) n m f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, f (conj z) = conj (f z)) ∧
      ∀ r : ℝ, 1 < r → ∃ x : ℝ, x < 0 ∧ rcp (f ((((-r : ℝ) : ℂ))⁻¹)) = ((x : ℂ) : Sph) := by
  obtain ⟨f, F⟩ := exists_openCoord hB (by exact_mod_cast hl) hn hm hcv
  have F' := F.mirror
  rw [conj_ofReal] at F'
  have hsym : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (conj z) = conj (f z) := fun z hz => by
    have h := (F'.unique hn F) hz
    beta_reduce at h
    rw [← h, conj_conj]
  refine ⟨f, F, hsym, fun r hr => ?_⟩
  -- `f(-t)` is real, not `0`, and negative for small `t`
  have hb : ∀ t ∈ Ioo (0 : ℝ) 1, ((-t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_b, norm_real, norm_neg, Real.norm_of_nonneg ht.1.le]; exact ht.2
  have hreal : ∀ t ∈ Ioo (0 : ℝ) 1, ((f ((-t : ℝ) : ℂ)).re : ℂ) = f ((-t : ℝ) : ℂ) := fun t ht => by
    have := hsym _ (hb t ht)
    rw [conj_ofReal] at this
    exact conj_eq_iff_re.1 this.symm
  let h : ℝ → ℝ := fun t => (f ((-t : ℝ) : ℂ)).re
  have hc : ContinuousOn h (Ioo 0 1) := continuous_re.comp_continuousOn (F.hol.continuousOn.comp (by fun_prop) hb)
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, h t ≠ 0 := fun t ht h0 => by
    refine F.ne (hb t ht) (by rw [ofReal_ne_zero]; exact neg_ne_zero.2 ht.1.ne') ?_
    rw [← hreal t ht]; exact_mod_cast h0
  obtain ⟨t₀, ht₀, hneg⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, h t < 0 := by
    have h1 : Tendsto (fun t : ℝ => ((-t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht; exact ofReal_ne_zero.2 (neg_ne_zero.2 (ne_of_gt ht))⟩
      have : Tendsto (fun t : ℝ => ((-t : ℝ) : ℂ)) (𝓝 0) (𝓝 (((-0 : ℝ)) : ℂ)) := (continuous_ofReal.comp continuous_neg).tendsto 0
      rw [neg_zero, ofReal_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have h2 := (continuous_re.tendsto (1 : ℂ)).comp (F.norm.comp h1)
    rw [one_re] at h2
    obtain ⟨t, h3, h4⟩ := ((h2.eventually_mem (Ioi_mem_nhds one_pos)).and (Ioo_mem_nhdsGT one_pos)).exists
    refine ⟨t, h4, ?_⟩
    have h3 : 0 < (f ((-t : ℝ) : ℂ) / ((-t : ℝ) : ℂ)).re := h3
    rw [← hreal t h4, ← ofReal_div, ofReal_re] at h3
    rcases div_pos_iff.1 h3 with h5 | h5
    · linarith [h5.2, h4.1]
    · exact h5.1
  have hall : ∀ t ∈ Ioo (0 : ℝ) 1, h t < 0 := fun t ht => by
    by_contra hcon
    obtain ⟨s, hs, hs0⟩ := isPreconnected_Ioo.intermediate_value ht₀ ht hc ⟨hneg.le, not_lt.1 hcon⟩
    exact hne s hs hs0
  have hr1 : r⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hr⟩
  refine ⟨(h r⁻¹)⁻¹, inv_lt_zero.2 (hall _ hr1), ?_⟩
  have e : (((-r : ℝ) : ℂ))⁻¹ = ((-r⁻¹ : ℝ) : ℂ) := by rw [← ofReal_inv, inv_neg]
  rw [e, ← hreal _ hr1, rcp_coe (ofReal_ne_zero.2 (hne _ hr1)), ofReal_inv]

end Gasket
