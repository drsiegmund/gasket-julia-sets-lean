import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Connected.Clopen

/-!
# Separation in the plane by continuous logarithms

Eilenberg's criterion: a closed set `K` does not separate `a` from `b` exactly when `(z - a) / (z - b)` has a continuous logarithm
on `K`. From it the form of Janiszewski's theorem that Carathéodory's theorem needs (`not_separated`).
-/

namespace Gasket

open Complex Set Filter Topology Metric

theorem eq_zero_of_exp {u : ℂ} (h : exp u = 1) (hu : ‖u‖ < 1) : u = 0 := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 h
  have hn : n = 0 := by
    by_contra hn
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : ‖(n : ℂ) * (2 * Real.pi * I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2] at hu
    nlinarith [Real.pi_gt_three]
  simp [hn]

/-- A continuous function with values in `2πiℤ` is constant on a preconnected set. -/
theorem const_of_exp {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {D : X → ℂ} (hc : ContinuousOn D s)
    (h1 : ∀ z ∈ s, exp (D z) = 1) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : D x = D y := by
  refine hs.induction₂ (fun x y => D x = D y) (fun x hx => ?_) (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) hx hy
  have h2 : ∀ᶠ y in 𝓝[s] x, dist (D y) (D x) < 1 := (hc x hx).eventually (ball_mem_nhds _ one_pos)
  filter_upwards [h2, self_mem_nhdsWithin] with y h2 hy
  have h3 : D y - D x = 0 := eq_zero_of_exp (by rw [exp_sub, h1 y hy, h1 x hx, div_one]) (by rwa [← dist_eq_norm])
  exact (sub_eq_zero.1 h3).symm

/-- `(z - a) / (z - b)` has a continuous logarithm on `K`. -/
def HasLog (K : Set ℂ) (a b : ℂ) : Prop := ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ z ∈ K, exp (L z) = (z - a) / (z - b)

theorem HasLog.symm {K : Set ℂ} {a b : ℂ} (h : HasLog K a b) : HasLog K b a := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨fun z => -L z, hL.neg, fun z hz => by rw [exp_neg, h z hz, inv_div]⟩

theorem HasLog.trans {K : Set ℂ} {a b c : ℂ} (hb : b ∉ K) (h : HasLog K a b) (h' : HasLog K b c) : HasLog K a c := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨L', hL', h'⟩ := h'
  refine ⟨fun z => L z + L' z, hL.add hL', fun z hz => ?_⟩
  have : z - b ≠ 0 := sub_ne_zero.2 fun e => hb (e ▸ hz)
  rw [exp_add, h z hz, h' z hz, div_mul_div_cancel₀ this]

/-- Two points closer to each other than to `K`. -/
theorem hasLog_of_near {K : Set ℂ} {a b : ℂ} (h : ∀ z ∈ K, ‖b - a‖ < ‖z - b‖) : HasLog K a b := by
  have h0 : ∀ z ∈ K, z - b ≠ 0 := fun z hz e => by
    have := h z hz
    rw [e, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have h1 : ∀ z ∈ K, (z - a) / (z - b) ∈ slitPlane := fun z hz => by
    have e : (z - a) / (z - b) = 1 + (b - a) / (z - b) := by
      field_simp [h0 z hz]
      ring
    rw [e]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 z hz))]
    exact h z hz
  refine ⟨fun z => log ((z - a) / (z - b)), ?_, fun z hz => exp_log (slitPlane_ne_zero (h1 z hz))⟩
  exact ContinuousOn.clog ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) h0) h1

/-- Points of a preconnected set in the complement of a closed `K` are not separated by `K`. -/
theorem hasLog_of_preconnected {K C : Set ℂ} (hK : IsClosed K) (hC : IsPreconnected C) (hCK : Disjoint C K) {a b : ℂ} (ha : a ∈ C)
    (hb : b ∈ C) : HasLog K a b := by
  refine hC.induction₂ (fun a b => HasLog K a b) (fun a ha => ?_) (fun a b c _ hb _ h h' => h.trans (hCK.notMem_of_mem_left hb) h')
    (fun a b _ _ h => h.symm) ha hb
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl a (hCK.notMem_of_mem_left ha)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hε))] with b hb
  refine hasLog_of_near fun z hz => ?_
  have h1 : ε ≤ dist z a := not_lt.1 fun h' => h h' hz
  have h2 : dist z a ≤ dist z b + dist b a := dist_triangle _ _ _
  rw [mem_ball] at hb
  rw [← dist_eq_norm, ← dist_eq_norm]
  linarith

/-- Points outside a disc are not separated by a subset of the disc. -/
theorem hasLog_of_ball {K : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hK : K ⊆ closedBall c r) {a b : ℂ} (ha : a ∉ closedBall c r)
    (hb : b ∉ closedBall c r) : HasLog K a b := by
  have key : ∀ a : ℂ, a ∉ closedBall c r → ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ z ∈ K, exp (L z) = z - a := by
    intro a ha
    rw [mem_closedBall, not_le] at ha
    have h0 : c - a ≠ 0 := fun e => by
      have : dist a c = 0 := by rw [dist_comm, dist_eq_norm, e, norm_zero]
      linarith
    have h1 : ∀ z ∈ K, (z - a) / (c - a) ∈ slitPlane := fun z hz => by
      have e : (z - a) / (c - a) = 1 + (z - c) / (c - a) := by
        field_simp
        ring
      rw [e]
      refine mem_slitPlane_of_norm_lt_one ?_
      rw [norm_div, div_lt_one (norm_pos_iff.2 h0), ← dist_eq_norm, ← dist_eq_norm, dist_comm c a]
      exact (mem_closedBall.1 (hK hz)).trans_lt ha
    refine ⟨fun z => log ((z - a) / (c - a)) + log (c - a), ?_, fun z hz => ?_⟩
    · exact (ContinuousOn.clog ((continuousOn_id.sub continuousOn_const).div_const _) h1).add continuousOn_const
    · rw [exp_add, exp_log (slitPlane_ne_zero (h1 z hz)), exp_log h0, div_mul_cancel₀ _ h0]
  obtain ⟨L, hL, h⟩ := key a ha
  obtain ⟨L', hL', h'⟩ := key b hb
  exact ⟨fun z => L z - L' z, hL.sub hL', fun z hz => by rw [exp_sub, h z hz, h' z hz]⟩

/-- Janiszewski: logarithms on two closed sets with connected intersection fit together. -/
theorem HasLog.union {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {a b : ℂ} (haA : a ∉ A)
    (hbA : b ∉ A) (h : HasLog A a b) (h' : HasLog B a b) : HasLog (A ∪ B) a b := by
  classical
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨L', hL', h'⟩ := h'
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℂ, exp c = 1 ∧ ∀ z ∈ A ∩ B, L z = L' z + c := by
    rcases (A ∩ B).eq_empty_or_nonempty with e | ⟨w, hw⟩
    · exact ⟨0, exp_zero, by simp [e]⟩
    · have h1 : ∀ z ∈ A ∩ B, exp (L z - L' z) = 1 := fun z hz => by
        have h2 : (z - a) / (z - b) ≠ 0 :=
          div_ne_zero (sub_ne_zero.2 fun e => haA (e ▸ hz.1)) (sub_ne_zero.2 fun e => hbA (e ▸ hz.1))
        rw [exp_sub, h z hz.1, h' z hz.2, div_self h2]
      refine ⟨L w - L' w, h1 w hw, fun z hz => ?_⟩
      have := const_of_exp hAB ((hL.mono inter_subset_left).sub (hL'.mono inter_subset_right)) h1 hz hw
      simp only [Pi.sub_apply] at this
      linear_combination this
  refine ⟨fun z => if z ∈ A then L z else L' z + c, ?_, fun z hz => ?_⟩
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact hL.congr fun z hz => if_pos hz
    · refine (hL'.add continuousOn_const : ContinuousOn (fun z => L' z + c) B).congr fun z hz => ?_
      by_cases hzA : z ∈ A
      · simp only [if_pos hzA]
        exact hc z ⟨hzA, hz⟩
      · exact if_neg hzA
  · by_cases hzA : z ∈ A
    · simp only [if_pos hzA]
      exact h z hzA
    · simp only [if_neg hzA]
      rw [exp_add, hc1, mul_one, h' z (hz.resolve_left hzA)]

/-- `z - a` has no continuous logarithm on the plane without a disc about `a`. -/
theorem no_log {a : ℂ} {r : ℝ} (hr : 0 < r) {M : ℂ → ℂ} (hM : Continuous M) (h : ∀ z, ‖z - a‖ = r → exp (M z) = z - a) : False := by
  have hD : Continuous fun t : ℝ => M (a + r * exp (t * I)) - t * I - Real.log r := by fun_prop
  have h1 : ∀ t ∈ (univ : Set ℝ), exp (M (a + r * exp (t * I)) - t * I - Real.log r) = 1 := fun t _ => by
    have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [exp_sub, exp_sub, h _ (by simp [abs_of_pos hr]), ← ofReal_exp, Real.exp_log hr, add_sub_cancel_left,
      mul_div_assoc, div_self (exp_ne_zero _), mul_one, div_self h2]
  have h2 := const_of_exp isPreconnected_univ hD.continuousOn h1 (mem_univ 0) (mem_univ (2 * Real.pi))
  have h3 : exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
    push_cast
    exact exp_two_pi_mul_I
  rw [h3] at h2
  simp only [ofReal_zero, zero_mul, exp_zero, sub_zero, sub_left_inj] at h2
  have h4 : ((2 * Real.pi : ℝ) : ℂ) * I = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h4 with h4 | h4
  · have : 2 * Real.pi = 0 := by exact_mod_cast h4
    linarith [Real.pi_pos]
  · exact I_ne_zero h4

/-- Eilenberg: if `(z - a) / (z - b)` has a logarithm on the closed set `K` and the component of `a` off `K` is bounded, it contains
`b`. -/
theorem HasLog.mem_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K) (h : HasLog K a b)
    (hU : Bornology.IsBounded (connectedComponentIn Kᶜ a)) : b ∈ connectedComponentIn Kᶜ a := by
  classical
  by_contra hbU
  set U := connectedComponentIn Kᶜ a with hUdef
  have hUo : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hfr : frontier U ⊆ K := by
    intro z hz
    by_contra hzK
    have h1 : z ∈ connectedComponentIn Kᶜ z := mem_connectedComponentIn hzK
    obtain ⟨w, hw, hwU⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ hK.isOpen_compl.connectedComponentIn h1
    have h2 : connectedComponentIn Kᶜ z = U :=
      (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwU).symm
    rw [h2] at h1
    exact (hUo.frontier_eq ▸ hz).2 h1
  obtain ⟨L, hL, hLe⟩ := h
  obtain ⟨E, hE⟩ := ContinuousMap.exists_restrict_eq hK ⟨K.domRestrict L, continuousOn_iff_continuous_domRestrict.1 hL⟩
  have hE' : ∀ z ∈ K, E z = L z := fun z hz => by
    have := congrArg (fun g => g ⟨z, hz⟩) hE
    simpa using this
  set g : ℂ → ℂ := fun z => if z ∈ U then exp (E z) * (z - b) else z - a with hg
  have hgc : Continuous g := by
    refine Continuous.if (p := fun z => z ∈ U) (fun z hz => ?_) (by fun_prop) (by fun_prop)
    have hz' : z ∈ K := hfr hz
    have : z - b ≠ 0 := sub_ne_zero.2 fun e => hb (e ▸ hz')
    rw [hE' z hz', hLe z hz', div_mul_cancel₀ _ this]
  have hg0 : ∀ z, g z ≠ 0 := fun z => by
    by_cases hz : z ∈ U
    · simp only [hg, if_pos hz]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun e => hbU (e ▸ hz))
    · simp only [hg, if_neg hz]
      exact sub_ne_zero.2 fun e => hz (e ▸ haU)
  obtain ⟨M, hM, hMe⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℂ))
    (by
      have := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace ⟨0, mem_univ _⟩
      change SimplyConnectedSpace (univ : Set ℂ)
      infer_instance) isOpen_univ hgc.continuousOn (by simpa using hg0)
  obtain ⟨R, hR⟩ := hU.subset_ball a
  have hR0 : 0 < R := by
    have := hR haU
    simpa using this
  refine no_log (a := a) hR0 (continuousOn_univ.1 hM) fun z hz => ?_
  have hzU : z ∉ U := fun h' => by
    have := hR h'
    rw [mem_ball, dist_eq_norm, hz] at this
    exact lt_irrefl _ this
  have := hMe (mem_univ z)
  simpa only [Function.comp_apply, hg, if_neg hzU] using this

/-- **Separation lemma.** `G` is a bounded domain, `T` is closed, and `T` together with a connected closed part `E ⊇ T ∩ ∂G` of the
boundary lies in a disc. Two points of `G` outside the disc lie in a connected subset of `G` that misses `T`. -/
theorem not_separated {G E T : Set ℂ} (hG : IsOpen G) (hGc : IsPreconnected G) (hGb : Bornology.IsBounded G) (hE : IsClosed E)
    (hEc : IsPreconnected E) (hEG : E ⊆ frontier G) (hT : IsClosed T) (hTE : T ∩ frontier G ⊆ E) {c : ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : E ∪ T ⊆ closedBall c r) {a b : ℂ} (ha : a ∈ G) (hb : b ∈ G) (har : a ∉ closedBall c r) (hbr : b ∉ closedBall c r) :
    ∃ S ⊆ G, IsPreconnected S ∧ Disjoint S T ∧ a ∈ S ∧ b ∈ S := by
  have hfr : Disjoint G (frontier G) := by
    rw [hG.frontier_eq]
    exact disjoint_sdiff_right
  have hi : (E ∪ T) ∩ frontier G = E := by
    rw [union_inter_distrib_right, inter_eq_left.2 hEG]
    exact union_eq_left.2 hTE
  have hK : IsClosed ((E ∪ T) ∪ frontier G) := (hE.union hT).union isClosed_frontier
  have haK : a ∉ (E ∪ T) ∪ frontier G := fun h => h.elim (fun h => har (hr h)) (hfr.notMem_of_mem_left ha)
  have hbK : b ∉ (E ∪ T) ∪ frontier G := fun h => h.elim (fun h => hbr (hr h)) (hfr.notMem_of_mem_left hb)
  have hlog : HasLog ((E ∪ T) ∪ frontier G) a b :=
    HasLog.union (hE.union hT) isClosed_frontier (by rwa [hi]) (fun h => har (hr h)) (fun h => hbr (hr h)) (hasLog_of_ball hr0 hr har hbr)
      (hasLog_of_preconnected isClosed_frontier hGc hfr ha hb)
  have haS : a ∈ connectedComponentIn ((E ∪ T) ∪ frontier G)ᶜ a := mem_connectedComponentIn haK
  have hS : connectedComponentIn ((E ∪ T) ∪ frontier G)ᶜ a ⊆ G := by
    have h1 : connectedComponentIn ((E ∪ T) ∪ frontier G)ᶜ a ⊆ G ∪ (closure G)ᶜ := fun z hz => by
      have h2 := connectedComponentIn_subset _ _ hz
      by_cases hzG : z ∈ G
      · exact Or.inl hzG
      · exact Or.inr fun h3 => h2 (Or.inr (hG.frontier_eq ▸ ⟨h3, hzG⟩))
    rcases isPreconnected_connectedComponentIn.subset_or_subset hG isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) h1 with h2 | h2
    · exact h2
    · exact absurd (subset_closure ha) (h2 haS)
  refine ⟨_, hS, isPreconnected_connectedComponentIn, ?_, haS, hlog.mem_component hK haK hbK (hGb.subset hS)⟩
  exact Set.disjoint_left.2 fun z hz hzT => connectedComponentIn_subset _ _ hz (Or.inl (Or.inr hzT))

end Gasket
