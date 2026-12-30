import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Connected sets under an expanding map which is a similarity on cells

`X` is the union of finitely many closed cells `C i`, and `q : X → X` maps every cell onto `X` and multiplies the distances in it by `1/ρ`. The points which lie in
two cells have finite orbits. Then `q^k` changes the diameter of a small connected set by the factor `ρ^{-k}`, up to the factor `2`.
-/

namespace Gasket

open Function Set Filter Topology Metric

/-- the hypotheses on the cells -/
structure Cells {X ι : Type*} [MetricSpace X] [Finite ι] (q : X → X) (C : ι → Set X) (ρ : ℝ) (P : Set X) : Prop where
  cont : Continuous q
  ρ0 : 0 < ρ
  ρ1 : ρ < 1
  closed : ∀ i, IsClosed (C i)
  cover : ∀ x, ∃ i, x ∈ C i
  sim : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y = ρ * dist (q x) (q y)
  onto : ∀ i y, ∃ x ∈ C i, q x = y
  fin : P.Finite
  inv : ∀ p ∈ P, q p ∈ P
  meet : ∀ i j x, i ≠ j → x ∈ C i → x ∈ C j → x ∈ P

namespace Cells

variable {X ι : Type*} [MetricSpace X] [Finite ι] {q : X → X} {C : ι → Set X} {ρ : ℝ} {P : Set X} (H : Cells q C ρ P)
include H

/-- a connected set without points of `P` lies in one cell -/
theorem one_cell {S : Set X} (hS : IsPreconnected S) (hSP : ∀ p ∈ P, p ∉ S) (hne : S.Nonempty) : ∃ i, S ⊆ C i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := H.cover x
  refine ⟨i, ?_⟩
  by_contra hcon
  obtain ⟨y, hy, hyi⟩ := not_subset.1 hcon
  obtain ⟨j, hj⟩ := H.cover y
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hS (C i) (⋃ j : {j // j ≠ i}, C j) (H.closed i) (isClosed_iUnion_of_finite fun j => H.closed j)
    (fun w _ => by
      obtain ⟨l, hl⟩ := H.cover w
      by_cases h : l = i
      · exact Or.inl (h ▸ hl)
      · exact Or.inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩)) ⟨x, hx, hi⟩ ⟨y, hy, mem_iUnion.2 ⟨⟨j, fun h => hyi (h ▸ hj)⟩, hj⟩⟩
  obtain ⟨⟨l, hl⟩, hzl⟩ := mem_iUnion.1 hz2
  exact hSP z (H.meet l i z hl hzl hz1) hz

/-- a point near a point of `P` lies in a common cell with it -/
theorem star : ∃ δ > 0, ∀ p ∈ P, ∀ x, dist x p < δ → ∃ i, x ∈ C i ∧ p ∈ C i := by
  have h1 : ∀ p ∈ P, ∀ᶠ x in 𝓝 p, ∃ i, x ∈ C i ∧ p ∈ C i := by
    intro p _
    have h2 : ∀ᶠ x in 𝓝 p, ∀ i, p ∉ C i → x ∉ C i := by
      rw [eventually_all]
      intro i
      by_cases h : p ∈ C i
      · exact Eventually.of_forall fun x h' => absurd h h'
      · filter_upwards [(H.closed i).isOpen_compl.mem_nhds h] with x hx _ using hx
    filter_upwards [h2] with x hx
    obtain ⟨i, hi⟩ := H.cover x
    exact ⟨i, hi, by_contra fun h => hx i h hi⟩
  choose! r hr hr' using fun p hp => Metric.eventually_nhds_iff_ball.1 (h1 p hp)
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
  obtain ⟨p₀, hp₀, hmin⟩ := exists_min_image P r H.fin hne
  exact ⟨r p₀, hr p₀ hp₀, fun p hp x hx => hr' p hp x (mem_ball.2 (hx.trans_le (hmin p hp)))⟩

/-- **expansion**: `q^k` expands a connected set of diameter `ε ρ^k` at most to the diameter `2 ε` -/
theorem expand : ∃ δ > 0, ∀ ε < δ, 0 ≤ ε → ∀ (k : ℕ) (S : Set X), IsPreconnected S → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ε * ρ ^ k) →
    ∀ x ∈ S, ∀ y ∈ S, dist (q^[k] x) (q^[k] y) ≤ 2 * ε := by
  obtain ⟨δ, hδ, hst⟩ := H.star
  refine ⟨δ, hδ, fun ε hε hε0 k => ?_⟩
  have hρ := H.ρ0
  have hstar : ∀ (k : ℕ), ∀ p ∈ P, ∀ x, dist x p ≤ ε * ρ ^ k → dist (q^[k] x) (q^[k] p) ≤ ε := by
    intro k
    induction k with
    | zero => intro p _ x hx; simpa using hx
    | succ k ih =>
      intro p hp x hx
      have h1 : ε * ρ ^ (k + 1) ≤ ε := mul_le_of_le_one_right hε0 (pow_le_one₀ hρ.le H.ρ1.le)
      obtain ⟨i, hi, hpi⟩ := hst p hp x ((hx.trans h1).trans_lt hε)
      rw [H.sim i x hi p hpi, pow_succ] at hx
      rw [iterate_succ_apply, iterate_succ_apply]
      exact ih _ (H.inv p hp) _ (le_of_mul_le_mul_left (by linarith) hρ)
  induction k with
  | zero => intro S _ hS x hx y hy; have := hS x hx y hy; simp only [pow_zero, mul_one] at this; simp only [iterate_zero, id]; linarith
  | succ k ih =>
    intro S hSc hS x hx y hy
    by_cases h : ∃ p ∈ P, p ∈ S
    · obtain ⟨p, hp, hpS⟩ := h
      have h1 := hstar (k + 1) p hp x (hS x hx p hpS)
      have h2 := hstar (k + 1) p hp y (hS y hy p hpS)
      have h3 := dist_triangle_right (q^[k + 1] x) (q^[k + 1] y) (q^[k + 1] p)
      linarith
    · push Not at h
      obtain ⟨i, hi⟩ := H.one_cell hSc h ⟨x, hx⟩
      rw [iterate_succ_apply, iterate_succ_apply]
      refine ih (q '' S) (hSc.image _ H.cont.continuousOn) ?_ _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have h1 := hS u hu v hv
      rw [H.sim i u (hi hu) v (hi hv), pow_succ] at h1
      exact le_of_mul_le_mul_left (by linarith) hρ

/-- the points which are mapped into `P` have a positive distance -/
theorem exists_sep : ∃ σ > 0, (∀ x y, q x ∈ P → q y ∈ P → dist x y < σ → x = y) ∧ ∀ x ∈ P, ∀ y ∈ P, dist x y < σ → x = y := by
  have h1 : (q ⁻¹' P).Finite := by
    have h2 : q ⁻¹' P ⊆ ⋃ i, C i ∩ q ⁻¹' P := fun x hx => by
      obtain ⟨i, hi⟩ := H.cover x; exact mem_iUnion.2 ⟨i, hi, hx⟩
    refine (finite_iUnion fun i => ?_).subset h2
    refine Finite.of_finite_image (f := q) (H.fin.subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro x hx y hy h
      have h3 := H.sim i x hx.1 y hy.1
      have h : q x = q y := h
      rw [h, dist_self, mul_zero] at h3; exact dist_eq_zero.1 h3
  have h2 := h1.union H.fin
  obtain ⟨σ, hσ, h3⟩ : ∃ σ > 0, ∀ x ∈ q ⁻¹' P ∪ P, ∀ y ∈ q ⁻¹' P ∪ P, dist x y < σ → x = y := by
    rcases (offDiag (q ⁻¹' P ∪ P)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx y hy _ => by_contra fun hne => (h ▸ (mem_offDiag.2 ⟨hx, hy, hne⟩) : (x, y) ∈ (∅ : Set (X × X)))⟩
    · obtain ⟨p, hp, hmin⟩ := exists_min_image _ (fun p : X × X => dist p.1 p.2) h2.offDiag h
      exact ⟨dist p.1 p.2, dist_pos.2 (mem_offDiag.1 hp).2.2, fun x hx y hy hxy =>
        by_contra fun hne => absurd (hmin (x, y) (mem_offDiag.2 ⟨hx, hy, hne⟩)) (not_le.2 hxy)⟩
  exact ⟨σ, hσ, fun x y hx hy => h3 x (Or.inl hx) y (Or.inl hy), fun x hx y hy => h3 x (Or.inr hx) y (Or.inr hy)⟩

/-- **contraction**: if `q^k` maps a connected set to a set of diameter `ε`, then its diameter is at most `2 ε ρ^k` -/
theorem contract : ∃ δ > 0, ∀ ε < δ, 0 ≤ ε → ∀ (k : ℕ) (S : Set X), IsPreconnected S → (∀ x ∈ S, ∀ y ∈ S, dist (q^[k] x) (q^[k] y) ≤ ε) →
    ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * ε * ρ ^ k := by
  obtain ⟨σ, hσ, hsep, hsepP⟩ := H.exists_sep
  have hρ := H.ρ0
  refine ⟨σ / 3, by positivity, fun ε hε hε0 k S hSc hS x hx y hy => ?_⟩
  have hle : ∀ k : ℕ, ε * ρ ^ k ≤ ε := fun k => mul_le_of_le_one_right hε0 (pow_le_one₀ hρ.le H.ρ1.le)
  have hnn : ∀ k : ℕ, 0 ≤ ε * ρ ^ k := fun k => by positivity
  have key : ∀ (k : ℕ) (S : Set X), IsPreconnected S → (∀ x ∈ S, ∀ y ∈ S, dist (q^[k] x) (q^[k] y) ≤ ε) →
      (∃ p ∈ P, p ∈ S ∧ ∀ u ∈ S, dist u p ≤ ε * ρ ^ k) ∨ ((∀ p ∈ P, p ∉ S) ∧ ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 2 * (ε * ρ ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro S _ hS
      simp only [iterate_zero, id] at hS
      simp only [pow_zero, mul_one]
      by_cases h : ∃ p ∈ P, p ∈ S
      · obtain ⟨p, hp, hpS⟩ := h
        exact Or.inl ⟨p, hp, hpS, fun u hu => hS u hu p hpS⟩
      · push Not at h
        exact Or.inr ⟨h, fun u hu v hv => (hS u hu v hv).trans (by linarith)⟩
    | succ k ih =>
      intro S hSc hS
      have h1 := ih (q '' S) (hSc.image _ H.cont.continuousOn) (by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        have := hS u hu v hv
        rwa [iterate_succ_apply, iterate_succ_apply] at this)
      by_cases h : ∃ p ∈ P, p ∈ S
      · obtain ⟨p', hp', hpS'⟩ := h
        left
        refine ⟨p', hp', hpS', ?_⟩
        rcases h1 with ⟨p, hp, hpS, hd⟩ | ⟨h1, -⟩
        · have h2 : q p' = p := hsepP _ (H.inv p' hp') p hp (((hd _ (mem_image_of_mem _ hpS')).trans (hle k)).trans_lt (by linarith))
          have h3 : ∀ u ∈ S, ∃ z, q z = p ∧ dist u z ≤ ε * ρ ^ (k + 1) := by
            intro u hu
            obtain ⟨i, hi⟩ := H.cover u
            obtain ⟨z, hz, hzp⟩ := H.onto i p
            refine ⟨z, hzp, ?_⟩
            rw [H.sim i u hi z hz, hzp, pow_succ, ← mul_assoc, mul_comm _ ρ]
            exact mul_le_mul_of_nonneg_left (hd _ (mem_image_of_mem _ hu)) hρ.le
          -- the balls about the preimages of `p` are disjoint
          have h4 : IsOpen {u : X | ε * ρ ^ (k + 1) < dist u p'} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
          by_contra hcon
          push Not at hcon
          obtain ⟨u, hu, hup⟩ := hcon
          obtain ⟨w, hw, hw1, hw2⟩ := hSc _ (ball p' (σ / 2)) h4 isOpen_ball (fun v hv => by
            obtain ⟨z, hz, hvz⟩ := h3 v hv
            by_cases h5 : dist v p' < σ / 2
            · exact Or.inr h5
            · exact Or.inl (show ε * ρ ^ (k + 1) < dist v p' by linarith [hle (k + 1), not_lt.1 h5])) ⟨u, hu, hup⟩ ⟨p', hpS', mem_ball_self (by linarith)⟩
          obtain ⟨z, hz, hwz⟩ := h3 w hw
          have h6 : z = p' := hsep z p' (hz ▸ hp) (h2 ▸ hp) (by
            have := dist_triangle_left z p' w
            have h7 := hle (k + 1)
            have h8 : dist w p' < σ / 2 := hw2
            linarith)
          rw [h6] at hwz
          exact absurd hwz (not_le.2 hw1)
        · exact absurd (mem_image_of_mem _ hpS') (h1 _ (H.inv p' hp'))
      · push Not at h
        right
        refine ⟨h, fun u hu v hv => ?_⟩
        obtain ⟨i, hi⟩ := H.one_cell hSc h ⟨u, hu⟩
        have h2 : dist (q u) (q v) ≤ 2 * (ε * ρ ^ k) := by
          rcases h1 with ⟨p, -, -, hd⟩ | ⟨-, hd⟩
          · have h3 := hd _ (mem_image_of_mem _ hu)
            have h4 := hd _ (mem_image_of_mem _ hv)
            have h5 := dist_triangle_right (q u) (q v) p
            linarith
          · exact hd _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)
        rw [H.sim i u (hi hu) v (hi hv), pow_succ]
        have := mul_le_mul_of_nonneg_left h2 hρ.le
        linarith
  rcases key k S hSc hS with ⟨p, -, -, hd⟩ | ⟨-, hd⟩
  · have h3 := hd _ hx
    have h4 := hd _ hy
    have h5 := dist_triangle_right x y p
    linarith
  · linarith [hd x hx y hy]

end Cells

end Gasket
