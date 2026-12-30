import Gasket.Fatou
import Gasket.Reflect
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The theorems from textbooks which are used as hypotheses

Each is stated in general form, for arbitrary functions, not for the maps `R_{λ,n,m}`. They are `Prop`s, not axioms: a theorem which
uses one of them has it as an explicit hypothesis.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology Polynomial
open OnePoint hiding some

/-- **Schoenflies theorem** (which contains the Jordan curve theorem): every homeomorphism of a Jordan curve in the sphere onto the
unit circle extends to a homeomorphism of the sphere. The Jordan curve is given by the inverse `f` of that homeomorphism. -/
def Schoenflies : Prop :=
  ∀ f : Circle → Sph, Continuous f → Injective f → ∃ H : Sph ≃ₜ Sph, ∀ z : Circle, H (f z) = ((z : ℂ) : Sph)

/-- **Carathéodory's continuity theorem** (Pommerenke, Theorem 2.1, one direction): let `f` map the unit disc conformally onto a
bounded domain `G`. If `∂G` is locally connected, then `f` has a continuous extension to the closed disc. -/
def Caratheodory : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → InjOn f (Metric.ball 0 1) →
    Bornology.IsBounded (f '' Metric.ball 0 1) → LocallyConnectedSpace (frontier (f '' Metric.ball 0 1)) →
    ∃ F : ℂ → ℂ, ContinuousOn F (Metric.closedBall 0 1) ∧ EqOn F f (Metric.ball 0 1)

/-- The rational map `P/Q` with `deg P > deg Q` as a self-map of the sphere (`P`, `Q` coprime); it fixes `∞`. -/
noncomputable def ratMap (P Q : ℂ[X]) (x : Sph) : Sph :=
  open Classical in x.elim ∞ fun z => if Q.eval z = 0 then ∞ else ((P.eval z / Q.eval z : ℂ) : Sph)

/-- The immediate basin of `∞`. -/
def immBasin (f : Sph → Sph) : Set Sph := connectedComponentIn {x | Tendsto (fun k => f^[k] x) atTop (𝓝 ∞)} ∞

/-- **Böttcher's theorem with its global form** (Milnor, Theorems 9.1 and 9.3), for a rational map with a superattracting fixed point,
which we put at `∞`: `f = P/Q` with `P`, `Q` monic and coprime and `deg P = deg Q + n`, `n ≥ 2`. Either the inverse of the Böttcher
coordinate extends to a conformal isomorphism `ψ` of `{|w| > 1} ∪ {∞}` onto the immediate basin, with `f(ψ(w)) = ψ(wⁿ)` and
`ψ(w)/w → 1`, or the immediate basin contains a critical point which is not an iterated preimage of `∞`. -/
def Boettcher : Prop :=
  ∀ (P Q : ℂ[X]) (n : ℕ), 2 ≤ n → P.Monic → Q.Monic → IsCoprime P Q → P.natDegree = Q.natDegree + n →
    (∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ {w | 1 < ‖w‖} ∧ InjOn ψ {w | 1 < ‖w‖} ∧
      (fun w => (ψ w : Sph)) '' {w | 1 < ‖w‖} = immBasin (ratMap P Q) \ {∞} ∧
      Tendsto (fun w => ψ w / w) (Bornology.cobounded ℂ) (𝓝 1) ∧
      ∀ w, 1 < ‖w‖ → ratMap P Q (ψ w) = (ψ (w ^ n) : Sph)) ∨
    ∃ c : ℂ, (c : Sph) ∈ immBasin (ratMap P Q) ∧ (derivative P * Q - P * derivative Q).eval c = 0 ∧
      ∀ k, (ratMap P Q)^[k] (c : Sph) ≠ ∞

/-- The multiplier of a point `z` with `f^k(z) = z`: the derivative of the `k`-th iterate. -/
noncomputable def multiplier (f : Sph → Sph) (k : ℕ) (z : ℂ) : ℂ := deriv (fun w : ℂ => (f^[k] (w : Sph)).elim 0 id) z

/-- The critical points of `P/Q` with `deg P ≥ deg Q + 2`: `∞` and the zeros of `P'Q - PQ'`. -/
def critSet (P Q : ℂ[X]) : Set Sph := {∞} ∪ {c | ∃ a : ℂ, c = (a : Sph) ∧ (derivative P * Q - P * derivative Q).eval a = 0}

/-- The `ω`-limit set of `c`. -/
def omegaSet (f : Sph → Sph) (c : Sph) : Set Sph := {y | MapClusterPt y atTop fun k => f^[k] c}

/-- **Postcritically finite maps have no indifferent cycles** (Milnor, Corollary 14.5): if all critical orbits are finite, then every
periodic point is superattracting or repelling. Stated for maps with a superattracting fixed point at `∞`, as in `Boettcher`. -/
def NoIndifferent : Prop :=
  ∀ (P Q : ℂ[X]) (n : ℕ), 2 ≤ n → P.Monic → Q.Monic → IsCoprime P Q → P.natDegree = Q.natDegree + n →
    (∀ c ∈ critSet P Q, (range fun k => (ratMap P Q)^[k] c).Finite) →
    ∀ (z : ℂ) (k : ℕ), 1 ≤ k → (ratMap P Q)^[k] (z : Sph) = (z : Sph) →
      multiplier (ratMap P Q) k z = 0 ∨ 1 < ‖multiplier (ratMap P Q) k z‖

/-- **Mañé's theorem** (Mañé 1993, Theorem II, part on the diameters) for maps all of whose critical orbits are finite, the only ones for which it is
used here; `mane` in `Gasket/ManeProof.lean` proves it. Let `z ∈ J(f)` be neither a parabolic periodic point nor in the
`ω`-limit set of a recurrent critical point. Then `z` has a neighbourhood `U` such that the diameters of the components of `f^{-k}(U)`
tend to `0`. Stated for maps with a superattracting fixed point at `∞`; for these `J(f)` is the boundary of the basin of `∞` (Milnor,
Corollary 4.12). "Small" is expressed by neighbourhoods `V` of the diagonal, which on the compact sphere is the same as by a metric. -/
def Mane : Prop :=
  ∀ (P Q : ℂ[X]) (n : ℕ), 2 ≤ n → P.Monic → Q.Monic → IsCoprime P Q → P.natDegree = Q.natDegree + n →
    (∀ c ∈ critSet P Q, (range fun k => (ratMap P Q)^[k] c).Finite) →
    ∀ z : ℂ, (z : Sph) ∈ frontier {x | Tendsto (fun k => (ratMap P Q)^[k] x) atTop (𝓝 ∞)} →
      (∀ k q : ℕ, 1 ≤ k → 1 ≤ q → (ratMap P Q)^[k] (z : Sph) = (z : Sph) → multiplier (ratMap P Q) k z ^ q ≠ 1) →
      (∀ c ∈ critSet P Q, c ∈ omegaSet (ratMap P Q) c → (z : Sph) ∉ omegaSet (ratMap P Q) c) →
      ∃ U ∈ 𝓝 (z : Sph), ∀ V ∈ 𝓝ˢ (diagonal Sph), ∃ k₀, ∀ k ≥ k₀, ∀ C ⊆ (ratMap P Q)^[k] ⁻¹' U, IsPreconnected C → C ×ˢ C ⊆ V

/-- The postcritical set: the forward images of the critical points. -/
def postCrit (P Q : ℂ[X]) : Set Sph := {y | ∃ c ∈ critSet P Q, ∃ k : ℕ, 1 ≤ k ∧ y = (ratMap P Q)^[k] c}

/-- **Uniqueness part of Thurston's theorem** (Douady and Hubbard 1993, Theorem 1), for two maps which are conjugate: let the rational maps `f` and `g` be
postcritically finite, let the orbifold of `f` be hyperbolic, and let the orientation preserving homeomorphism `Ψ` of the sphere conjugate `f` to `g` (then `f`
and `g` are equivalent in the sense of Thurston, with `θ = θ' = Ψ`). Then `f` and `g` are conjugate by a Möbius transformation `M`.
Stated for maps with a superattracting fixed point at `∞`, which is a point of infinite order of the orbifold. The orbifold is hyperbolic if there are three further
postcritical points, since each of them has order at least `2`. That `Ψ` preserves the orientation is expressed by the stronger condition that `Ψ` is holomorphic
near some point. -/
def Thurston : Prop :=
  ∀ (P Q : ℂ[X]) (n : ℕ) (P' Q' : ℂ[X]) (n' : ℕ), 2 ≤ n → P.Monic → Q.Monic → IsCoprime P Q → P.natDegree = Q.natDegree + n →
    2 ≤ n' → P'.Monic → Q'.Monic → IsCoprime P' Q' → P'.natDegree = Q'.natDegree + n' →
    (postCrit P Q).Finite → (postCrit P' Q').Finite →
    (∃ z₁ z₂ z₃ : ℂ, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ (z₁ : Sph) ∈ postCrit P Q ∧ (z₂ : Sph) ∈ postCrit P Q ∧ (z₃ : Sph) ∈ postCrit P Q) →
    ∀ Ψ : Sph ≃ₜ Sph, (∀ x, Ψ (ratMap P Q x) = ratMap P' Q' (Ψ x)) →
      (∃ (z₀ : ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h z₀ ∧ ∀ᶠ z : ℂ in 𝓝 z₀, Ψ (z : Sph) = (h z : Sph)) →
      ∃ M : Sph ≃ₜ Sph, (∀ x, M (ratMap P Q x) = ratMap P' Q' (M x)) ∧
        ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ z : ℂ, c * z + d ≠ 0 → M (z : Sph) = (((a * z + b) / (c * z + d) : ℂ) : Sph)

/-! ### Consequences of the Schoenflies theorem -/

/-- The two sides of a Jordan curve which is straightened by `H`. -/
theorem jordan_sides {f : Circle → Sph} {H : Sph ≃ₜ Sph} (hH : ∀ z : Circle, H (f z) = ((z : ℂ) : Sph)) {W₁ W₂ : Set Sph}
    (h₁ : W₁ = H ⁻¹' ((↑) '' Metric.ball (0 : ℂ) 1)) (h₂ : W₂ = H ⁻¹' nbInf 1) :
    IsOpen W₁ ∧ IsOpen W₂ ∧ IsPreconnected W₁ ∧ IsPreconnected W₂ ∧ Disjoint W₁ W₂ ∧
      W₁ ∪ W₂ = (range f)ᶜ ∧ frontier W₁ = range f ∧ frontier W₂ = range f := by
  subst h₁ h₂
  have hr : range f = H ⁻¹' ((↑) '' Metric.sphere (0 : ℂ) 1) := by
    ext x; constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), (hH z).symm⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨⟨z, hz⟩, H.injective ((hH ⟨z, hz⟩).trans h)⟩
  have hb : IsOpen ((↑) '' Metric.ball (0 : ℂ) 1 : Set Sph) := isOpen_image_coe.2 Metric.isOpen_ball
  have hsph : ∀ x : Sph, x ∈ ((↑) '' Metric.ball (0 : ℂ) 1 : Set Sph) ∨ x ∈ ((↑) '' Metric.sphere (0 : ℂ) 1 : Set Sph) ∨
      x ∈ nbInf 1 := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact Or.inr (Or.inr (infty_mem_nbInf 1))
    | coe z =>
      rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · exact Or.inl ⟨z, by simpa using h, rfl⟩
      · exact Or.inr (Or.inl ⟨z, by simpa using h, rfl⟩)
      · exact Or.inr (Or.inr (coe_mem_nbInf.2 h))
  have d1 : ∀ x : Sph, x ∈ ((↑) '' Metric.ball (0 : ℂ) 1 : Set Sph) → x ∉ ((↑) '' Metric.sphere (0 : ℂ) 1 : Set Sph) := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    rw [coe_injective h] at hw; simp at hz hw; linarith
  have d2 : ∀ x : Sph, x ∈ nbInf 1 → x ∉ ((↑) '' Metric.sphere (0 : ℂ) 1 : Set Sph) := by
    rintro _ hx ⟨w, hw, rfl⟩
    rw [coe_mem_nbInf] at hx; simp at hw; linarith
  have d3 : ∀ x : Sph, x ∈ ((↑) '' Metric.ball (0 : ℂ) 1 : Set Sph) → x ∉ nbInf 1 := by
    rintro _ ⟨z, hz, rfl⟩ hx
    rw [coe_mem_nbInf] at hx; simp at hz; linarith
  -- every point of the circle is a limit of points of both sides
  have cl : ∀ w ∈ Metric.sphere (0 : ℂ) 1, (w : Sph) ∈ closure ((↑) '' Metric.ball (0 : ℂ) 1 : Set Sph) ∧
      (w : Sph) ∈ closure (nbInf 1) := by
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa using hw
    constructor
    · refine image_closure_subset_closure_image continuous_coe ⟨w, ?_, rfl⟩
      rw [closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall hw
    · have h1 : Tendsto (fun k : ℕ => (((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * w)) atTop (𝓝 (((1 + 0 : ℝ) : ℂ) * w)) :=
        ((continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)).mul_const w
      rw [add_zero, ofReal_one, one_mul] at h1
      refine mem_closure_of_tendsto ((continuous_coe.tendsto w).comp h1) (Eventually.of_forall fun k => ?_)
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      change ((_ : ℂ) : Sph) ∈ _
      rw [coe_mem_nbInf, norm_mul, hw', mul_one, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have fr : ∀ {A A' : Set Sph}, IsOpen A → IsOpen A' → (∀ x, x ∈ A → x ∉ A') →
      (∀ x : Sph, x ∈ A ∨ x ∈ ((↑) '' Metric.sphere (0 : ℂ) 1 : Set Sph) ∨ x ∈ A') →
      (∀ x : Sph, x ∈ A → x ∉ ((↑) '' Metric.sphere (0 : ℂ) 1 : Set Sph)) →
      (∀ w ∈ Metric.sphere (0 : ℂ) 1, (w : Sph) ∈ closure A) → frontier A = (↑) '' Metric.sphere (0 : ℂ) 1 := by
    intro A A' hA hA' hd h3 h4 h5
    rw [hA.frontier_eq]
    apply subset_antisymm
    · rintro x ⟨hx1, hx2⟩
      rcases h3 x with h | h | h
      · exact absurd h hx2
      · exact h
      · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx1 A' hA' h
        exact absurd hy1 (hd y hy2)
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨h5 w hw, fun h => h4 _ h ⟨w, hw, rfl⟩⟩
  refine ⟨hb.preimage H.continuous, (isOpen_nbInf 1).preimage H.continuous,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.isPreconnected_preimage.2 (((convex_ball (0 : ℂ) 1).isPreconnected).image _ continuous_coe.continuousOn)
  · exact H.isPreconnected_preimage.2 (isPreconnected_nbInf one_pos)
  · exact Set.disjoint_left.2 fun x h1 h2 => d3 _ h1 h2
  · rw [hr]; ext x; constructor
    · rintro (h | h)
      · exact d1 _ h
      · exact d2 _ h
    · intro h
      rcases hsph (H x) with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 h
      · exact Or.inr h1
  · rw [hr, ← H.preimage_frontier, fr hb (isOpen_nbInf 1) d3 hsph d1 fun w hw => (cl w hw).1]
  · rw [hr, ← H.preimage_frontier, fr (isOpen_nbInf 1) hb (fun x h1 h2 => d3 x h2 h1) (fun x => by
      rcases hsph x with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h) d2 fun w hw => (cl w hw).2]

/-- **Jordan curve theorem**: a Jordan curve has two sides. -/
theorem jordan (hS : Schoenflies) {f : Circle → Sph} (hf : Continuous f) (hi : Injective f) :
    ∃ W₁ W₂ : Set Sph, IsOpen W₁ ∧ IsOpen W₂ ∧ IsPreconnected W₁ ∧ IsPreconnected W₂ ∧ Disjoint W₁ W₂ ∧
      W₁ ∪ W₂ = (range f)ᶜ ∧ frontier W₁ = range f ∧ frontier W₂ = range f := by
  obtain ⟨H, hH⟩ := hS f hf hi
  exact ⟨_, _, jordan_sides hH rfl rfl⟩

/-- A Jordan domain containing `∞`: the curve can be straightened such that the domain becomes the exterior of the unit disc. -/
theorem straighten (hS : Schoenflies) {f : Circle → Sph} (hf : Continuous f) (hi : Injective f) {B : Set Sph} (hB : IsOpen B)
    (hBc : IsPreconnected B) (hne : B.Nonempty) (hfr : frontier B = range f) :
    ∃ H : Sph ≃ₜ Sph, (∀ z : Circle, H (f z) = ((z : ℂ) : Sph)) ∧ B = H ⁻¹' nbInf 1 := by
  obtain ⟨H, hH⟩ := hS f hf hi
  obtain ⟨o1, o2, c1, c2, -, hW, -, -⟩ := jordan_sides hH rfl rfl
  have hoff : B ⊆ (range f)ᶜ := fun x hx h => by rw [← hfr, hB.frontier_eq] at h; exact h.2 hx
  have side : ∀ {W : Set Sph}, IsPreconnected W → W ⊆ (range f)ᶜ → B ⊆ W → B = W := by
    intro W hW h1 h2
    refine subset_antisymm h2 (hW.subset_of_closure_inter_subset hB ?_ ?_)
    · obtain ⟨x, hx⟩ := hne; exact ⟨x, h2 hx, hx⟩
    · rintro x ⟨hx1, hx2⟩
      by_contra h3
      exact h1 hx2 (hfr ▸ (hB.frontier_eq ▸ ⟨hx1, h3⟩ : x ∈ frontier B))
  rcases isPreconnected_iff_subset_of_disjoint.1 hBc _ _ o1 o2 (hW ▸ hoff) (by
      obtain ⟨-, -, -, -, d, -⟩ := jordan_sides hH rfl rfl
      rw [Set.disjoint_iff_inter_eq_empty.1 d, inter_empty]) with h | h
  · have hE := side c1 (hW ▸ subset_union_left) h
    refine ⟨H.trans (inversion 1 one_pos), fun z => ?_, ?_⟩
    · change invFun (1 : ℝ) (H (f z)) = _
      rw [hH, invFun_coe _ z.coe_ne_zero]
      congr 1
      have h1 : (z : ℂ) * conj (z : ℂ) = 1 := by rw [mul_conj, normSq_eq_norm_sq, Circle.norm_coe]; simp
      rw [div_eq_iff (by simp), h1, ofReal_one]
    · rw [hE]; ext x
      change H x ∈ ((↑) '' Metric.ball (0 : ℂ) 1 : Set Sph) ↔ invFun (1 : ℝ) (H x) ∈ nbInf 1
      induction H x using OnePoint.rec with
      | infty =>
        rw [invFun_infty, coe_mem_nbInf]
        exact ⟨fun ⟨z, _, h⟩ => absurd h (coe_ne_infty z), fun h => by simp at h; linarith⟩
      | coe z =>
        rw [coe_injective.mem_set_image, mem_ball_zero_iff]
        by_cases hz : z = 0
        · subst hz; rw [invFun_zero]; exact ⟨fun _ => infty_mem_nbInf 1, fun _ => by simp⟩
        · rw [invFun_coe _ hz, coe_mem_nbInf, norm_div, RCLike.norm_conj, ofReal_one, norm_one,
            one_lt_div (norm_pos_iff.2 hz)]
  · exact ⟨H, hH, side c2 (hW ▸ subset_union_right) h⟩

end Gasket
