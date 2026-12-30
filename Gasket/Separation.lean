import Gasket.CutOne
import Gasket.CutTwo
import Gasket.GasketDefs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Lemma 6.1: separation by finite sets

`K` is a compact subset of the sphere whose complementary components are Jordan domains, and `P ⊆ K` is finite. The proof does not use Euler's formula:
the pieces of `K \ P` are regarded as colours, at every point of `P` at most two colours accumulate (`col_le_two`), and every colour meets another one in at
least two points of `P` (`two_changes`); then one counts.
-/

namespace Gasket

open Function Set Topology Complex
open OnePoint hiding some

/-! ### General facts -/

theorem meets_frontier {X : Type*} [TopologicalSpace X] {V F : Set X} (hV : IsPreconnected V) (hF : IsOpen F) (h1 : (V ∩ F).Nonempty)
    (h2 : ¬ V ⊆ F) : (V ∩ frontier F).Nonempty := by
  by_contra h
  apply h2
  refine hV.subset_of_closure_inter_subset hF h1 ?_
  rintro x ⟨hx, hxV⟩
  by_contra h3
  exact h ⟨x, hxV, hF.frontier_eq ▸ ⟨hx, h3⟩⟩

theorem comp_open {K F : Set Sph} (hK : IsClosed K) (hF : F ∈ Comps K) : IsOpen F := by
  obtain ⟨x, -, rfl⟩ := hF; exact hK.isOpen_compl.connectedComponentIn

theorem comp_disj {K F : Set Sph} (hF : F ∈ Comps K) : Disjoint F K := by
  obtain ⟨x, -, rfl⟩ := hF; exact disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy

theorem comp_frontier {K F : Set Sph} (hK : IsClosed K) (hF : F ∈ Comps K) : frontier F ⊆ K := by
  obtain ⟨x, -, rfl⟩ := hF
  intro y hy
  by_contra h
  exact frontier_component_disjoint hK.isOpen_compl _ hy h

theorem comp_eq {K F : Set Sph} (hF : F ∈ Comps K) {u : Sph} (hu : u ∈ F) : F = connectedComponentIn Kᶜ u := by
  obtain ⟨x, -, rfl⟩ := hF; exact connectedComponentIn_eq hu

theorem comp_unique {K F F' : Set Sph} (hF : F ∈ Comps K) (hF' : F' ∈ Comps K) {u : Sph} (hu : u ∈ F) (hu' : u ∈ F') : F = F' :=
  (comp_eq hF hu).trans (comp_eq hF' hu').symm

theorem comp_mem {K : Set Sph} {u : Sph} (hu : u ∉ K) : ∃ F ∈ Comps K, u ∈ F := ⟨_, ⟨u, hu, rfl⟩, mem_connectedComponentIn hu⟩

/-- a neighbourhood of a point of the colour `O`: all its points of `K` have this colour, and so has a boundary point of every component which it meets -/
theorem near_colour {K P O Δ : Set Sph} (hK : IsClosed K) (hP : P.Finite) (hO : IsOpen O) (hΔ : IsOpen Δ) {z : Sph} (hz : z ∈ K) (hzP : z ∉ P)
    (hzO : z ∈ O) (hzΔ : z ∈ Δ) : ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Δ ∧ (∀ u ∈ V, u ∈ K → u ∈ O ∧ u ∉ P) ∧
      ∀ F ∈ Comps K, (V ∩ F).Nonempty → ∃ y ∈ frontier F, y ∈ Δ ∧ y ∈ O ∧ y ∉ P := by
  have hN : Δ ∩ O ∩ Pᶜ ∈ 𝓝 z := ((hΔ.inter hO).inter hP.isClosed.isOpen_compl).mem_nhds ⟨⟨hzΔ, hzO⟩, hzP⟩
  obtain ⟨V, hV, oV, hzV, cV⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 (inferInstance : LocallyConnectedSpace Sph) z _ hN
  refine ⟨V, oV, hzV, fun u hu => (hV hu).1.1, fun u hu _ => ⟨(hV hu).1.2, (hV hu).2⟩, fun F hF hne => ?_⟩
  obtain ⟨y, h1, h2⟩ := meets_frontier cV.isPreconnected (comp_open hK hF) hne fun h => disjoint_left.1 (comp_disj hF) (h hzV) hz
  exact ⟨y, h2, (hV h1).1.1, (hV h1).1.2, (hV h1).2⟩

/-- **Constancy of the colour** on a connected open set `W` in which no component has boundary points of both colours. -/
theorem colour_const {K P O O' Δ W : Set Sph} (hK : IsClosed K) (hP : P.Finite) (hO : IsOpen O) (hO' : IsOpen O') (hcov : K \ P ⊆ O ∪ O')
    (hdis : ∀ x ∈ K \ P, ¬ (x ∈ O ∧ x ∈ O')) (hΔ : IsOpen Δ) (oW : IsOpen W) (cW : IsPreconnected W) (hWΔ : W ⊆ Δ) (hWP : Disjoint W P)
    (h1 : ∀ F ∈ Comps K, (F ∩ W).Nonempty → ¬ ((∃ y ∈ frontier F, y ∈ Δ ∧ y ∈ O ∧ y ∉ P) ∧ ∃ y ∈ frontier F, y ∈ Δ ∧ y ∈ O' ∧ y ∉ P))
    (h2 : ∀ F ∈ Comps K, (F ∩ W).Nonempty → ∃ y ∈ frontier F, y ∈ Δ ∧ y ∉ P) :
    ¬ ((∃ z ∈ closure W, z ∈ Δ ∧ z ∈ K ∧ z ∈ O ∧ z ∉ P) ∧ ∃ z ∈ closure W, z ∈ Δ ∧ z ∈ K ∧ z ∈ O' ∧ z ∉ P) := by
  let A : Set Sph → Set Sph := fun Q => {u | u ∈ W ∧ ((u ∈ K ∧ u ∈ Q) ∨ ∃ F ∈ Comps K, u ∈ F ∧ ∃ y ∈ frontier F, y ∈ Δ ∧ y ∈ Q ∧ y ∉ P)}
  have oA : ∀ Q, IsOpen Q → IsOpen (A Q) := by
    intro Q oQ
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨huW, ⟨huK, huQ⟩ | ⟨F, hF, huF, hy⟩⟩
    · obtain ⟨V, oV, huV, -, hV1, hV2⟩ := near_colour hK hP oQ hΔ huK (disjoint_left.1 hWP huW) huQ (hWΔ huW)
      filter_upwards [oV.mem_nhds huV, oW.mem_nhds huW] with v hv hvW
      refine ⟨hvW, ?_⟩
      by_cases hvK : v ∈ K
      · exact Or.inl ⟨hvK, (hV1 v hv hvK).1⟩
      · obtain ⟨F, hF, hvF⟩ := comp_mem hvK
        exact Or.inr ⟨F, hF, hvF, hV2 F hF ⟨v, hv, hvF⟩⟩
    · filter_upwards [(comp_open hK hF).mem_nhds huF, oW.mem_nhds huW] with v hv hvW using ⟨hvW, Or.inr ⟨F, hF, hv, hy⟩⟩
  have hU : W ⊆ A O ∪ A O' := by
    intro u hu
    by_cases huK : u ∈ K
    · rcases hcov ⟨huK, disjoint_left.1 hWP hu⟩ with h | h
      · exact Or.inl ⟨hu, Or.inl ⟨huK, h⟩⟩
      · exact Or.inr ⟨hu, Or.inl ⟨huK, h⟩⟩
    · obtain ⟨F, hF, huF⟩ := comp_mem huK
      obtain ⟨y, hy, hyΔ, hyP⟩ := h2 F hF ⟨u, huF, hu⟩
      rcases hcov ⟨comp_frontier hK hF hy, hyP⟩ with h | h
      · exact Or.inl ⟨hu, Or.inr ⟨F, hF, huF, y, hy, hyΔ, h, hyP⟩⟩
      · exact Or.inr ⟨hu, Or.inr ⟨F, hF, huF, y, hy, hyΔ, h, hyP⟩⟩
  have hD : ∀ u, u ∈ A O → u ∉ A O' := by
    rintro u ⟨huW, ⟨huK, huO⟩ | ⟨F, hF, huF, hy⟩⟩ ⟨-, ⟨huK', huO'⟩ | ⟨F', hF', huF', hy'⟩⟩
    · exact hdis u ⟨huK, disjoint_left.1 hWP huW⟩ ⟨huO, huO'⟩
    · exact disjoint_left.1 (comp_disj hF') huF' huK
    · exact disjoint_left.1 (comp_disj hF) huF huK'
    · obtain rfl := comp_unique hF hF' huF huF'
      exact h1 F hF ⟨u, huF, huW⟩ ⟨hy, hy'⟩
  have hne : ∀ Q, IsOpen Q → (∃ z ∈ closure W, z ∈ Δ ∧ z ∈ K ∧ z ∈ Q ∧ z ∉ P) → (W ∩ A Q).Nonempty := by
    rintro Q oQ ⟨z, hzW, hzΔ, hzK, hzQ, hzP⟩
    obtain ⟨V, oV, hzV, -, hV1, hV2⟩ := near_colour hK hP oQ hΔ hzK hzP hzQ hzΔ
    obtain ⟨u, huV, huW⟩ := mem_closure_iff.1 hzW V oV hzV
    refine ⟨u, huW, huW, ?_⟩
    by_cases huK : u ∈ K
    · exact Or.inl ⟨huK, (hV1 u huV huK).1⟩
    · obtain ⟨F, hF, huF⟩ := comp_mem huK
      exact Or.inr ⟨F, hF, huF, hV2 F hF ⟨u, huV, huF⟩⟩
  rintro ⟨hz, hz'⟩
  obtain ⟨u, -, hu, hu'⟩ := cW _ _ (oA O hO) (oA O' hO') hU (hne O hO hz) (hne O' hO' hz')
  exact hD u hu hu'

/-! ### Jordan curves and finite sets -/

/-- every point of a Jordan curve is a limit of points of the curve off a given finite set -/
theorem curve_near {e : UnitAddCircle → Sph} (he : Continuous e) (hi : Injective e) {P : Set Sph} (hP : P.Finite) {x : Sph} (hx : x ∈ range e)
    {Δ : Set Sph} (hΔ : IsOpen Δ) (hxΔ : x ∈ Δ) : ∃ y ∈ range e, y ∈ Δ ∧ y ∉ P := by
  obtain ⟨a, rfl⟩ := hx
  have h1 : (e ⁻¹' P).Finite := hP.preimage hi.injOn
  have : Nontrivial UnitAddCircle := ⟨⟨((1 / 2 : ℝ) : UnitAddCircle), 0, fun h => by
    have := coe_small h (by norm_num) (by norm_num); norm_num at this⟩⟩
  have h2 : Dense (e ⁻¹' P)ᶜ := by
    have := (dense_univ (X := UnitAddCircle)).sdiff_finite (t := e ⁻¹' P) h1
    rwa [← compl_eq_univ_sdiff] at this
  obtain ⟨b, hb, hb'⟩ := h2.inter_open_nonempty (e ⁻¹' Δ) (hΔ.preimage he) ⟨a, hxΔ⟩
  exact ⟨e b, ⟨b, rfl⟩, hb, hb'⟩

/-- a finite set does not separate the sphere -/
theorem compl_finite_conn {P : Set Sph} (hP : P.Finite) : IsPreconnected Pᶜ := by
  have h1 : ((fun z : ℂ => (z : Sph)) ⁻¹' P).Finite := hP.preimage coe_injective.injOn
  have h2 := (Set.Countable.isConnected_compl_of_one_lt_rank (E := ℂ) (by simp) (Set.Finite.countable h1)).isPreconnected.image _ continuous_coe.continuousOn
  refine h2.subset_closure ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact hz
  · intro x hx
    rw [mem_closure_iff]
    intro V oV hxV
    have h3 : (V ∩ Pᶜ).Nonempty := ⟨x, hxV, hx⟩
    have o3 : IsOpen (V ∩ Pᶜ) := oV.inter hP.isClosed.isOpen_compl
    have h4 : Dense (range ((↑) : ℂ → Sph)) := denseRange_coe
    obtain ⟨_, ⟨h5, h6⟩, z, rfl⟩ := h4.inter_open_nonempty _ o3 h3
    exact ⟨z, h5, z, h6, rfl⟩

/-- small connected neighbourhoods of a point, without the point -/
theorem punctured_nhds (x : Sph) {N : Set Sph} (hN : N ∈ 𝓝 x) :
    ∃ Δ, IsOpen Δ ∧ x ∈ Δ ∧ Δ ⊆ N ∧ IsPreconnected Δ ∧ IsPreconnected (Δ \ {x}) := by
  have key : ∀ (z : ℂ) (r : ℝ), 0 < r → IsPreconnected (Metric.ball z r \ {z}) := by
    intro z r hr
    have h1 := (isConnected_compl_singleton_of_one_lt_rank (E := ℂ) (by simp) 0).isPreconnected
    have h2 := h1.image (OpenPartialHomeomorph.univBall z r) (by
      have := OpenPartialHomeomorph.continuous_univBall z r; exact this.continuousOn)
    convert h2 using 1
    ext w; constructor
    · rintro ⟨hw, hwz⟩
      rw [← OpenPartialHomeomorph.univBall_target z hr] at hw
      refine ⟨(OpenPartialHomeomorph.univBall z r).symm w, fun h => hwz ?_, (OpenPartialHomeomorph.univBall z r).right_inv hw⟩
      have := (OpenPartialHomeomorph.univBall z r).right_inv hw
      rw [mem_singleton_iff.1 h, OpenPartialHomeomorph.univBall_apply_zero] at this
      exact this.symm
    · rintro ⟨v, hv, rfl⟩
      have hs : ∀ v, v ∈ (OpenPartialHomeomorph.univBall z r).source := fun v => by rw [OpenPartialHomeomorph.univBall_source]; trivial
      refine ⟨OpenPartialHomeomorph.univBall_target z hr ▸ (OpenPartialHomeomorph.univBall z r).map_source (hs v), fun h => hv ?_⟩
      have h' := (mem_singleton_iff.1 h).trans (OpenPartialHomeomorph.univBall_apply_zero z r).symm
      exact (OpenPartialHomeomorph.univBall z r).injOn (hs v) (hs 0) h'
  have fin : ∀ (z : ℂ) {N : Set Sph}, N ∈ 𝓝 (z : Sph) → ∃ Δ, IsOpen Δ ∧ (z : Sph) ∈ Δ ∧ Δ ⊆ N ∧ IsPreconnected Δ ∧ IsPreconnected (Δ \ {(z : Sph)}) := by
    intro z N hN
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (continuous_coe.continuousAt.preimage_mem_nhds hN)
    refine ⟨(↑) '' Metric.ball z ε, isOpen_image_coe.2 Metric.isOpen_ball, ⟨z, Metric.mem_ball_self hε, rfl⟩, image_subset_iff.2 h,
      (convex_ball z ε).isPreconnected.image _ continuous_coe.continuousOn, ?_⟩
    rw [← image_singleton, ← image_sdiff coe_injective]
    exact (key z ε hε).image _ continuous_coe.continuousOn
  induction x using OnePoint.rec with
  | coe z => exact fin z hN
  | infty =>
    have h0 : rcp.symm ((0 : ℂ) : Sph) = ∞ := by rw [← rcp_infty, Homeomorph.symm_apply_apply]
    obtain ⟨Δ, h1, h2, h3, h4, h5⟩ := fin 0 (N := rcp.symm ⁻¹' N) (rcp.symm.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact hN))
    refine ⟨rcp.symm '' Δ, rcp.symm.isOpenMap _ h1, ⟨_, h2, h0⟩, image_subset_iff.2 h3, h4.image _ rcp.symm.continuous.continuousOn, ?_⟩
    rw [← h0, ← image_singleton, ← image_sdiff rcp.symm.injective]
    exact h5.image _ rcp.symm.continuous.continuousOn

/-- small connected neighbourhoods of a boundary point of a Jordan domain, without the closed domain -/
theorem jordan_nhds (hS : Schoenflies) {D : Set Sph} (hD : IsJordanDomain D) {x : Sph} (hx : x ∈ frontier D) {N : Set Sph} (hN : N ∈ 𝓝 x) :
    ∃ Δ W, IsOpen Δ ∧ x ∈ Δ ∧ Δ ⊆ N ∧ IsPreconnected Δ ∧ IsOpen W ∧ IsPreconnected W ∧ W ⊆ Δ ∧ Disjoint W (closure D) ∧ Δ \ D ⊆ closure W := by
  obtain ⟨oD, cD, e, he, hi, hr⟩ := hD
  let φ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
  obtain ⟨H, hH, hDH⟩ := straighten hS (f := e ∘ φ) (he.comp φ.continuous) (hi.comp φ.injective) oD cD.isPreconnected cD.nonempty
    (by rw [← hr, range_comp, φ.surjective.range_eq, image_univ])
  have hfr : ∀ y, y ∈ frontier D ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ H y = z := by
    intro y; rw [← hr]; constructor
    · rintro ⟨t, rfl⟩
      refine ⟨φ.symm t, Circle.norm_coe _, ?_⟩
      rw [← hH]; simp
    · rintro ⟨z, hz, h⟩
      exact ⟨φ (mkC z hz), H.injective ((hH (mkC z hz)).trans h.symm)⟩
  obtain ⟨ζ, hζ, hxζ⟩ := (hfr x).1 hx
  have hN' : H.symm ⁻¹' N ∈ 𝓝 (ζ : Sph) := H.symm.continuous.continuousAt.preimage_mem_nhds (by rw [← hxζ, H.symm_apply_apply]; exact hN)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (continuous_coe.continuousAt.preimage_mem_nhds hN')
  have him : ∀ {s : Set ℂ} {y}, y ∈ H.symm '' ((↑) '' s : Set Sph) ↔ ∃ z ∈ s, H y = z := by
    intro s y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, H.apply_symm_apply _⟩
    · rintro ⟨z, hz, h⟩; exact ⟨_, ⟨z, hz, rfl⟩, by rw [← h, H.symm_apply_apply]⟩
  refine ⟨H.symm '' ((↑) '' Metric.ball ζ ε), H.symm '' ((↑) '' (Metric.ball ζ ε ∩ Metric.ball 0 1)), H.symm.isOpenMap _ (isOpen_image_coe.2 Metric.isOpen_ball),
    him.2 ⟨ζ, Metric.mem_ball_self hε, hxζ⟩, ?_, ((convex_ball ζ ε).isPreconnected.image _ continuous_coe.continuousOn).image _ H.symm.continuous.continuousOn,
    H.symm.isOpenMap _ (isOpen_image_coe.2 (Metric.isOpen_ball.inter Metric.isOpen_ball)),
    (((convex_ball ζ ε).inter (convex_ball 0 1)).isPreconnected.image _ continuous_coe.continuousOn).image _ H.symm.continuous.continuousOn,
    image_mono (image_mono inter_subset_left), ?_, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hεN hz
  · rw [disjoint_left]
    intro y hy hyD
    obtain ⟨z, ⟨-, hz⟩, hyz⟩ := him.1 hy
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [closure_eq_self_union_frontier] at hyD
    rcases hyD with h | h
    · rw [hDH, mem_preimage, hyz, coe_mem_nbInf] at h; linarith
    · obtain ⟨z', hz', h'⟩ := (hfr y).1 h
      rw [hyz] at h'; rw [coe_injective h'] at hz; linarith
  · rintro y ⟨hy, hyD⟩
    obtain ⟨z, hz, hyz⟩ := him.1 hy
    have hz1 : ‖z‖ ≤ 1 := by
      by_contra h; exact hyD (by rw [hDH, mem_preimage, hyz, coe_mem_nbInf]; exact not_le.1 h)
    have hz2 : z ∈ closure (Metric.ball ζ ε ∩ Metric.ball (0 : ℂ) 1) := by
      apply Metric.isOpen_ball.inter_closure
      rw [closure_ball _ one_ne_zero]; exact ⟨hz, by simpa using hz1⟩
    have h3 : Continuous fun w : ℂ => H.symm (w : Sph) := H.symm.continuous.comp continuous_coe
    have := image_closure_subset_closure_image h3 ⟨z, hz2, rfl⟩
    rw [image_image]; rw [show y = H.symm (z : Sph) by rw [← hyz, H.symm_apply_apply]]; exact this

/-! ### Colours -/

/-- the assumptions of Lemma 6.1 on `K` and `P` -/
structure SepData (K P : Set Sph) : Prop where
  closed : IsClosed K
  jordan : ∀ F ∈ Comps K, IsJordanDomain F
  fin : P.Finite
  sub : P ⊆ K
  /-- no point of `P` lies on the boundary of three components -/
  three : ∀ x ∈ P, ∀ F₁ ∈ Comps K, ∀ F₂ ∈ Comps K, ∀ F₃ ∈ Comps K, F₁ ≠ F₂ → F₁ ≠ F₃ → F₂ ≠ F₃ → x ∈ frontier F₁ → x ∈ frontier F₂ → x ∉ frontier F₃

/-- `K \ P` is the disjoint union of the non-empty relatively open sets `(K \ P) ∩ O i` -/
structure Colouring {ι : Type*} (K P : Set Sph) (O : ι → Set Sph) : Prop where
  op : ∀ i, IsOpen (O i)
  cover : K \ P ⊆ ⋃ i, O i
  disj : ∀ x ∈ K \ P, ∀ i j, x ∈ O i → x ∈ O j → i = j
  ne : ∀ i, ((K \ P) ∩ O i).Nonempty

/-- the colours which accumulate at `x` along `A` -/
def colAt {ι : Type*} (P : Set Sph) (O : ι → Set Sph) (A : Set Sph) (x : Sph) : Set ι := {i | x ∈ closure ((A ∩ O i) \ P)}

section
variable {ι : Type*} {K P : Set Sph} {O : ι → Set Sph}

theorem colAt_mono {A B : Set Sph} (h : A ⊆ B) (x : Sph) : colAt P O A x ⊆ colAt P O B x := fun _ hi =>
  closure_mono (sdiff_subset_sdiff_left (inter_subset_inter_left _ h)) hi

theorem colAt_union [Finite ι] {A : Set Sph} {x : Sph} {I : Set ι} (h : x ∈ closure ((A ∩ ⋃ i ∈ I, O i) \ P)) : ∃ i ∈ I, i ∈ colAt P O A x := by
  have e : (A ∩ ⋃ i ∈ I, O i) \ P = ⋃ i ∈ I, ((A ∩ O i) \ P) := by
    ext y; simp only [mem_sdiff, mem_inter_iff, mem_iUnion]; tauto
  rw [e, (toFinite I).closure_biUnion] at h
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
  exact ⟨i, hi, h⟩

/-- the two unions of a splitting of the colours -/
theorem Colouring.split (C : Colouring K P O) (I : Set ι) : IsOpen (⋃ i ∈ I, O i) ∧ K \ P ⊆ (⋃ i ∈ I, O i) ∪ ⋃ i ∈ Iᶜ, O i ∧
    ∀ x ∈ K \ P, ¬ (x ∈ (⋃ i ∈ I, O i) ∧ x ∈ ⋃ i ∈ Iᶜ, O i) := by
  refine ⟨isOpen_biUnion fun i _ => C.op i, fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (C.cover hx)
    by_cases h : i ∈ I
    · exact Or.inl (mem_biUnion h hi)
    · exact Or.inr (mem_biUnion (show i ∈ Iᶜ from h) hi)
  · rintro x hx ⟨h1, h2⟩
    simp only [mem_iUnion] at h1 h2
    obtain ⟨i, hi, h1⟩ := h1; obtain ⟨j, hj, h2⟩ := h2
    exact hj (C.disj x hx i j h1 h2 ▸ hi)

variable (S : SepData K P) (C : Colouring K P O)
include C

/-- a connected subset of `K \ P` has one colour -/
theorem one_colour {A : Set Sph} (hA : IsPreconnected A) (hs : A ⊆ K \ P) {x y : Sph} (hx : x ∈ A) (hy : y ∈ A) {i j : ι} (hi : x ∈ O i) (hj : y ∈ O j) :
    i = j := by
  by_contra h
  obtain ⟨h1, h2, h3⟩ := C.split {i}
  have h1' := (C.split {i}ᶜ).1
  obtain ⟨z, hz, hz1, hz2⟩ := hA _ _ h1 h1' (hs.trans h2) ⟨x, hx, mem_biUnion (mem_singleton i) hi⟩
    ⟨y, hy, mem_biUnion (show j ∈ ({i} : Set ι)ᶜ from fun e => h e.symm) hj⟩
  exact h3 z (hs hz) ⟨hz1, hz2⟩

include S

/-- **A mixed component**: two classes of colours meet on the boundary of some component. -/
theorem exists_mixed (I : Set ι) {i j : ι} (hi : i ∈ I) (hj : j ∉ I) :
    ∃ F ∈ Comps K, (∃ k ∈ I, ∃ y ∈ frontier F, y ∈ O k ∧ y ∉ P) ∧ ∃ k ∉ I, ∃ y ∈ frontier F, y ∈ O k ∧ y ∉ P := by
  by_contra hcon
  obtain ⟨h1, h2, h3⟩ := C.split I
  have hU : ∀ (J : Set ι) y, y ∈ (⋃ i ∈ J, O i) ↔ ∃ k ∈ J, y ∈ O k := fun J y => by simp
  refine colour_const S.closed S.fin h1 (C.split Iᶜ).1 h2 h3 isOpen_univ S.fin.isClosed.isOpen_compl (compl_finite_conn S.fin) (subset_univ _)
    disjoint_compl_left ?_ ?_ ⟨?_, ?_⟩
  · rintro F hF - ⟨⟨y, hy, -, hyO, hyP⟩, y', hy', -, hyO', hyP'⟩
    obtain ⟨k, hk, hyk⟩ := (hU _ _).1 hyO
    obtain ⟨k', hk', hyk'⟩ := (hU _ _).1 hyO'
    exact hcon ⟨F, hF, ⟨k, hk, y, hy, hyk, hyP⟩, k', hk', y', hy', hyk', hyP'⟩
  · rintro F hF -
    obtain ⟨-, -, e, he, hi, hr⟩ := S.jordan F hF
    obtain ⟨y, hy, -, hyP⟩ := curve_near he hi S.fin (mem_range_self 0) isOpen_univ (mem_univ _)
    exact ⟨y, hr ▸ hy, mem_univ _, hyP⟩
  · obtain ⟨z, ⟨hzK, hzP⟩, hz⟩ := C.ne i
    exact ⟨z, subset_closure hzP, mem_univ _, hzK, (hU _ _).2 ⟨i, hi, hz⟩, hzP⟩
  · obtain ⟨z, ⟨hzK, hzP⟩, hz⟩ := C.ne j
    exact ⟨z, subset_closure hzP, mem_univ _, hzK, (hU _ _).2 ⟨j, hj, hz⟩, hzP⟩

/-- **Two changes**: if two classes of colours occur on the boundary of `F`, then they meet in at least two points of `P` on this boundary. -/
theorem two_changes [Finite ι] {F : Set Sph} (hF : F ∈ Comps K) (I : Set ι) (h1 : ∃ k ∈ I, ∃ y ∈ frontier F, y ∈ O k ∧ y ∉ P)
    (h2 : ∃ k ∉ I, ∃ y ∈ frontier F, y ∈ O k ∧ y ∉ P) :
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ∈ frontier F ∧ y ∈ frontier F ∧ (∃ i ∈ I, i ∈ colAt P O (frontier F) x) ∧ (∃ i ∉ I, i ∈ colAt P O (frontier F) x) ∧
      (∃ i ∈ I, i ∈ colAt P O (frontier F) y) ∧ ∃ i ∉ I, i ∈ colAt P O (frontier F) y := by
  obtain ⟨-, -, e, he, hi, hr⟩ := S.jordan F hF
  obtain ⟨o1, hc, hd⟩ := C.split I
  have o2 := (C.split Iᶜ).1
  have hU : ∀ (J : Set ι) y, y ∈ (⋃ i ∈ J, O i) ↔ ∃ k ∈ J, y ∈ O k := fun J y => by simp
  have hK := comp_frontier S.closed hF
  set Q := ⋃ i ∈ I, O i
  set Q' := ⋃ i ∈ Iᶜ, O i
  set A := closure ((frontier F ∩ Q) \ P)
  set A' := closure ((frontier F ∩ Q') \ P)
  have hcov : frontier F ⊆ A ∪ A' := by
    intro x hx
    rw [← closure_union, mem_closure_iff]
    intro V oV hxV
    obtain ⟨y, hy, hyV, hyP⟩ := curve_near he hi S.fin (hr ▸ hx) oV hxV
    rw [hr] at hy
    rcases hc ⟨hK hy, hyP⟩ with h | h
    · exact ⟨y, hyV, Or.inl ⟨⟨hy, h⟩, hyP⟩⟩
    · exact ⟨y, hyV, Or.inr ⟨⟨hy, h⟩, hyP⟩⟩
  have hAF : A ⊆ frontier F := closure_minimal (fun x hx => hx.1.1) isClosed_frontier
  have hQA' : ∀ y ∈ Q, y ∉ A' := fun y hy h => by
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h Q o1 hy
    exact hd z ⟨hK hz2.1.1, hz2.2⟩ ⟨hz1, hz2.1.2⟩
  have hQA : ∀ y ∈ Q', y ∉ A := fun y hy h => by
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h Q' o2 hy
    exact hd z ⟨hK hz2.1.1, hz2.2⟩ ⟨hz2.1.2, hz1⟩
  have hAP : ∀ x ∈ A ∩ A', x ∈ P := by
    rintro x ⟨hx, hx'⟩
    by_contra h
    rcases hc ⟨hK (hAF hx), h⟩ with h' | h'
    · exact hQA' x h' hx'
    · exact hQA x h' hx
  obtain ⟨k, hk, y₁, hy₁, hyk, hyP⟩ := h1
  obtain ⟨k', hk', y₂, hy₂, hyk', hyP'⟩ := h2
  have m1 : y₁ ∈ Q := (hU _ _).2 ⟨k, hk, hyk⟩
  have m2 : y₂ ∈ Q' := (hU _ _).2 ⟨k', hk', hyk'⟩
  have a1 : y₁ ∈ A := subset_closure ⟨⟨hy₁, m1⟩, hyP⟩
  have a2 : y₂ ∈ A' := subset_closure ⟨⟨hy₂, m2⟩, hyP'⟩
  have hcF : IsPreconnected (frontier F) := by rw [← hr]; exact isPreconnected_range he
  obtain ⟨x, hx, hxA⟩ := isPreconnected_closed_iff.1 hcF A A' isClosed_closure isClosed_closure hcov ⟨y₁, hy₁, a1⟩ ⟨y₂, hy₂, a2⟩
  have hcx : IsPreconnected (frontier F \ {x}) := by rw [← hr]; exact AngleData.circle_minus he hi x
  obtain ⟨y, hy, hyA⟩ := isPreconnected_closed_iff.1 hcx A A' isClosed_closure isClosed_closure (sdiff_subset.trans hcov)
    ⟨y₁, ⟨hy₁, fun h => hQA' y₁ m1 (h ▸ hxA.2)⟩, a1⟩ ⟨y₂, ⟨hy₂, fun h => hQA y₂ m2 (h ▸ hxA.1)⟩, a2⟩
  exact ⟨x, hAP x hxA, y, hAP y hyA, fun h => hy.2 h.symm, hx, hy.1, colAt_union hxA.1, colAt_union hxA.2, colAt_union hyA.1, colAt_union hyA.2⟩

/-- along the boundary of one component at most two colours accumulate at a point of `P` -/
theorem colAt_two {F : Set Sph} (hF : F ∈ Comps K) {x : Sph} (hxP : x ∈ P) (hx : x ∈ frontier F) (i₀ : ι) :
    ∃ i j, colAt P O (frontier F) x ⊆ {i, j} := by
  obtain ⟨-, -, e, he, hi, hr⟩ := S.jordan F hF
  have hK := comp_frontier S.closed hF
  rw [← hr] at hx
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a
  let p : ℝ → Sph := fun s => e (s : UnitAddCircle)
  have hp : Continuous p := he.comp (AddCircle.continuous_mk' 1)
  -- a neighbourhood of `α` without further points of `P`
  have hf : (e ⁻¹' P \ {(α : UnitAddCircle)}).Finite := (S.fin.preimage hi.injOn).subset sdiff_subset
  have hn : ∀ᶠ s : ℝ in 𝓝 α, (s : UnitAddCircle) ∉ e ⁻¹' P \ {(α : UnitAddCircle)} :=
    (show Continuous fun s : ℝ => (s : UnitAddCircle) from AddCircle.continuous_mk' 1).continuousAt.eventually (hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.1 hn
  set r := min ε (1 / 2)
  have hr0 : 0 < r := lt_min hε (by norm_num)
  have hgood : ∀ s ∈ Ioo (α - r) (α + r), s ≠ α → p s ∈ K \ P := by
    intro s hs hsα
    refine ⟨hK (hr ▸ ⟨_, rfl⟩), fun h => hε' s ?_ ⟨h, fun h' => hsα ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left ε (1 / 2)]
    · have h1 : ((s - α : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, mem_singleton_iff.1 h', sub_self]
      have := coe_small h1 (by linarith [hs.1, min_le_right ε (1 / 2)]) (by linarith [hs.2, min_le_right ε (1 / 2)])
      linarith
  have side : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioo (α - r) (α + r) → α ∉ J → ∃ i, ∀ s ∈ J, ∀ k, p s ∈ O k → k = i := by
    intro J hJ hJs hJα
    by_cases h : ∃ s ∈ J, ∃ k, p s ∈ O k
    · obtain ⟨s, hs, k, hk⟩ := h
      exact ⟨k, fun s' hs' k' hk' => one_colour C (hJ.image p hp.continuousOn)
        (by rintro _ ⟨t, ht, rfl⟩; exact hgood t (hJs ht) fun h => hJα (h ▸ ht)) ⟨s', hs', rfl⟩ ⟨s, hs, rfl⟩ hk' hk⟩
    · exact ⟨i₀, fun s hs k hk => absurd ⟨s, hs, k, hk⟩ h⟩
  obtain ⟨i, hi1⟩ := side (Ioo α (α + r)) isPreconnected_Ioo (fun s hs => ⟨by linarith [hs.1], hs.2⟩) fun h => lt_irrefl _ h.1
  obtain ⟨j, hj1⟩ := side (Ioo (α - r) α) isPreconnected_Ioo (fun s hs => ⟨hs.1, by linarith [hs.2]⟩) fun h => lt_irrefl _ h.2
  refine ⟨i, j, fun k hk => ?_⟩
  have hk' : (α : UnitAddCircle) ∈ closure (e ⁻¹' (O k \ P)) := by
    rw [(he.isClosedEmbedding hi).isInducing.closure_eq_preimage_closure_image, mem_preimage]
    refine closure_mono (s := (frontier F ∩ O k) \ P) ?_ hk
    rintro y ⟨⟨hy, hy1⟩, hy2⟩
    rw [← hr] at hy
    obtain ⟨t, rfl⟩ := hy
    exact ⟨t, ⟨hy1, hy2⟩, rfl⟩
  have ho : IsOpen ((fun s : ℝ => (s : UnitAddCircle)) '' Ioo (α - r) (α + r)) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨_, ⟨s, hs, rfl⟩, hs1, hs2⟩ := mem_closure_iff.1 hk' _ ho ⟨α, ⟨by linarith, by linarith⟩, rfl⟩
  rcases lt_trichotomy s α with h | h | h
  · exact Or.inr (hj1 s ⟨hs.1, h⟩ k hs1)
  · exact absurd (h ▸ hxP) hs2
  · exact Or.inl (hi1 s ⟨h, hs.2⟩ k hs1)

omit C in
/-- only finitely many components have points of `P` on their boundary -/
theorem finite_touching : {F | F ∈ Comps K ∧ (frontier F ∩ P).Nonempty}.Finite := by
  have : {F | F ∈ Comps K ∧ (frontier F ∩ P).Nonempty} ⊆ ⋃ x ∈ P, {F | F ∈ Comps K ∧ x ∈ frontier F} := by
    rintro F ⟨hF, x, hx, hxP⟩; exact mem_biUnion hxP ⟨hF, hx⟩
  refine (S.fin.biUnion fun x hx => ?_).subset this
  by_contra h
  obtain ⟨Q, hQ, -, hc⟩ := Set.Infinite.exists_subset_ncard_eq h 3
  obtain ⟨F₁, F₂, F₃, h12, h13, h23, rfl⟩ := ncard_eq_three.1 hc
  have q1 := hQ (show F₁ ∈ ({F₁, F₂, F₃} : Set (Set Sph)) by simp)
  have q2 := hQ (show F₂ ∈ ({F₁, F₂, F₃} : Set (Set Sph)) by simp)
  have q3 := hQ (show F₃ ∈ ({F₁, F₂, F₃} : Set (Set Sph)) by simp)
  exact S.three x hx F₁ q1.1 F₂ q2.1 F₃ q3.1 h12 h13 h23 q1.2 q2.2 q3.2

/-- **One component does not suffice**: if two colours accumulate at `x ∈ P`, one of them `i`, then besides a given component `D` there is another one
along whose boundary `i` and a different colour accumulate at `x`. -/
theorem another [Finite ι] (hS : Schoenflies) {x : Sph} (hxP : x ∈ P) {i j : ι} (hij : i ≠ j) (hi : i ∈ colAt P O K x) (hj : j ∈ colAt P O K x)
    {D : Set Sph} (hD : D = ∅ ∨ D ∈ Comps K ∧ x ∈ frontier D) :
    ∃ F ∈ Comps K, F ≠ D ∧ x ∈ frontier F ∧ i ∈ colAt P O (frontier F) x ∧ ∃ k ≠ i, k ∈ colAt P O (frontier F) x := by
  by_contra hcon
  have hU : ∀ (J : Set ι) y, y ∈ (⋃ i ∈ J, O i) ↔ ∃ k ∈ J, y ∈ O k := fun J y => by simp
  obtain ⟨o1, hc, hd⟩ := C.split {i}
  have o2 := (C.split {i}ᶜ).1
  set Q := ⋃ k ∈ ({i} : Set ι), O k with hQ
  set Q' := ⋃ k ∈ ({i} : Set ι)ᶜ, O k with hQ'
  have hxK := S.sub hxP
  -- the components which touch `P`, seen from near `x`
  have hloc : ∀ F ∈ {F | F ∈ Comps K ∧ (frontier F ∩ P).Nonempty}, ∃ V ∈ 𝓝 x, F ≠ D →
      ¬ ((∃ z ∈ frontier F, z ∈ V ∧ z ∈ Q ∧ z ∉ P) ∧ ∃ z ∈ frontier F, z ∈ V ∧ z ∈ Q' ∧ z ∉ P) := by
    rintro F ⟨hF, -⟩
    by_cases hFD : F = D
    · exact ⟨univ, Filter.univ_mem, fun h => absurd hFD h⟩
    by_cases hxF : x ∈ frontier F
    swap
    · exact ⟨(frontier F)ᶜ, isClosed_frontier.isOpen_compl.mem_nhds hxF, fun _ ⟨⟨z, h1, h2, _⟩, _⟩ => h2 h1⟩
    by_cases h1 : x ∈ closure ((frontier F ∩ Q) \ P)
    · obtain ⟨k, hk, h1⟩ := colAt_union h1
      have h1' : i ∈ colAt P O (frontier F) x := (mem_singleton_iff.1 hk) ▸ h1
      have h2 : x ∉ closure ((frontier F ∩ Q') \ P) := fun h2 => by
        obtain ⟨k', hk', h2⟩ := colAt_union h2
        exact hcon ⟨F, hF, hFD, hxF, h1', k', hk', h2⟩
      exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds h2, fun _ ⟨_, z, h3, h4, h5, h6⟩ => h4 (subset_closure ⟨⟨h3, h5⟩, h6⟩)⟩
    · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds h1, fun _ ⟨⟨z, h3, h4, h5, h6⟩, _⟩ => h4 (subset_closure ⟨⟨h3, h5⟩, h6⟩)⟩
  choose! V hV hV' using hloc
  have hfin := finite_touching S
  have hN : (⋂ F ∈ {F | F ∈ Comps K ∧ (frontier F ∩ P).Nonempty}, V F) ∩ (P \ {x})ᶜ ∈ 𝓝 x :=
    Filter.inter_mem ((Filter.biInter_mem hfin).2 hV) ((S.fin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨Δ, W, oΔ, hxΔ, hΔN, cΔ, oW, cW, hWΔ, hxW, hWD, hcl⟩ : ∃ Δ W, IsOpen Δ ∧ x ∈ Δ ∧
      Δ ⊆ (⋂ F ∈ {F | F ∈ Comps K ∧ (frontier F ∩ P).Nonempty}, V F) ∩ (P \ {x})ᶜ ∧ IsPreconnected Δ ∧ IsOpen W ∧ IsPreconnected W ∧ W ⊆ Δ ∧
      x ∉ W ∧ Disjoint W D ∧ (Δ \ D) \ {x} ⊆ closure W := by
    rcases hD with rfl | ⟨hD, hxD⟩
    · obtain ⟨Δ, h1, h2, h3, h4, h5⟩ := punctured_nhds x hN
      exact ⟨Δ, Δ \ {x}, h1, h2, h3, h4, h1.sdiff isClosed_singleton, h5, sdiff_subset, fun h => h.2 rfl, disjoint_empty _,
        fun y hy => subset_closure ⟨hy.1.1, hy.2⟩⟩
    · obtain ⟨Δ, W, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := jordan_nhds hS (S.jordan D hD) hxD hN
      exact ⟨Δ, W, h1, h2, h3, h4, h5, h6, h7, fun h => disjoint_left.1 h8 h (frontier_subset_closure hxD), h8.mono_right subset_closure,
        fun y hy => h9 hy.1⟩
  have hΔP : ∀ y ∈ Δ, y ≠ x → y ∉ P := fun y hy hyx h => (hΔN hy).2 ⟨h, hyx⟩
  have hDK : ∀ y ∈ K, y ∉ D := fun y hy h => by
    rcases hD with rfl | ⟨hD, -⟩
    · exact h
    · exact disjoint_left.1 (comp_disj hD) h hy
  have hpt : ∀ (k : ι), k ∈ colAt P O K x → ∃ z ∈ closure W, z ∈ Δ ∧ z ∈ K ∧ z ∈ O k ∧ z ∉ P := by
    intro k hk
    obtain ⟨z, hz, ⟨hzK, hzO⟩, hzP⟩ := mem_closure_iff.1 hk Δ oΔ hxΔ
    exact ⟨z, hcl ⟨⟨hz, hDK z hzK⟩, fun h => hzP (by rw [mem_singleton_iff.1 h]; exact hxP)⟩, hz, hzK, hzO, hzP⟩
  refine colour_const S.closed S.fin o1 o2 hc hd oΔ oW cW hWΔ (disjoint_left.2 fun y hy => hΔP y (hWΔ hy) fun h => hxW (h ▸ hy)) ?_ ?_ ⟨?_, ?_⟩
  · rintro F hF ⟨u, huF, huW⟩ ⟨⟨y, hy, hyΔ, hyO, hyP⟩, y', hy', hyΔ', hyO', hyP'⟩
    have hFD : F ≠ D := fun h => disjoint_left.1 hWD huW (h ▸ huF)
    by_cases hFP : (frontier F ∩ P).Nonempty
    · have hVF : Δ ⊆ V F := fun z hz => mem_iInter₂.1 (hΔN hz).1 F ⟨hF, hFP⟩
      exact hV' F ⟨hF, hFP⟩ hFD ⟨⟨y, hy, hVF hyΔ, hyO, hyP⟩, y', hy', hVF hyΔ', hyO', hyP'⟩
    · obtain ⟨-, -, e, he, -, hr⟩ := S.jordan F hF
      obtain ⟨k, hk, hyk⟩ := (hU _ _).1 hyO
      obtain ⟨k', hk', hyk'⟩ := (hU _ _).1 hyO'
      have hs : frontier F ⊆ K \ P := fun z hz => ⟨comp_frontier S.closed hF hz, fun h => hFP ⟨z, hz, h⟩⟩
      exact hk' (one_colour C (hr ▸ isPreconnected_range he) hs hy hy' hyk hyk' ▸ hk)
  · rintro F hF ⟨u, huF, huW⟩
    obtain ⟨-, -, e, he, hi, hr⟩ := S.jordan F hF
    obtain ⟨y, hyΔ, hy⟩ := meets_frontier cΔ (comp_open S.closed hF) ⟨u, hWΔ huW, huF⟩ fun h => disjoint_left.1 (comp_disj hF) (h hxΔ) hxK
    obtain ⟨y', h1, h2, h3⟩ := curve_near he hi S.fin (hr ▸ hy) oΔ hyΔ
    exact ⟨y', hr ▸ h1, h2, h3⟩
  · obtain ⟨z, h1, h2, h3, h4, h5⟩ := hpt i hi
    exact ⟨z, h1, h2, h3, (hU _ _).2 ⟨i, rfl, h4⟩, h5⟩
  · obtain ⟨z, h1, h2, h3, h4, h5⟩ := hpt j hj
    exact ⟨z, h1, h2, h3, (hU _ _).2 ⟨j, hij.symm, h4⟩, h5⟩

/-- **Two components**: if two colours accumulate at `x ∈ P`, then `x` lies on the boundaries of two components, and every colour which accumulates at `x` does
so along both boundaries. -/
theorem two_comps [Finite ι] (hS : Schoenflies) {x : Sph} (hxP : x ∈ P) {i j : ι} (hij : i ≠ j) (hi : i ∈ colAt P O K x) (hj : j ∈ colAt P O K x) :
    ∃ F₁ ∈ Comps K, ∃ F₂ ∈ Comps K, F₁ ≠ F₂ ∧ x ∈ frontier F₁ ∧ x ∈ frontier F₂ ∧ colAt P O K x ⊆ colAt P O (frontier F₁) x ∧
      colAt P O K x ⊆ colAt P O (frontier F₂) x := by
  obtain ⟨F₁, h1, -, x1, -⟩ := another S C hS hxP hij hi hj (Or.inl rfl)
  obtain ⟨F₂, h2, h12, x2, -⟩ := another S C hS hxP hij hi hj (Or.inr ⟨h1, x1⟩)
  have hoth : ∀ k ∈ colAt P O K x, ∃ k' ≠ k, k' ∈ colAt P O K x := fun k _ => by
    by_cases h : k = i
    · exact ⟨j, h ▸ hij.symm, hj⟩
    · exact ⟨i, Ne.symm h, hi⟩
  refine ⟨F₁, h1, F₂, h2, h12.symm, x1, x2, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨k', hk', hk2⟩ := hoth k hk
    obtain ⟨F, hF, hne, hxF, hkF, -⟩ := another S C hS hxP hk'.symm hk hk2 (Or.inr ⟨h2, x2⟩)
    by_cases h : F = F₁
    · exact h ▸ hkF
    · exact absurd x2 (S.three x hxP F hF F₁ h1 F₂ h2 h hne h12.symm hxF x1)
  · obtain ⟨k', hk', hk2⟩ := hoth k hk
    obtain ⟨F, hF, hne, hxF, hkF, -⟩ := another S C hS hxP hk'.symm hk hk2 (Or.inr ⟨h1, x1⟩)
    by_cases h : F = F₂
    · exact h ▸ hkF
    · exact absurd x2 (S.three x hxP F hF F₁ h1 F₂ h2 hne h h12.symm hxF x1)

end

/-! ### Counting -/

section
open Finset in
/-- the double count: `r ≤ #T`, and equality forces `2` everywhere -/
theorem double_count {α ι : Type*} [Fintype ι] (T : Finset α) (c : α → Set ι) (h2 : ∀ x ∈ T, (c x).ncard ≤ 2)
    (h : ∀ i, ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ i ∈ c x ∧ i ∈ c y) :
    Fintype.card ι ≤ #T ∧ (Fintype.card ι = #T → ∀ i, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → i ∈ c x → i ∈ c y → ∀ z ∈ T, i ∈ c z → z = x ∨ z = y) := by
  classical
  let f : ι → Finset α := fun i => {x ∈ T | i ∈ c x}
  have e1 : ∑ i, #(f i) = ∑ x ∈ T, (c x).ncard := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset ι)) (t := T) (fun i x => i ∈ c x)
    rw [show ∑ i, #(f i) = ∑ i, #(T.bipartiteAbove (fun i x => i ∈ c x) i) from rfl, this]
    refine sum_congr rfl fun x _ => ?_
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [bipartiteBelow]
  have e2 : ∑ x ∈ T, (c x).ncard ≤ #T * 2 := by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h2
  have e3 : ∀ i, 2 ≤ #(f i) := fun i => by
    obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := h i
    exact one_lt_card.2 ⟨x, mem_filter.2 ⟨hx, h1⟩, y, mem_filter.2 ⟨hy, h2⟩, hxy⟩
  have e4 : Fintype.card ι * 2 ≤ ∑ i, #(f i) := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun i _ => e3 i
  refine ⟨by omega, fun he i x hx y hy hxy h1 h2 z hz h3 => ?_⟩
  by_contra hcon
  push Not at hcon
  have h3' : 2 < #(f i) := two_lt_card.2 ⟨x, mem_filter.2 ⟨hx, h1⟩, y, mem_filter.2 ⟨hy, h2⟩, z, mem_filter.2 ⟨hz, h3⟩, hxy, hcon.1.symm, hcon.2.symm⟩
  have : ∑ _i : ι, 2 < ∑ i, #(f i) := sum_lt_sum (fun i _ => e3 i) ⟨i, mem_univ _, h3'⟩
  rw [sum_const, smul_eq_mul, card_univ] at this
  omega
end

/-- the points of `P` on the boundary of two components -/
def twice (K P : Set Sph) : Set Sph := {x ∈ P | ∃ F₁ ∈ Comps K, ∃ F₂ ∈ Comps K, F₁ ≠ F₂ ∧ x ∈ frontier F₁ ∧ x ∈ frontier F₂}

/-- **Lemma 6.1**, with colours -/
theorem separation {ι : Type*} [Fintype ι] {K P : Set Sph} {O : ι → Set Sph} (hS : Schoenflies) (S : SepData K P) (C : Colouring K P O)
    (h2 : 2 ≤ Fintype.card ι) : Fintype.card ι ≤ (twice K P).ncard ∧
      (Fintype.card ι = P.ncard → ∃ F₁ ∈ Comps K, ∃ F₂ ∈ Comps K, F₁ ≠ F₂ ∧ P ⊆ frontier F₁ ∩ frontier F₂) := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 h2
  let c := colAt P O K
  -- the points where two colours meet
  have hT : {x ∈ P | (c x).Nontrivial}.Finite := S.fin.subset (sep_subset _ _)
  have hTm : ∀ x, x ∈ hT.toFinset ↔ x ∈ P ∧ (c x).Nontrivial := fun x => by rw [Finite.mem_toFinset]; rfl
  have hT2 : {x ∈ P | (c x).Nontrivial} ⊆ twice K P := by
    rintro x ⟨hx, i, hi, j, hj, hij⟩
    obtain ⟨F₁, h1, F₂, h2, h12, x1, x2, -⟩ := two_comps S C hS hx hij hi hj
    exact ⟨hx, F₁, h1, F₂, h2, h12, x1, x2⟩
  have hc2 : ∀ x ∈ hT.toFinset, (c x).ncard ≤ 2 := by
    intro x hx
    obtain ⟨hx, i, hi, j, hj, hij⟩ := (hTm x).1 hx
    obtain ⟨F₁, h1, F₂, h2, h12, x1, x2, hsub, -⟩ := two_comps S C hS hx hij hi hj
    obtain ⟨a, b, hab⟩ := colAt_two S C h1 hx x1 i
    exact (ncard_le_ncard (hsub.trans hab) (toFinite _)).trans (ncard_insert_le _ _ |>.trans (by rw [ncard_singleton]))
  have hmono : ∀ {F}, F ∈ Comps K → ∀ x, colAt P O (frontier F) x ⊆ c x := fun hF x => colAt_mono (comp_frontier S.closed hF) x
  -- on the boundary of a component with two colours, every colour of it occurs at two points
  have hbd : ∀ F ∈ Comps K, ∀ i, (∃ y ∈ frontier F, y ∈ O i ∧ y ∉ P) → (∃ k ≠ i, ∃ y ∈ frontier F, y ∈ O k ∧ y ∉ P) →
      ∃ x ∈ hT.toFinset, ∃ y ∈ hT.toFinset, x ≠ y ∧ i ∈ c x ∧ i ∈ c y ∧ x ∈ frontier F ∧ y ∈ frontier F := by
    intro F hF i h1 h2
    obtain ⟨x, hx, y, hy, hxy, xF, yF, ⟨i₁, rfl, a1⟩, ⟨k, hk, a2⟩, ⟨i₂, hi₂, a3⟩, ⟨k', hk', a4⟩⟩ := two_changes S C hF {i} ⟨i, rfl, h1⟩ h2
    obtain rfl : i₂ = i₁ := hi₂
    exact ⟨x, (hTm x).2 ⟨hx, _, hmono hF x a1, _, hmono hF x a2, fun h => hk h.symm⟩, y, (hTm y).2 ⟨hy, _, hmono hF y a3, _, hmono hF y a4, fun h => hk' h.symm⟩,
      hxy, hmono hF x a1, hmono hF y a3, xF, yF⟩
  have hall : ∀ i, ∃ x ∈ hT.toFinset, ∃ y ∈ hT.toFinset, x ≠ y ∧ i ∈ c x ∧ i ∈ c y := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨F, hF, ⟨k, hk, h1⟩, h2⟩ := exists_mixed S C {i} (mem_singleton i) (show j ∉ ({i} : Set ι) from hj)
    obtain rfl : k = i := hk
    obtain ⟨x, hx, y, hy, hxy, h3, h4, -⟩ := hbd F hF k h1 h2
    exact ⟨x, hx, y, hy, hxy, h3, h4⟩
  obtain ⟨hle, heq⟩ := double_count hT.toFinset c hc2 hall
  rw [← ncard_eq_toFinset_card _ hT] at hle heq
  refine ⟨hle.trans (ncard_le_ncard hT2 (S.fin.subset (sep_subset _ _))), fun hr => ?_⟩
  have hTP : {x ∈ P | (c x).Nontrivial} = P := eq_of_subset_of_ncard_le (sep_subset _ _) (hr ▸ hle) S.fin
  have hm : ∀ x ∈ P, x ∈ hT.toFinset := fun x hx => (hTm x).2 (hTP.symm ▸ hx : x ∈ {x ∈ P | (c x).Nontrivial})
  have hcol : ∀ x ∈ P, ∀ i j k, i ∈ c x → j ∈ c x → k ∈ c x → i ≠ j → k = i ∨ k = j := by
    intro x hx i j k hi hj hk hij
    by_contra h
    push Not at h
    have : ({i, j, k} : Set ι) ⊆ c x := by rintro _ (rfl | rfl | rfl) <;> assumption
    have := (ncard_le_ncard this (toFinite _)).trans (hc2 x (hm x hx))
    rw [ncard_eq_three.2 ⟨i, j, k, hij, h.1.symm, h.2.symm, rfl⟩] at this
    omega
  -- a component with two colours on its boundary touches all of `P`
  have key : ∀ F ∈ Comps K, ∀ x₀ ∈ P, (colAt P O (frontier F) x₀).Nontrivial → P ⊆ frontier F := by
    intro F hF x₀ _ ⟨i, hi, j, hj, hij⟩
    have hsee : ∀ x k, k ∈ colAt P O (frontier F) x → ∃ y ∈ frontier F, y ∈ O k ∧ y ∉ P := by
      intro x k hk
      obtain ⟨y, -, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 hk univ isOpen_univ (mem_univ _)
      exact ⟨y, h1, h2, h3⟩
    let I : Set ι := {k | ∃ y ∈ frontier F, y ∈ O k ∧ y ∉ P}
    have hoth : ∀ k ∈ I, ∃ k' ≠ k, ∃ y ∈ frontier F, y ∈ O k' ∧ y ∉ P := fun k _ => by
      by_cases h : k = i
      · exact ⟨j, h ▸ hij.symm, hsee x₀ j hj⟩
      · exact ⟨i, Ne.symm h, hsee x₀ i hi⟩
    -- all points of a colour of `F` lie on `∂F`, and all their colours are colours of `F`
    have hcl : ∀ k ∈ I, ∀ z ∈ P, k ∈ c z → z ∈ frontier F ∧ c z ⊆ I := by
      intro k hk z hz hkz
      obtain ⟨x, hx, y, hy, hxy, xF, yF, ⟨i₁, rfl, a1⟩, ⟨l, hl, a2⟩, ⟨i₂, hi₂, a3⟩, ⟨l', hl', a4⟩⟩ := two_changes S C hF {k} ⟨k, rfl, hk⟩ (hoth k hk)
      obtain rfl : i₂ = i₁ := hi₂
      have hz' := heq (hr.trans (by rw [hTP])) i₂ x (hm x hx) y (hm y hy) hxy (hmono hF x a1) (hmono hF y a3) z (hm z hz) hkz
      have fin : ∀ x ∈ P, i₂ ∈ colAt P O (frontier F) x → ∀ l ∉ ({i₂} : Set ι), l ∈ colAt P O (frontier F) x → c x ⊆ I := by
        intro x hx a1 l hl a2 k' hk'
        rcases hcol x hx i₂ l k' (hmono hF x a1) (hmono hF x a2) hk' (fun h => hl h.symm) with rfl | rfl
        · exact hsee x _ a1
        · exact hsee x _ a2
      rcases hz' with rfl | rfl
      · exact ⟨xF, fin _ hx a1 l hl a2⟩
      · exact ⟨yF, fin _ hy a3 l' hl' a4⟩
    have hIall : ∀ k, k ∈ I := by
      intro k
      by_contra hk
      obtain ⟨F', hF', h1, h2⟩ := exists_mixed S C I (hsee x₀ i hi : i ∈ I) hk
      obtain ⟨x, hx, -, -, -, -, -, ⟨l, hl, a1⟩, ⟨l', hl', a2⟩, -⟩ := two_changes S C hF' I h1 h2
      exact hl' ((hcl l hl x hx (hmono hF' x a1)).2 (hmono hF' x a2))
    intro z hz
    obtain ⟨-, k, hk, -⟩ := (hTm z).1 (hm z hz)
    exact (hcl k (hIall k) z hz hk).1
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  obtain ⟨x, hx, -⟩ := hall i
  obtain ⟨hx, i, hi, j, hj, hij⟩ := (hTm x).1 hx
  obtain ⟨F₁, h1, F₂, h2, h12, -, -, s1, s2⟩ := two_comps S C hS hx hij hi hj
  exact ⟨F₁, h1, F₂, h2, h12, subset_inter (key F₁ h1 x hx ⟨i, s1 hi, j, s1 hj, hij⟩) (key F₂ h2 x hx ⟨i, s2 hi, j, s2 hj, hij⟩)⟩

/-- **Lemma 6.1** (separation by finite sets). `K` is compact and all components of its complement are Jordan domains; `P ⊆ K` is finite and not empty, and none
of its points lies on the boundary of three components; `K \ P` is the disjoint union of `r` non-empty relatively open sets `M i`. Then `r ≤ max 1 p₂ ≤ p`; and
if `r = p ≥ 2`, then `P` lies on the boundaries of two different components. -/
theorem lemma_6_1 (hS : Schoenflies) {K P : Set Sph} (hK : IsCompact K) (hJ : ∀ F ∈ Comps K, IsJordanDomain F) (hP : P.Finite) (hne : P.Nonempty) (hPK : P ⊆ K)
    (h3 : ∀ x ∈ P, ∀ F₁ ∈ Comps K, ∀ F₂ ∈ Comps K, ∀ F₃ ∈ Comps K, F₁ ≠ F₂ → F₁ ≠ F₃ → F₂ ≠ F₃ → x ∈ frontier F₁ → x ∈ frontier F₂ → x ∉ frontier F₃)
    {r : ℕ} {M : Fin r → Set Sph} (hM : K \ P = ⋃ i, M i) (hMd : ∀ i j, i ≠ j → Disjoint (M i) (M j)) (hMn : ∀ i, (M i).Nonempty)
    (hMo : ∀ i, ∃ O, IsOpen O ∧ M i = (K \ P) ∩ O) :
    r ≤ max 1 (twice K P).ncard ∧ max 1 (twice K P).ncard ≤ P.ncard ∧
      (r = P.ncard → 2 ≤ r → ∃ F₁ ∈ Comps K, ∃ F₂ ∈ Comps K, F₁ ≠ F₂ ∧ P ⊆ frontier F₁ ∩ frontier F₂) := by
  choose O hO hMO using hMo
  have S : SepData K P := ⟨hK.isClosed, hJ, hP, hPK, h3⟩
  have C : Colouring K P O := by
    refine ⟨hO, fun x hx => ?_, fun x hx i j hi hj => ?_, fun i => hMO i ▸ hMn i⟩
    · rw [hM] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hMO i] at hi; exact mem_iUnion.2 ⟨i, hi.2⟩
    · by_contra hij
      exact disjoint_left.1 (hMd i j hij) (show x ∈ M i by rw [hMO i]; exact ⟨hx, hi⟩) (show x ∈ M j by rw [hMO j]; exact ⟨hx, hj⟩)
  refine ⟨?_, max_le ((ncard_pos hP).2 hne) (ncard_le_ncard (sep_subset _ _) hP), fun h1 h2 => ?_⟩
  · by_cases h : 2 ≤ r
    · have := (separation hS S C (by simpa using h)).1
      rw [Fintype.card_fin] at this; exact this.trans (le_max_right _ _)
    · exact le_max_of_le_left (by omega)
  · exact (separation hS S C (by simpa using h2)).2 (by simpa using h1)

end Gasket
