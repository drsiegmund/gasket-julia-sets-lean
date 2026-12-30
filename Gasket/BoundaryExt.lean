import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Lemma 2.3 (Boundary extension), topological core

In the article `D` is the open unit disc, `ψ` a conformal isomorphism `D → V` and `Q` a rational map. The proof uses
only: small neighbourhoods in `D` of a boundary point are connected, the sphere is compact, and `Q` is
continuous with finite fibres. This is what is assumed here.
-/

namespace Gasket

open Filter Topology Set

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace Y] [T2Space Y] [T2Space Z] {D : Set X} {ψ : X → Y} {Q : Y → Z} {Ψ : X → Z}

/-- The cluster set argument: `ψ` has a limit at every point `ζ` of the closure. -/
theorem exists_limit (hψ : ContinuousOn ψ D) (hQ : Continuous Q) (hfin : ∀ z, (Q ⁻¹' {z}).Finite)
    {ζ : X} (hζ : ζ ∈ closure D) (hconn : ∀ W ∈ 𝓝[D] ζ, ∃ W' ∈ 𝓝[D] ζ, W' ⊆ W ∧ W' ⊆ D ∧ IsPreconnected W')
    (hΨ : ContinuousWithinAt Ψ D ζ) (h : ∀ x ∈ D, Q (ψ x) = Ψ x) :
    ∃ y, Tendsto ψ (𝓝[D] ζ) (𝓝 y) := by
  have hne : (𝓝[D] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ
  -- every cluster value lies in the finite fibre
  have hcl : ∀ y, MapClusterPt y (𝓝[D] ζ) ψ → Q y = Ψ ζ := by
    intro y hy
    have h1 : MapClusterPt (Q y) (𝓝[D] ζ) (Q ∘ ψ) := hy.continuousAt_comp hQ.continuousAt
    have h2 : Tendsto (Q ∘ ψ) (𝓝[D] ζ) (𝓝 (Ψ ζ)) :=
      Tendsto.congr' (eventually_nhdsWithin_of_forall fun x hx => (h x hx).symm) hΨ
    have h3 : (𝓝 (Q y) ⊓ 𝓝 (Ψ ζ)).NeBot := ClusterPt.neBot (ClusterPt.mono h1 h2)
    exact eq_of_nhds_neBot h3
  have hev : ∀ W : Set Y, IsOpen W → Q ⁻¹' {Ψ ζ} ⊆ W → ∀ᶠ x in 𝓝[D] ζ, ψ x ∈ W := by
    intro W hW hsub
    by_contra hcon
    have : ∃ᶠ x in 𝓝[D] ζ, ψ x ∈ Wᶜ := by simpa [not_eventually] using hcon
    obtain ⟨y, hy, hy'⟩ := hW.isClosed_compl.isCompact.exists_mapClusterPt_of_frequently this
    exact hy (hsub (hcl y hy'))
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_mapClusterPt_of_frequently
    (Eventually.frequently (f := 𝓝[D] ζ) (p := fun x => ψ x ∈ univ) (by simp))
  refine ⟨y, tendsto_nhds.2 fun U hU hyU => ?_⟩
  -- separate `y` from the other points of the fibre
  have hF : (Q ⁻¹' {Ψ ζ} \ {y}).Finite := (hfin _).subset sdiff_subset
  obtain ⟨U₁, V₁, hU₁, hV₁, hyU₁, hFV, hdis⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := y)) hF.isCompact (by simp)
  have hW := hev ((U ∩ U₁) ∪ V₁) ((hU.inter hU₁).union hV₁) (by
    intro z hz
    by_cases hzy : z = y
    · subst hzy; exact Or.inl ⟨hyU, hyU₁ rfl⟩
    · exact Or.inr (hFV ⟨hz, hzy⟩))
  obtain ⟨W', hW', hsub, hD, hpre⟩ := hconn _ hW
  have himg := hpre.image ψ (hψ.mono hD)
  have hfreq := (mapClusterPt_iff_frequently.1 hy) (U ∩ U₁) ((hU.inter hU₁).mem_nhds ⟨hyU, hyU₁ rfl⟩)
  obtain ⟨x, hx1, hx2⟩ := (hfreq.and_eventually hW').exists
  have hfin' : ψ '' W' ⊆ U ∩ U₁ := IsPreconnected.subset_left_of_subset_union (hU.inter hU₁) hV₁
    (hdis.mono_left inter_subset_right) (by rintro _ ⟨x, hx, rfl⟩; exact hsub hx)
    ⟨ψ x, mem_image_of_mem ψ hx2, hx1⟩ himg
  exact mem_of_superset hW' fun x hx => (hfin' ⟨x, hx, rfl⟩).1

/-- **Lemma 2.3** (Boundary extension), first part: `ψ` extends continuously to the closure and the extension satisfies
`Q ∘ ψ = Ψ` there. -/
theorem boundary_extension (hψ : ContinuousOn ψ D) (hQ : Continuous Q) (hfin : ∀ z, (Q ⁻¹' {z}).Finite)
    (hconn : ∀ ζ ∈ closure D, ∀ W ∈ 𝓝[D] ζ, ∃ W' ∈ 𝓝[D] ζ, W' ⊆ W ∧ W' ⊆ D ∧ IsPreconnected W')
    (hΨ : ContinuousOn Ψ (closure D)) (h : ∀ x ∈ D, Q (ψ x) = Ψ x) :
    ∃ ψ' : X → Y, ContinuousOn ψ' (closure D) ∧ (∀ x ∈ D, ψ' x = ψ x) ∧ (∀ x ∈ closure D, Q (ψ' x) = Ψ x) := by
  have hlim : ∀ ζ ∈ closure D, ∃ y, Tendsto ψ (𝓝[D] ζ) (𝓝 y) := fun ζ hζ =>
    exists_limit hψ hQ hfin hζ (hconn ζ hζ) ((hΨ ζ hζ).mono subset_closure) h
  refine ⟨extendFrom D ψ, continuousOn_extendFrom subset_rfl hlim, extendFrom_extends hψ, fun ζ hζ => ?_⟩
  have hne : (𝓝[D] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ
  have h1 := (hQ.tendsto _).comp (tendsto_extendFrom (hlim ζ hζ))
  have h2 : Tendsto (Q ∘ ψ) (𝓝[D] ζ) (𝓝 (Ψ ζ)) :=
    Tendsto.congr' (eventually_nhdsWithin_of_forall fun x hx => (h x hx).symm) ((hΨ ζ hζ).mono subset_closure)
  exact tendsto_nhds_unique h1 h2

/-- **Lemma 2.3**, second part: if the extension `Ψ` of `Q ∘ ψ` is injective, the extension `ψ'` is a homeomorphism of
`closure D` onto `closure V`, where `V = ψ(D)`. (That `V` is a Jordan domain is the plane topology of the article.) -/
theorem boundary_extension_homeo (hD : IsCompact (closure D)) (hψ : ContinuousOn ψ D) (hQ : Continuous Q)
    (hfin : ∀ z, (Q ⁻¹' {z}).Finite)
    (hconn : ∀ ζ ∈ closure D, ∀ W ∈ 𝓝[D] ζ, ∃ W' ∈ 𝓝[D] ζ, W' ⊆ W ∧ W' ⊆ D ∧ IsPreconnected W')
    (hΨ : ContinuousOn Ψ (closure D)) (h : ∀ x ∈ D, Q (ψ x) = Ψ x) (hinj : InjOn Ψ (closure D)) :
    ∃ e : closure D ≃ₜ closure (ψ '' D), (∀ x : closure D, (x : X) ∈ D → (e x : Y) = ψ x) ∧
      (∀ x : closure D, Q (e x) = Ψ x) ∧ InjOn Q (closure (ψ '' D)) := by
  obtain ⟨ψ', hc, he, hq⟩ := boundary_extension hψ hQ hfin hconn hΨ h
  have hi : InjOn ψ' (closure D) := fun x hx y hy hxy => hinj hx hy (by rw [← hq x hx, ← hq y hy, hxy])
  have himg : ψ' '' closure D = closure (ψ '' D) := by
    have e : ψ '' D = ψ' '' D := image_congr fun x hx => (he x hx).symm
    apply subset_antisymm
    · rw [e]; exact hc.image_closure
    · rw [e]; exact closure_minimal (image_mono subset_closure) (hD.image_of_continuousOn hc).isClosed
  have : CompactSpace (closure D) := isCompact_iff_compactSpace.1 hD
  let f : closure D → closure (ψ '' D) := fun x => ⟨ψ' x, himg ▸ mem_image_of_mem ψ' x.2⟩
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy; exact Subtype.ext (hi x.2 y.2 (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      rw [← himg] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
  have hfc : Continuous f := Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hc) _
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc, fun x hx => he x hx, fun x => hq x x.2, ?_⟩
  rw [← himg]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [hq x hx, hq y hy] at hxy
  rw [hinj hx hy hxy]

end Gasket
