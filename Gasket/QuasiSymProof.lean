import Gasket.PolyQS
import Gasket.Scales
import Gasket.QuasiSymMetric
import Gasket.RigidityProof

/-!
# Theorem 8.7(c) without assuming the theorem of Eroğlu, Rohde and Solomyak

`quasiSym_ms` is the case of that theorem which the article needs: a homeomorphism of the Julia set of an MS map onto a polygasket which conjugates `R` to `q` is quasisymmetric.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial Metric
open OnePoint hiding some
open scoped NNReal

section
variable {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N)
include hN h4

/-- the polygasket and `q` form a self-similar system -/
theorem PN_cells {n : ℕ} {q : PN N → PN N} (hqc : Continuous q)
    (hq : ∀ (i : ZMod N) (z : PN N), (q ⟨fN (rP N) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod N) - 1) * i) * z) :
    Cells q (fun i : ZMod N => {x : PN N | (x : ℂ) ∈ fN (rP N) i '' PN N}) (rP N) {x : PN N | (x : ℂ) ∈ range (vx : ZMod N → ℂ) ∪ range (xN N)} := by
  have hatt := attractor_exists (N := N) (r0 hN) (r1 hN)
  have hr0 := (rN_facts hN).1
  have hqv : ∀ (i : ZMod N) (z : ℂ) (hz : z ∈ PN N) (x : PN N), (x : ℂ) = fN (rP N) i z → (q x : ℂ) = vx (((n : ZMod N) - 1) * i) * z := fun i z hz x hx => by
    rw [← hq i ⟨z, hz⟩]; congr 2; exact Subtype.ext hx
  refine ⟨hqc, hr0, r1 hN, fun i => ?_, fun x => ?_, ?_, fun i y => ?_, ?_, ?_, ?_⟩
  · exact (hatt.1.image (fN_cont _ i)).isClosed.preimage continuous_subtype_val
  · have h : (x : ℂ) ∈ ⋃ i : ZMod N, fN (rP N) i '' range (pgt (rP N) : (ℕ → ZMod N) → ℂ) := hatt.2.2 ▸ x.2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact ⟨i, hi⟩
  · rintro i x ⟨z, hz, hzx⟩ y ⟨w, hw, hwy⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, hqv i z hz x hzx.symm, hqv i w hw y hwy.symm, ← hzx, ← hwy, fN_dist (r0 hN), dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_vx, one_mul]
  · have hz := rot_mem_PN (-(((n : ZMod N) - 1) * i)) y.2
    refine ⟨⟨_, fN_mem hN i hz⟩, ⟨_, hz, rfl⟩, Subtype.ext ?_⟩
    rw [hqv i _ hz _ rfl, ← mul_assoc, mul_comm (vx _) (vx (-_)), vx_neg_mul, one_mul]
  · exact ((finite_range _).union (finite_range _)).preimage Subtype.val_injective.injOn
  · rintro x (⟨l, hl⟩ | ⟨l, hl⟩)
    · left
      refine ⟨((n : ZMod N) - 1) * l + l, ?_⟩
      rw [hqv l (vx l) (vx_mem hN l) x (by rw [fN_vx, hl]), vx_add]
    · left
      refine ⟨((n : ZMod N) - 1) * l + (l + (kN N : ZMod N)), ?_⟩
      rw [hqv l (vx (l + (kN N : ZMod N))) (vx_mem hN _) x hl.symm, vx_add]
  · intro i j x hij hi hj
    obtain ⟨l, hl⟩ := overlap_eq hN h4 hij hi hj
    exact Or.inr ⟨l, hl.symm⟩

/-- bounded turning with connected sets -/
theorem PN_turn : ∃ L > (0 : ℝ), ∀ y y' : PN N, ∃ S : Set (PN N), IsPreconnected S ∧ y ∈ S ∧ y' ∈ S ∧ ∀ s ∈ S, ∀ s' ∈ S, dist s s' ≤ L * dist y y' := by
  obtain ⟨L, hL⟩ := PN_boundedTurning hN h4
  refine ⟨max L 1, by positivity, fun y y' => ?_⟩
  obtain ⟨γ, hγ, hd⟩ := hL y y.2 y' y'.2
  refine ⟨range fun t => (⟨γ t, hγ t⟩ : PN N), isPreconnected_range (γ.continuous.subtype_mk _), ⟨0, Subtype.ext γ.source⟩, ⟨1, Subtype.ext γ.target⟩, ?_⟩
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact (hd s t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

end

/-- **The theorem of Eroğlu, Rohde and Solomyak for MS maps and polygaskets** -/
theorem quasiSym_ms {lam : ℂ} {n m : ℕ} [NeZero (n + m)] (hlam : lam ≠ 0) (hMS : IsMS lam n m) (hN : 3 ≤ n + m) (h4 : ¬ 4 ∣ n + m)
    (hn2 : 2 ≤ n) (hm : 1 ≤ m) {q : PN (n + m) → PN (n + m)} (hqc : Continuous q)
    (hq : ∀ (i : ZMod (n + m)) (z : PN (n + m)), (q ⟨fN (rP (n + m)) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod (n + m)) - 1) * i) * z)
    (h : JC lam n m ≃ₜ PN (n + m))
    (hh : ∀ x y : JC lam n m, ((y : ℂ) : Sph) = Rhat lam n m ((x : ℂ) : Sph) → h y = q (h x)) : QuasiSym h := by
  have D := pcf_ms hlam hn2 hm hMS
  have hrat := ratMap_eq (lam := lam) hlam (by omega : 1 ≤ n) hm
  have hJ : JJ (X ^ (n + m) + C lam) (X ^ m) = JC lam n m := by unfold JJ JC ratBasin Julia basin; rw [hrat]
  have hinv : ∀ x, ratMap (X ^ (n + m) + C lam) (X ^ m) x ∈ frontier (ratBasin (X ^ (n + m) + C lam) (X ^ m)) ↔ x ∈ frontier (ratBasin (X ^ (n + m) + C lam) (X ^ m)) := by
    unfold ratBasin; rw [hrat]; exact fun x => R_mem_Julia hlam hn2 hm x
  have hcY : CompactSpace (PN (n + m)) := isCompact_iff_compactSpace.1 (attractor_exists (N := n + m) (r0 hN) (r1 hN)).1
  have hcX : CompactSpace (JC lam n m) := h.symm.compactSpace
  obtain ⟨L, hL, hturn⟩ := PN_turn hN h4
  have hxJ : ∀ x : JC lam n m, (x : ℂ) ∈ JJ (X ^ (n + m) + C lam) (X ^ m) := fun x => hJ.ge x.2
  set It' := It (X ^ (n + m) + C lam) (X ^ m) with hIt
  have hmem : ∀ x : JC lam n m, ∀ k, It' k x ∈ JC lam n m := fun x k => hJ.le (It_mem D hinv (hxJ x) k)
  let f : JC lam n m → JC lam n m := fun x => ⟨It' 1 x, hmem x 1⟩
  have hfk : ∀ k (x : JC lam n m), (f^[k] x : ℂ) = It' k x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      change It' 1 (f^[k] x : ℂ) = _
      rw [ih]; exact It_succ D hinv (hxJ x) k
  have hloc : ∀ η > 0, ∃ σ > 0, ∀ x ∈ JC lam n m, ∀ y ∈ JC lam n m, dist x y < σ → ∃ E ⊆ JC lam n m, IsPreconnected E ∧ y ∈ E ∧ x ∈ E ∧ E ⊆ ball y η := by
    intro η hη
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous h.symm.continuous) η hη
    obtain ⟨σ, hσ, h2⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous h.continuous) (δ / L) (by positivity)
    refine ⟨σ, hσ, fun x hx y hy hxy => ?_⟩
    obtain ⟨S, hS, hyS, hxS, hd⟩ := hturn (h ⟨y, hy⟩) (h ⟨x, hx⟩)
    have h3 := h2 (a := ⟨y, hy⟩) (b := ⟨x, hx⟩) (by rw [dist_comm]; exact hxy)
    rw [lt_div_iff₀' hL] at h3
    refine ⟨(fun s => (h.symm s : ℂ)) '' S, ?_, hS.image _ (continuous_subtype_val.comp h.symm.continuous).continuousOn, ⟨_, hyS, by simp⟩, ⟨_, hxS, by simp⟩, ?_⟩
    · rintro _ ⟨s, -, rfl⟩; exact (h.symm s).2
    · rintro _ ⟨s, hs, rfl⟩
      have h4 := h1 ((hd s hs _ hyS).trans_lt h3)
      rw [h.symm_apply_apply] at h4
      exact h4
  refine quasisym_of_scales (PN_cells hN h4 hqc hq) hL hturn (f := f) h (fun x => hh _ _ ?_) fun ε' hε' => ?_
  · change ((It' 1 x : ℂ) : Sph) = _
    rw [← hrat, hIt, ← coe_It D hinv (hxJ x)]; rfl
  rw [← hJ] at hloc
  obtain ⟨r, h0, ⟨C₀, hC₀, ε₁, hε₁, h1⟩, ⟨c, hc, h2⟩, ⟨l, hl, h3⟩, ⟨k₀, h5⟩, r₀, hr₀, h6⟩ := D.scales hinv hloc hε'
  rw [hJ] at h0 h1 h2 h3 h5 h6
  refine ⟨fun x => r x, fun x => h0 x x.2, ⟨C₀, hC₀, ε₁, hε₁, fun k S hS x hx hSd b hb => ?_⟩, ⟨c, hc, fun k x a hxa => ?_⟩, ⟨l, hl, fun x => h3 x x.2⟩, ⟨k₀, fun x => h5 x x.2⟩, r₀, hr₀, fun x => h6 x x.2⟩
  · refine h1 k (Subtype.val '' S) (by rintro _ ⟨s, -, rfl⟩; exact s.2) (hS.image _ continuous_subtype_val.continuousOn) x (mem_image_of_mem _ hx) ?_ b (mem_image_of_mem _ hb)
    rintro _ ⟨y, hy, rfl⟩
    have := hSd y hy
    rwa [Subtype.dist_eq, hfk, hfk] at this
  · obtain ⟨S, hSJ, hS, hxS, haS, hd⟩ := h2 k x x.2 a a.2 hxa
    refine ⟨Subtype.val ⁻¹' S, ?_, hxS, haS, fun y hy y' hy' => ?_⟩
    · exact IsInducing.subtypeVal.isPreconnected_image.1 (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hSJ])
    · rw [Subtype.dist_eq, hfk, hfk]; exact hd _ hy _ hy'

/-- `ERSMS` holds -/
theorem ersMS : ERSMS := fun hlam hMS hN h4 hn2 hm _ hqc hq h hh => quasiSym_ms hlam hMS hN h4 hn2 hm hqc hq h hh

end Gasket
