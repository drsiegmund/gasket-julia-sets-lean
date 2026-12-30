import Gasket.TheoremC
import Gasket.Criterion

/-!
# The foundations in blocks: Lemmas 2.1, 2.3, 2.4, 2.7, 5.1, 8.1 and Proposition 5.6

`f(z) = 1/φ⁻¹(1/z)` and `X(v) = χ⁻¹(1/v)` are the inverse coordinates of `B` and `T`, written on the unit disc.
`lemma_2_1_block2` is Block 2 in the proof of Lemma 2.1, and so on.
-/

namespace Gasket.BlocksBase

open Gasket Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

section
variable (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include hlam hn hm

/-- **Lemma 2.1, Block 1** (The coordinate of B): no free critical value lies in `B`. Then `B` is simply connected and does not contain `0`; the coordinate exists, is unique, and commutes
with the rotation. -/
theorem lemma_2_1_block1 (hB : Boettcher) (hcv : NoCV lam n m) : SimplyConnectedSpace (Bas lam n m) ∧ ((0 : ℂ) : Sph) ∉ Bas lam n m ∧
    ∃ f, OpenCoord lam n m f ∧ (∀ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) → InjOn g (Metric.ball 0 1) → g 0 = 0 →
        Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 1) → (fun z => rcp (g z)) '' Metric.ball 0 1 = Bas lam n m → EqOn g f (Metric.ball 0 1)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f ((omega (n + m))⁻¹ * z) = (omega (n + m))⁻¹ * f z := by
  obtain ⟨h1, h2, -, -, -, -, -, f, X, F, h3, h4, -⟩ := lemma_2_1 hlam hn hm hB hcv
  exact ⟨h1, h2, f, F, h3, h4⟩

/-- **Lemma 2.1, Block 2** (The preimage of B): `B` and `T` are disjoint and together the preimage of `B`; `R : T → B` is proper, every point of `B` except `∞` has exactly `m`
preimages in `T`, and `T` contains no free critical point. -/
theorem lemma_2_1_block2 (hB : Boettcher) (hcv : NoCV lam n m) : Trap lam n m ∩ Bas lam n m = ∅ ∧ Rhat lam n m ⁻¹' Bas lam n m = Bas lam n m ∪ Trap lam n m ∧
    (∀ K ⊆ Bas lam n m, IsCompact K → IsCompact (Trap lam n m ∩ Rhat lam n m ⁻¹' K)) ∧
    (∀ y ∈ Bas lam n m, y ≠ ∞ → {x ∈ Trap lam n m | Rhat lam n m x = y}.ncard = m) ∧ ∀ c ∈ Crit lam n m, (c : Sph) ∉ Trap lam n m := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, -⟩ := lemma_2_1 hlam hn hm hB hcv
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Lemma 2.1, Block 3** (The coordinate of T): to the coordinate of `B` there is a coordinate of `T`, a holomorphic `m`-th root; it turns the other way. -/
theorem lemma_2_1_block3 (hcv : NoCV lam n m) {f : ℂ → ℂ} (F : OpenCoord lam n m f) : ∃ X : ℂ → ℂ, DifferentiableOn ℂ X (Metric.ball 0 1) ∧ InjOn X (Metric.ball 0 1) ∧ X 0 = 0 ∧
    (fun v => (X v : Sph)) '' Metric.ball 0 1 = Trap lam n m ∧ (∀ v ∈ Metric.ball (0 : ℂ) 1, Rhat lam n m (X v) = rcp (f (v ^ m))) ∧
    ∀ v ∈ Metric.ball (0 : ℂ) 1, X (omega (n + m) * v) = omega (n + m) * X v := by
  obtain ⟨X, C⟩ := F.exists_chi hlam hn hm hcv
  exact ⟨X, C.hol, C.inj, C.zero, C.img, C.conj, C.rot⟩

end

/-- **Boundary extension, continuity** (Lemma 2.3, first part): `ψ` maps the disc homeomorphically onto an open set, `Q` is continuous with finite fibres. If `Q ∘ ψ` extends continuously to the closed
disc, so does `ψ`. -/
theorem boundary_extension {ψ : ℂ → Sph} {V : Set Sph} {Q : Sph → Sph} {Ψ : ℂ → Sph} (hψ : ContinuousOn ψ (Metric.ball 0 1)) (hi : InjOn ψ (Metric.ball 0 1))
    (ho : ∀ s ⊆ Metric.ball (0 : ℂ) 1, IsOpen s → IsOpen (ψ '' s)) (himg : ψ '' Metric.ball 0 1 = V)
    (hQ : Continuous Q) (hfin : ∀ y, (Q ⁻¹' {y}).Finite) (hΨ : ContinuousOn Ψ (Metric.closedBall 0 1)) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q (ψ z) = Ψ z) :
    ∃ ψ' : ℂ → Sph, ContinuousOn ψ' (Metric.closedBall 0 1) ∧ EqOn ψ' ψ (Metric.ball 0 1) ∧
      ψ' '' Metric.closedBall 0 1 = closure V ∧ ψ' '' Metric.sphere 0 1 = frontier V := by
  obtain ⟨ψ', h1, h2, -, h4, h5, -⟩ := lemma_2_3 hψ hi ho himg hQ hfin hΨ h
  exact ⟨ψ', h1, h2, h4, h5⟩

/-- **Boundary extension, the injective case** (Lemma 2.3, second part): if the extension of `Q ∘ ψ` is injective, then `ψ` extends to a homeomorphism onto `V̄`, `V` is a Jordan domain, and `Q` is a
homeomorphism of `V̄` onto its image. -/
theorem boundary_extension_inj {ψ : ℂ → Sph} {V : Set Sph} {Q : Sph → Sph} {Ψ : ℂ → Sph} (hψ : ContinuousOn ψ (Metric.ball 0 1)) (hi : InjOn ψ (Metric.ball 0 1))
    (ho : ∀ s ⊆ Metric.ball (0 : ℂ) 1, IsOpen s → IsOpen (ψ '' s)) (himg : ψ '' Metric.ball 0 1 = V)
    (hQ : Continuous Q) (hfin : ∀ y, (Q ⁻¹' {y}).Finite) (hΨ : ContinuousOn Ψ (Metric.closedBall 0 1)) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q (ψ z) = Ψ z)
    (hinj : InjOn Ψ (Metric.closedBall 0 1)) :
    ∃ ψ' : ℂ → Sph, EqOn ψ' ψ (Metric.ball 0 1) ∧ (∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure V, ∀ z, (e z : Sph) = ψ' z) ∧ JordanDomain V ∧
        ∃ q : closure V ≃ₜ Q '' closure V, ∀ x, (q x : Sph) = Q x := by
  obtain ⟨ψ', -, h2, -, -, -, h6⟩ := lemma_2_3 hψ hi ho himg hQ hfin hΨ h
  obtain ⟨-, h7, h8, h9⟩ := h6 hinj
  exact ⟨ψ', h2, h7, h8, h9⟩

section
variable (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include hlam hn hm

/-- **The curves γ and δ** (Lemma 2.4): if moreover `β` is locally connected, then there are the parametrisations `γ`, `δ` of `β`, `τ`, with their four equations. -/
theorem ray_curves (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hcv : NoCV lam n m) (hL : LocallyConnectedSpace (frontier (Bas lam n m))) :
    ∃ γ δ : UnitAddCircle → ℂ, Continuous γ ∧ Continuous δ ∧ range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m) ∧
      range (fun t => (δ t : Sph)) = frontier (Trap lam n m) ∧ (∀ θ, R lam n m (γ θ) = γ (n • θ)) ∧ (∀ t, R lam n m (δ t) = γ (m • t)) ∧
      (∀ θ, γ (θ + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) * γ θ) ∧
      ∀ t, δ (t - ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = omega (n + m) * δ t := by
  obtain ⟨f, X, Φ, Ψ, W⟩ := lemma_2_4 hlam hn hm hB hC hcv hL
  have r := W.rayData hlam hn hm hS
  exact ⟨_, _, r.cont_γ, r.cont_δ, W.D.range_gam hlam hn hm, W.range_del hlam hn hm, r.R_γ, r.R_δ, r.rot_γ, r.rot_δ⟩

/-- **Lemma 2.7, Block 1** (The Fatou set is the basin of ∞): the Fatou set of an MS map is the basin of `∞`. -/
theorem lemma_2_7_block1 (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (h : IsMS lam n m) : (Julia lam n m)ᶜ = basin lam n m :=
  (lemma_2_7 hlam hn hm hB hS hM hNI h).2.1.symm

/-- **Lemma 2.7, Block 2** (Local connectivity): for an MS map `J` is connected and locally connected, and (G) holds. -/
theorem lemma_2_7_block2 (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (h : IsMS lam n m) :
    IsPreconnected (Julia lam n m) ∧ LocallyConnectedSpace (Julia lam n m) ∧ HypG lam n m :=
  let ⟨h1, _, h3, h4⟩ := lemma_2_7 hlam hn hm hB hS hM hNI h
  ⟨h3, h4, h1⟩

/-- **Lemma 5.1, Block 1** (The Fatou set is the basin of ∞): under (G) the Fatou set is the basin of `∞`. -/
theorem lemma_5_1_block1 (hSu : SullivanG) (h : HypG lam n m) : (Julia lam n m)ᶜ = basin lam n m :=
  (fatou_G hSu hlam hn hm h).symm

/-- **Lemma 5.1, Blocks 2 and 3** (One component for each word; Two formulas for `J`). There are sets `S w` (the cells) and `U w` for the words `w`, with `S ∅ = Ω̄`, `U ∅ = T`. Block 2: the Fatou components
are `B` and the `U w`, all different, all Jordan domains, and `R^{|w|}(U_w) = T`. Block 3: formula (5.1), and `J` is connected. -/
theorem lemma_5_1_block2_3 [NeZero (n + m)] (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hSu : SullivanG) (h : HypG lam n m) :
    ∃ S U : List (ZMod (n + m)) → Set Sph, S [] = closure (closure (Bas lam n m))ᶜ ∧ U [] = Trap lam n m ∧
      ((∀ V, V ∈ Comps (Julia lam n m) ↔ ∃ E, V = fam (Bas lam n m) U E) ∧ Injective (fam (Bas lam n m) U) ∧
        (∀ E, IsJordanDomain (fam (Bas lam n m) U E)) ∧ ∀ w, (Rhat lam n m)^[w.length] '' U w = Trap lam n m) ∧
      Julia lam n m = S [] \ ⋃ w, U w ∧ Julia lam n m = ⋂ k, ⋃ w ∈ {w : List (ZMod (n + m)) | w.length = k}, S w ∧ IsConnected (Julia lam n m) := by
  obtain ⟨⟨S, U, C⟩, E⟩ := theoremC_full_G hB hC hS hSu hlam hn hm h
  exact ⟨S, U, C.root, C.trap, ⟨C.fatou, C.fatou_inj, C.jordan, C.depth⟩, C.julia, C.nested, E.connected⟩

/-- **The cells shrink** (Proposition 5.6): for an MS map the cells `S̄_w` become small, uniformly in `|w|`: they lie in discs of radius `ε`. -/
theorem cells_small [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀) (D : DiscCoord lam n m Φ)
    (hM : Mane) (hNI : NoIndifferent) (h : IsMS lam n m) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ w : List (ZMod (n + m)), k₀ ≤ w.length → ∃ p : ℂ, ∀ x ∈ cell lam n m b w, ‖low x - p‖ ≤ ε := by
  choose U hU hUV using fun θ => mane_pt hlam hn hm h.crit hM hNI h.fin (D.range_gam hlam hn hm ▸ ⟨θ, rfl⟩ : (gam Φ θ : Sph) ∈ frontier (Bas lam n m))
  obtain ⟨k, hk⟩ := T.small_pieces D hlam hn hm h.crit hU hUV hε
  refine ⟨k, fun w hw => ?_⟩
  obtain ⟨p, hp⟩ := hk (w.take k) (by simp [hw])
  refine ⟨p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← List.take_append_drop k w, BrS_append]
  exact (hp _ (BrS_off T.toBranches hlam hn hm _ hx)).trans (by linarith)

/-- **A criterion for MS maps** (Lemma 8.1): the orbit of the free critical point `c` ends in a repelling cycle. (a) All free critical points are strictly preperiodic and lie in `J`; no free
critical value lies in `B`, and `β` is locally connected. (b) `R` is an MS map if and only if `c ∈ β`, and this is so if and only if `R(c) ∈ β`. -/
theorem criterion (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hS : Schoenflies) {c : ℂ} (hc : c ∈ Crit lam n m)
    {p q : ℕ} {z : ℂ} (hp : (Rhat lam n m)^[p] (c : Sph) = (z : Sph)) (hq : 1 ≤ q) (hper : (Rhat lam n m)^[q] (z : Sph) = (z : Sph))
    (hrep : 1 < ‖multiplier (Rhat lam n m) q z‖) :
    ((∀ c' ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c' : Sph)).Finite ∧ (∀ k, 1 ≤ k → (Rhat lam n m)^[k] (c' : Sph) ≠ (c' : Sph)) ∧
      (c' : Sph) ∈ Julia lam n m) ∧ NoCV lam n m ∧ LocallyConnectedSpace (frontier (Bas lam n m))) ∧
    (IsMS lam n m ↔ (c : Sph) ∈ frontier (Bas lam n m)) ∧ ((c : Sph) ∈ frontier (Bas lam n m) ↔ (R lam n m c : Sph) ∈ frontier (Bas lam n m)) :=
  let ⟨h1, h2, h3, h4, h5⟩ := lemma_8_1 hB hM hNI hS hlam hn hm hc hp hq hper hrep
  ⟨⟨h1, h2, h3⟩, h4, h5⟩

end

end Gasket.BlocksBase
