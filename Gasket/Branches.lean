import Gasket.Gamma
import Gasket.Contact
import Gasket.BoundaryExt
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.ZMod.Basic

/-!
# The inverse branches of `R` on the complement of `B` (Proposition 4.2(b))

The complement of `B̄` is simply connected and contains no critical value, so `R` has `N` branches there (Mathlib: lifting through a
covering map). They extend to the boundary by Lemma 2.3. At every point `y` of the closed disc `ℂ ∖ B` the polynomial whose roots
are the preimages of `y` is `∏ (X - b_j(y))`; this replaces all counting of preimages.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-- the complement of `B`, in `ℂ` -/
def KC (lam : ℂ) (n m : ℕ) : Set ℂ := {y | (y : Sph) ∉ Bas lam n m}

/-- `N` branches of `R⁻¹` on the complement of `B` -/
structure Branches (lam : ℂ) (n m : ℕ) (b : ZMod (n + m) → ℂ → ℂ) [NeZero (n + m)] : Prop where
  cont : ∀ j, ContinuousOn (b j) (KC lam n m)
  ne : ∀ j, ∀ y ∈ KC lam n m, b j y ≠ 0
  R_b : ∀ j, ∀ y ∈ KC lam n m, R lam n m (b j y) = y
  rot : ∀ j, ∀ y ∈ KC lam n m, b (j + 1) (omega (n + m) ^ n * y) = omega (n + m) * b j y
  fact : ∀ y ∈ KC lam n m, P lam n m y = ∏ j, (X - C (b j y))

theorem Rhat_fibre_finite (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) (y : Sph) : (Rhat lam n m ⁻¹' {y}).Finite := by
  classical
  induction y using OnePoint.rec with
  | infty => exact (Set.toFinite {∞, ((0 : ℂ) : Sph)}).subset fun x hx => Rhat_eq_infty hx
  | coe y =>
    refine (((P lam n m y).roots.toFinset.finite_toSet).image ((↑) : ℂ → Sph)).subset fun x hx => ?_
    have hx' : Rhat lam n m x = (y : Sph) := hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx'.symm (coe_ne_infty y)
    | coe z =>
      by_cases hz : z = 0
      · rw [hz, Rhat_zero] at hx'; exact absurd hx'.symm (coe_ne_infty y)
      · rw [Rhat_coe hz] at hx'
        exact ⟨z, by rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (monic_P hn y).ne_zero]
                     exact (root_iff hlam hn hm).2 ⟨hz, coe_injective hx'⟩, rfl⟩

/-- `R` is injective near a point which is not critical. -/
theorem locally_injective (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) (hc : z ∉ Crit lam n m) :
    ∃ U : Set Sph, IsOpen U ∧ (z : Sph) ∈ U ∧ InjOn (Rhat lam n m) U := by
  have hd : DifferentiableOn ℂ (R lam n m) {z | z ≠ 0} := fun w hw => (hasDerivAt_R hw).differentiableAt.differentiableWithinAt
  have ha : AnalyticAt ℂ (R lam n m) z := hd.analyticAt (isOpen_ne.mem_nhds hz)
  have hs := ha.hasStrictDerivAt
  have hne : deriv (R lam n m) z ≠ 0 := fun h => hc ((deriv_eq_zero_iff hn hz).1 h)
  have hs' : HasStrictFDerivAt (R lam n m) _ z := hs.hasStrictFDerivAt_equiv hne
  let e := HasStrictFDerivAt.toOpenPartialHomeomorph (R lam n m) hs'
  have hze : z ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hs'
  refine ⟨(↑) '' (e.source ∩ {z | z ≠ 0}), isOpen_image_coe.2 (e.open_source.inter isOpen_ne), ⟨z, ⟨hze, hz⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩ _ ⟨y, ⟨hy, hy0⟩, rfl⟩ h
  rw [Rhat_coe hx0, Rhat_coe hy0] at h
  rw [e.injOn hx hy (coe_injective h)]

theorem isCoveringMapOn_Rhat (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {s : Set Sph} (hs : ∞ ∉ s)
    (hc : ∀ c ∈ Crit lam n m, (R lam n m c : Sph) ∉ s) : IsCoveringMapOn (Rhat lam n m) s := by
  refine IsCoveringMapOn.of_isLocalHomeomorphOn (Rhat_continuous hlam hn hm) fun x hx => ?_
  have hx' : Rhat lam n m x ∈ s := hx
  induction x using OnePoint.rec with
  | infty => exact absurd hx' hs
  | coe z =>
    have hz : z ≠ 0 := by rintro rfl; rw [Rhat_zero] at hx'; exact hs hx'
    obtain ⟨U, hU, hzU, hi⟩ := locally_injective (lam := lam) (m := m) hn hz fun h => hc z h (Rhat_coe hz ▸ hx')
    exact ⟨OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv _ U) (Rhat_continuous hlam hn hm).continuousOn
      (Rhat_isOpenMap hlam hn hm) hU, hzU, rfl⟩

theorem ball_conn (ζ : ℂ) : ∀ W ∈ 𝓝[Metric.ball (0 : ℂ) 1] ζ, ∃ W' ∈ 𝓝[Metric.ball (0 : ℂ) 1] ζ, W' ⊆ W ∧
    W' ⊆ Metric.ball 0 1 ∧ IsPreconnected W' := by
  intro W hW
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 hW
  exact ⟨Metric.ball ζ ε ∩ Metric.ball 0 1, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)) self_mem_nhdsWithin, h,
    inter_subset_right, ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected⟩

instance ball_contractible : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
  (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

instance ball_lpc : LocallyPathConnectedSpace (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.locallyPathConnectedSpace

/-- Two lifts of `κ` over the disc which agree at one point agree. -/
theorem lift_unique (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {κ : ℂ → ℂ} (hκ : ContinuousOn κ (Metric.ball 0 1))
    (hc : ∀ c ∈ Crit lam n m, R lam n m c ∉ κ '' Metric.ball 0 1) {L L' : ℂ → ℂ} (hL : ContinuousOn L (Metric.ball 0 1))
    (hL' : ContinuousOn L' (Metric.ball 0 1)) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, L z ≠ 0 ∧ R lam n m (L z) = κ z)
    (h' : ∀ z ∈ Metric.ball (0 : ℂ) 1, L' z ≠ 0 ∧ R lam n m (L' z) = κ z) {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (haa : L a = L' a) : EqOn L L' (Metric.ball 0 1) := by
  have cov : IsCoveringMapOn (Rhat lam n m) ((↑) '' (κ '' Metric.ball 0 1)) :=
    isCoveringMapOn_Rhat hlam hn hm infty_notMem_image_coe fun c hcr h => hc c hcr (coe_injective.mem_set_image.1 h)
  let up : ∀ {f : ℂ → ℂ}, ContinuousOn f (Metric.ball 0 1) → C(Metric.ball (0 : ℂ) 1, Sph) := fun {f} hf =>
    ⟨fun z => (f z : Sph), continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 hf)⟩
  obtain ⟨F, -, hF⟩ := cov.existsUnique_continuousMap_lifts (up hκ) (a₀ := ⟨a, ha⟩) (e₀ := (L a : Sph))
    (by rw [Rhat_coe (h a ha).1, (h a ha).2]; rfl) fun z => ⟨_, ⟨z, z.2, rfl⟩, rfl⟩
  have e1 := hF (up hL) ⟨rfl, funext fun z => by
    change Rhat lam n m (L z : Sph) = (κ z : Sph); rw [Rhat_coe (h z z.2).1, (h z z.2).2]⟩
  have e2 := hF (up hL') ⟨congrArg _ haa.symm, funext fun z => by
    change Rhat lam n m (L' z : Sph) = (κ z : Sph); rw [Rhat_coe (h' z z.2).1, (h' z z.2).2]⟩
  intro z hz
  exact coe_injective (congrArg (fun G : C(Metric.ball (0 : ℂ) 1, Sph) => G ⟨z, hz⟩) (e1.trans e2.symm))

/-- Existence of a lift, with its extension to the closed disc. -/
theorem lift_exists (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {κ : ℂ → ℂ} (hκ : ContinuousOn κ (Metric.closedBall 0 1))
    (hc : ∀ c ∈ Crit lam n m, R lam n m c ∉ κ '' Metric.ball 0 1) {a e : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (he0 : e ≠ 0)
    (he : R lam n m e = κ a) : ∃ L : ℂ → ℂ, ContinuousOn L (Metric.closedBall 0 1) ∧ L a = e ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, L z ≠ 0 ∧ R lam n m (L z) = κ z := by
  classical
  have cov : IsCoveringMapOn (Rhat lam n m) ((↑) '' (κ '' Metric.ball 0 1)) :=
    isCoveringMapOn_Rhat hlam hn hm infty_notMem_image_coe fun c hcr h => hc c hcr (coe_injective.mem_set_image.1 h)
  let k : C(Metric.ball (0 : ℂ) 1, Sph) := ⟨fun z => (κ z : Sph),
    continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 (hκ.mono Metric.ball_subset_closedBall))⟩
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := cov.existsUnique_continuousMap_lifts k (a₀ := ⟨a, ha⟩) (e₀ := (e : Sph))
    (by rw [Rhat_coe he0, he]; rfl) fun z => ⟨_, ⟨z, z.2, rfl⟩, rfl⟩
  let ψ : ℂ → Sph := fun z => if h : z ∈ Metric.ball (0 : ℂ) 1 then F ⟨z, h⟩ else ∞
  have hψ : ∀ z (h : z ∈ Metric.ball (0 : ℂ) 1), ψ z = F ⟨z, h⟩ := fun z h => dif_pos h
  have hψc : ContinuousOn ψ (Metric.ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun z => (hψ z z.2).symm
  obtain ⟨ψ', h1, h2, h3⟩ := boundary_extension (Q := Rhat lam n m) (Ψ := fun z => (κ z : Sph)) hψc
    (Rhat_continuous hlam hn hm) (Rhat_fibre_finite hlam hn hm) (fun ζ _ => ball_conn ζ)
    (by rw [closure_ball _ one_ne_zero]; exact continuous_coe.comp_continuousOn hκ)
    (fun z hz => by rw [hψ z hz]; exact congrFun hF2 ⟨z, hz⟩)
  rw [closure_ball _ one_ne_zero] at h1 h3
  have h4 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ψ' z ≠ ∞ := fun z hz h => by
    have := h3 z hz; rw [h, Rhat_infty] at this; exact coe_ne_infty _ this.symm
  refine ⟨fun z => low (ψ' z), low_continuousOn h1 h4, ?_, fun z hz => ?_⟩
  · change low (ψ' a) = e
    rw [h2 a ha, hψ a ha, hF1, low_coe]
  · have h5 := h3 z hz
    rw [← coe_low (h4 z hz)] at h5
    have h6 : low (ψ' z) ≠ 0 := fun h => by rw [h, Rhat_zero] at h5; exact coe_ne_infty _ h5.symm
    rw [Rhat_coe h6] at h5
    exact ⟨h6, coe_injective h5⟩

/-- `N` different roots give the factorisation of `P_y`. -/
theorem factor_of_injective [NeZero (n + m)] (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {y : ℂ} {r : ZMod (n + m) → ℂ}
    (hi : Injective r) (hr : ∀ j, r j ≠ 0 ∧ R lam n m (r j) = y) : P lam n m y = ∏ j, (X - C (r j)) := by
  have hmon := monic_P (lam := lam) (m := m) hn y
  have hs : (P lam n m y).Splits := IsAlgClosed.splits _
  have h1 : (Finset.univ.val.map r) ≤ (P lam n m y).roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hi)]
    intro z hz
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hz
    rw [mem_roots hmon.ne_zero]; exact (root_iff hlam hn hm).2 (hr j)
  have h2 : (Finset.univ.val.map r) = (P lam n m y).roots := by
    refine Multiset.eq_of_le_of_card_le h1 ?_
    rw [← hs.natDegree_eq_card_roots, natDegree_P hn, Multiset.card_map]
    change n + m ≤ Fintype.card (ZMod (n + m))
    rw [ZMod.card]
  calc P lam n m y = ((P lam n m y).roots.map (X - C ·)).prod := hs.eq_prod_roots_of_monic hmon
    _ = _ := by rw [← h2, Multiset.map_map]; rfl

theorem omega_val_add_one {N : ℕ} [NeZero N] (hN : 1 < N) (j : ZMod N) : omega N ^ (j + 1).val = omega N * omega N ^ j.val := by
  have : Fact (1 < N) := ⟨hN⟩
  rw [ZMod.val_add, ZMod.val_one, ← pow_succ', pow_eq_pow_mod (j.val + 1) (omega_pow_self (NeZero.ne N))]

namespace DiscCoord

variable {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include D

theorem rot_Bas {u : ℂ} (hN : n + m ≠ 0) (hu : u ^ (n + m) = 1) {x : Sph} (hx : x ∈ Bas lam n m) : Gasket.rot u x ∈ Bas lam n m := by
  have : NeZero (n + m) := ⟨hN⟩
  obtain ⟨k, -, rfl⟩ := (omega_prim hN).eq_pow_of_pow_eq_one hu
  have h1 : ∀ x ∈ Bas lam n m, Gasket.rot (omega (n + m)) x ∈ Bas lam n m := by
    intro x hx
    rw [← D.img] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [← D.rot z (Metric.ball_subset_closedBall hz)]
    have : ‖omega (n + m)‖ = 1 := (omega_prim hN).norm'_eq_one hN
    exact D.mem_Bas (by rw [norm_mul, norm_inv, this, inv_one, one_mul]; exact mem_b.1 hz)
  clear hu
  induction k with
  | zero =>
    have : Gasket.rot ((omega (n + m)) ^ 0) x = x := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z => rw [rot_coe, pow_zero, one_mul]
    rwa [this]
  | succ k ih =>
    have : Gasket.rot ((omega (n + m)) ^ (k + 1)) x = Gasket.rot (omega (n + m)) (Gasket.rot ((omega (n + m)) ^ k) x) := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z => rw [rot_coe, rot_coe, rot_coe, pow_succ', mul_assoc]
    rw [this]; exact h1 _ ih

theorem KC_rot {u : ℂ} (hN : n + m ≠ 0) (hu : u ^ (n + m) = 1) {y : ℂ} (hy : y ∈ KC lam n m) : u * y ∈ KC lam n m := by
  intro h
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hN] at hu; exact zero_ne_one hu
  have := D.rot_Bas hN (u := u⁻¹) (by rw [inv_pow, hu, inv_one]) h
  rw [rot_coe, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at this
  exact hy this

theorem zero_mem_KC (hn : 2 ≤ n) : (0 : ℂ) ∈ KC lam n m := by
  intro h
  rw [← D.img] at h
  obtain ⟨z, hz, h⟩ := h
  have h1 := D.conj z (Metric.ball_subset_closedBall hz)
  rw [h, Rhat_zero, ← D.zero] at h1
  have hz' := mem_b.1 hz
  have h2 := D.inj (mem_b.2 (by simp)) (mem_b.2 (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz' (by omega))) h1
  have h3 : z = 0 := pow_eq_zero_iff (by omega) |>.1 h2.symm
  rw [h3, D.zero] at h; exact coe_ne_infty _ h.symm

include hlam hn hm

/-- **Proposition 4.2(b)**, from the disc coordinate and the Schoenflies theorem. -/
theorem exists_branches [NeZero (n + m)] (hS : Schoenflies) (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) :
    ∃ b, Branches lam n m b := by
  have hn1 : 1 ≤ n := by omega
  have hN : n + m ≠ 0 := by omega
  obtain ⟨κ, hκ, hκi, hκim, hκb, k', hk', hk'm, hκk, hkκ⟩ := D.disc_param hlam hn hm hS
  have hfr : ∀ z, ‖z‖ = 1 → (κ z : Sph) ∈ frontier (Bas lam n m) := by
    intro z hz
    obtain ⟨θ, rfl⟩ := ee_surj hz
    rw [hκb, ← D.range_gam hlam hn hm]; exact ⟨θ, rfl⟩
  have hint : ∀ z ∈ Metric.ball (0 : ℂ) 1, (κ z : Sph) ∉ frontier (Bas lam n m) := by
    intro z hz h
    rw [← D.range_gam hlam hn hm] at h
    obtain ⟨θ, h⟩ := h
    have h1 : κ (ee θ) = κ z := by rw [hκb]; exact coe_injective h
    have h2 := hκi (mem_cb.2 (ee_norm θ).le) (Metric.ball_subset_closedBall hz) h1
    rw [← h2, mem_b, ee_norm] at hz; exact lt_irrefl _ hz
  have hc : ∀ c ∈ Crit lam n m, R lam n m c ∉ κ '' Metric.ball 0 1 := by
    rintro c hc ⟨z, hz, h⟩
    refine hint z hz ?_
    rw [h, ← Rhat_coe (crit_ne_zero hlam hn1 hm hc)]
    exact (preimage_frontier_Bas hlam hn hm _).2 (Or.inl (hG c hc))
  have hKC : ∀ y, y ∈ KC lam n m → k' y ∈ Metric.closedBall (0 : ℂ) 1 ∧ κ (k' y) = y := fun y hy =>
    ⟨hk'm hy, coe_injective (hκk _ hy)⟩
  have hκK : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, κ z ∈ KC lam n m := fun z hz => by
    have : (κ z : Sph) ∈ (Bas lam n m)ᶜ := hκim ▸ ⟨z, hz, rfl⟩
    exact this
  -- the base point `0`
  have h0 := hKC 0 (D.zero_mem_KC hn)
  set a := k' ((0 : ℂ) : Sph) with ha
  have hab : a ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_b]; refine lt_of_le_of_ne (mem_cb.1 h0.1) fun h => zero_notMem_frontier hlam hn hm (lam := lam) (n := n) (m := m) ?_
    rw [← h0.2]; exact hfr a h
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (-lam) (Nat.pos_of_ne_zero hN)
  have he0 : e ≠ 0 := by rintro rfl; rw [zero_pow hN] at he; exact hlam (neg_eq_zero.1 he.symm)
  have hRe : R lam n m e = 0 := by
    have := pow_ne_zero m he0
    rw [R, ← mul_left_inj' this, add_mul, ← pow_add, he, div_mul_cancel₀ _ this]; ring
  obtain ⟨L, hLc, hLa, hL⟩ := lift_exists hlam hn1 hm hκ hc hab he0 (hRe.trans h0.2.symm)
  let b0 : ℂ → ℂ := fun y => L (k' y)
  have hb0c : ContinuousOn b0 (KC lam n m) :=
    hLc.comp (hk'.comp continuous_coe.continuousOn fun y hy => hy) fun y hy => (hKC y hy).1
  have hb0 : ∀ y ∈ KC lam n m, b0 y ≠ 0 ∧ R lam n m (b0 y) = y := fun y hy => by
    obtain ⟨h1, h2⟩ := hL _ (hKC y hy).1
    exact ⟨h1, h2.trans (hKC y hy).2⟩
  have hb00 : b0 0 = e := hLa
  set ω := omega (n + m)
  have hω : ω ^ (n + m) = 1 := omega_pow_self hN
  have hω0 : ω ≠ 0 := omega_ne_zero _
  let ζ : ZMod (n + m) → ℂ := fun j => ω ^ j.val
  have hζ : ∀ j, ζ j ^ (n + m) = 1 := fun j => by change (ω ^ j.val) ^ (n + m) = 1; rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have hζ0 : ∀ j, ζ j ≠ 0 := fun j => pow_ne_zero _ hω0
  have hζn : ∀ j, ((ζ j ^ n)⁻¹) ^ (n + m) = 1 := fun j => by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ, one_pow, inv_one]
  let b : ZMod (n + m) → ℂ → ℂ := fun j y => ζ j * b0 ((ζ j ^ n)⁻¹ * y)
  have hbK : ∀ j, ∀ y ∈ KC lam n m, (ζ j ^ n)⁻¹ * y ∈ KC lam n m := fun j y hy => D.KC_rot hN (hζn j) hy
  have hbc : ∀ j, ContinuousOn (b j) (KC lam n m) := fun j =>
    continuousOn_const.mul (hb0c.comp (continuous_const.mul continuous_id).continuousOn (hbK j))
  have hbR : ∀ j, ∀ y ∈ KC lam n m, b j y ≠ 0 ∧ R lam n m (b j y) = y := fun j y hy => by
    obtain ⟨h1, h2⟩ := hb0 _ (hbK j y hy)
    refine ⟨mul_ne_zero (hζ0 j) h1, ?_⟩
    change R lam n m (ζ j * b0 _) = y
    rw [R_rot (hζ0 j) (hζ j), h2, mul_inv_cancel_left₀ (pow_ne_zero _ (hζ0 j))]
  have hinj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Injective fun j => b j (κ z) := by
    intro z hz i j hij
    have h1 := lift_unique hlam hn1 hm (hκ.mono Metric.ball_subset_closedBall) hc (L := fun z => b i (κ z))
      (L' := fun z => b j (κ z)) ((hbc i).comp (hκ.mono Metric.ball_subset_closedBall) fun z hz => hκK z (Metric.ball_subset_closedBall hz))
      ((hbc j).comp (hκ.mono Metric.ball_subset_closedBall) fun z hz => hκK z (Metric.ball_subset_closedBall hz))
      (fun z hz => hbR i _ (hκK z (Metric.ball_subset_closedBall hz)))
      (fun z hz => hbR j _ (hκK z (Metric.ball_subset_closedBall hz))) hz hij hab
    have h2 : ζ i * b0 ((ζ i ^ n)⁻¹ * κ a) = ζ j * b0 ((ζ j ^ n)⁻¹ * κ a) := h1
    rw [h0.2, mul_zero, mul_zero, hb00] at h2
    have h3 := (omega_prim hN).pow_inj (ZMod.val_lt i) (ZMod.val_lt j) (mul_right_cancel₀ he0 h2)
    exact ZMod.val_injective _ h3
  refine ⟨b, hbc, fun j y hy => (hbR j y hy).1, fun j y hy => (hbR j y hy).2, ?_, ?_⟩
  · intro j y _
    have h1 : ζ (j + 1) = ω * ζ j := omega_val_add_one (by omega) j
    change ζ (j + 1) * b0 ((ζ (j + 1) ^ n)⁻¹ * (ω ^ n * y)) = ω * (ζ j * b0 ((ζ j ^ n)⁻¹ * y))
    rw [h1, mul_assoc]; congr 3
    rw [mul_pow]; have := pow_ne_zero n hω0; have := pow_ne_zero n (hζ0 j); field_simp
  · intro y hy
    refine Polynomial.funext fun t => ?_
    have hL : ContinuousOn (fun z => (P lam n m (κ z)).eval t) (Metric.closedBall 0 1) := by
      simp only [eval_P]
      exact continuousOn_const.add (continuousOn_const.sub (hκ.mul continuousOn_const))
    have hR : ContinuousOn (fun z => (∏ j, (X - C (b j (κ z)))).eval t) (Metric.closedBall 0 1) := by
      simp only [eval_prod, eval_sub, eval_X, eval_C]
      exact continuousOn_finsetProd _ fun j _ => continuousOn_const.sub ((hbc j).comp hκ hκK)
    have h1 : EqOn (fun z => (P lam n m (κ z)).eval t) (fun z => (∏ j, (X - C (b j (κ z)))).eval t) (Metric.ball 0 1) :=
      fun z hz => by
        change (P lam n m (κ z)).eval t = _
        rw [factor_of_injective hlam hn1 hm (hinj z hz) fun j => hbR j _ (hκK z (Metric.ball_subset_closedBall hz))]
    have h2 := h1.of_subset_closure hL hR Metric.ball_subset_closedBall (by rw [closure_ball _ one_ne_zero]) (hKC y hy).1
    simp only [(hKC y hy).2] at h2; exact h2

end DiscCoord

end Gasket
