import Mathlib.Analysis.Complex.Schwarz
import Gasket.TrapChi
import Gasket.Contact
import Gasket.Final
import Gasket.TrapCoord

/-!
# Lemmas 2.1, 2.3, 2.4 and Theorem A in full generality

Here the free critical points need not lie on `β`: the hypotheses are those of the article, "no free critical value lies in `B`" (`NoCV`) and,
from Lemma 2.4 on, "`β` is locally connected".
-/

namespace Gasket

open Complex Function Set Filter Topology
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1(a)**, uniqueness of `φ` -/
theorem OpenCoord.unique {f g : ℂ → ℂ} (hn : 2 ≤ n) (F : OpenCoord lam n m f) (G : OpenCoord lam n m g) : EqOn f g (Metric.ball 0 1) := by
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hpb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ k ≠ 0, z ^ k ∈ Metric.ball (0 : ℂ) 1 := fun z hz k hk => by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) hk
  have hU : ∀ z, ∃ u, z ∈ Metric.ball (0 : ℂ) 1 → u ∈ Metric.ball (0 : ℂ) 1 ∧ g u = f z := fun z => by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · have h : rcp (f z) ∈ Bas lam n m := F.img ▸ ⟨z, hz, rfl⟩
      rw [← G.img] at h
      obtain ⟨u, hu, h⟩ := h; exact ⟨u, fun _ => ⟨hu, coe_injective (rcp.injective h)⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose U hU using hU
  have hU0' : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → U z ≠ 0 := fun z hz h0 h => by
    have h1 := (hU z hz).2
    rw [h, G.zero] at h1; exact F.ne hz h0 h1.symm
  have hUp : ∀ z ∈ Metric.ball (0 : ℂ) 1, U z ^ n = U (z ^ n) := fun z hz => by
    have hz' := hpb z hz n (by omega)
    refine G.inj (hpb _ (hU z hz).1 n (by omega)) (hU _ hz').1 (coe_injective (rcp.injective ?_))
    rw [← G.conj _ (hU z hz).1, (hU z hz).2, (hU _ hz').2, F.conj _ hz]
  have hUp' : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, U z ^ n ^ k = U (z ^ n ^ k) := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      rw [pow_succ n, pow_mul, ih z hz, hUp _ (hpb z hz _ (pow_ne_zero _ (by omega))), ← pow_mul]
  have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 := nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  have hUt : Tendsto U (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hball, self_mem_nhdsWithin] with z hz h0 using hU0' z hz h0⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : IsOpen (g '' (Metric.ball 0 ε ∩ Metric.ball 0 1)) := open_image G.hol G.inj _ inter_subset_right (Metric.isOpen_ball.inter Metric.isOpen_ball)
    have h2 : Tendsto f (𝓝 0) (𝓝 0) := by
      have := (F.hol.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto
      rwa [F.zero] at this
    have h3 := h2.eventually_mem (h1.mem_nhds ⟨0, ⟨Metric.mem_ball_self hε, hb0⟩, G.zero⟩)
    filter_upwards [hball, mem_nhdsWithin_of_mem_nhds h3] with z hz h4
    obtain ⟨u, ⟨h5, h6⟩, h7⟩ := h4
    rw [G.inj (hU z hz).1 h6 ((hU z hz).2.trans h7.symm)]; exact h5
  have hlim : Tendsto (fun z => U z / z) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := F.norm.div (G.norm.comp hUt) one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hball, self_mem_nhdsWithin] with z hz (h0 : z ≠ 0)
    have h2 := F.ne hz h0
    have h3 := hU0' z hz h0
    simp only [Pi.div_apply, Function.comp]
    rw [(hU z hz).2]; field_simp
  obtain ⟨δ, hδ, hδ1⟩ := eq_one_of_powers hn
  obtain ⟨r, hr, hr1⟩ := Metric.mem_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hlim δ hδ)
  have hkey : ∀ z ∈ Metric.ball (0 : ℂ) (min r 1), f z = g z := by
    intro z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (min_le_right _ _) hz
    by_cases hz0 : z = 0
    · rw [hz0, F.zero, G.zero]
    have h3 : U z / z = 1 := by
      refine hδ1 _ fun k => ?_
      rw [div_pow, hUp' k z hz1]
      have h5 : z ^ n ^ k ∈ Metric.ball (0 : ℂ) r ∩ {0}ᶜ := by
        refine ⟨?_, pow_ne_zero _ hz0⟩
        rw [mem_ball_zero_iff, norm_pow]
        have h4 := mem_ball_zero_iff.1 hz
        exact (pow_le_of_le_one (norm_nonneg _) (h4.le.trans (min_le_right _ _)) (pow_ne_zero _ (by omega))).trans_lt (h4.trans_le (min_le_left _ _))
      have := hr1 h5
      rwa [mem_ofPred_eq, dist_eq_norm] at this
    rw [← (hU z hz1).2, (div_eq_one_iff_eq hz0).1 h3]
  refine (F.hol.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (G.hol.analyticOnNhd Metric.isOpen_ball)
    (convex_ball _ _).isPreconnected hb0 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr one_pos)] with z hz using hkey z hz

section
variable (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include hlam hn hm

theorem OpenCoord.zero_notMem {f : ℂ → ℂ} (F : OpenCoord lam n m f) : ((0 : ℂ) : Sph) ∉ Bas lam n m := fun h => by
  rw [← F.img] at h
  obtain ⟨z, hz, h⟩ := h
  have h1 := F.conj z hz
  have h2 : rcp (f z) = ((0 : ℂ) : Sph) := h
  rw [h2, Rhat_zero, ← rcp_zero] at h1
  have h3 := coe_injective (rcp.injective h1)
  have h4 : z ^ n = 0 := by
    by_contra h0; exact F.ne (by rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) (by omega)) h0 h3.symm
  rw [(pow_eq_zero_iff (by omega)).1 h4, F.zero, rcp_zero] at h2
  exact infty_ne_coe _ h2

theorem trap_bas_disjoint (h0 : ((0 : ℂ) : Sph) ∉ Bas lam n m) : Disjoint (Trap lam n m) (Bas lam n m) := by
  refine Set.disjoint_left.2 fun x h1 h2 => h0 ?_
  have : Bas lam n m = Trap lam n m := (connectedComponentIn_eq h2).trans (connectedComponentIn_eq h1).symm
  rw [this]; exact mem_connectedComponentIn zero_mem_basin

omit hlam hn hm in
/-- the inverse of an injective holomorphic function on the unit disc is holomorphic -/
theorem inverse_hol {g : ℂ → ℂ} (h1 : DifferentiableOn ℂ g (Metric.ball 0 1)) (h2 : InjOn g (Metric.ball 0 1)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (g '' Metric.ball 0 1) ∧ ∀ y ∈ g '' Metric.ball 0 1, G y ∈ Metric.ball 0 1 ∧ g (G y) = y := by
  let G := invFunOn g (Metric.ball 0 1)
  have hG : ∀ y ∈ g '' Metric.ball 0 1, G y ∈ Metric.ball 0 1 ∧ g (G y) = y := fun y hy => ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have ho : IsOpen (g '' Metric.ball 0 1) := open_image h1 h2 _ subset_rfl Metric.isOpen_ball
  have hc : ∀ y ∈ g '' Metric.ball 0 1, ContinuousAt G y := by
    intro y hy
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h3 : IsOpen (g '' (Metric.ball (G y) ε ∩ Metric.ball 0 1)) := open_image h1 h2 _ inter_subset_right (Metric.isOpen_ball.inter Metric.isOpen_ball)
    filter_upwards [ho.mem_nhds hy, h3.mem_nhds ⟨G y, ⟨Metric.mem_ball_self hε, (hG y hy).1⟩, (hG y hy).2⟩] with x hx h4
    obtain ⟨u, ⟨h5, h6⟩, h7⟩ := h4
    rw [h2 (hG x hx).1 h6 ((hG x hx).2.trans h7.symm)]; exact h5
  have hd : ∀ y ∈ g '' Metric.ball 0 1, deriv g (G y) ≠ 0 → DifferentiableAt ℂ G y := by
    intro y hy h
    refine (HasDerivAt.of_local_left_inverse (hc y hy) (h1.differentiableAt (Metric.isOpen_ball.mem_nhds (hG y hy).1)).hasDerivAt h ?_).differentiableAt
    filter_upwards [ho.mem_nhds hy] with x hx using (hG x hx).2
  refine ⟨G, fun y hy => DifferentiableAt.differentiableWithinAt ?_, hG⟩
  have hb := Metric.isOpen_ball.mem_nhds (hG y hy).1
  have han : AnalyticAt ℂ (deriv g) (G y) := (h1.analyticAt hb).deriv
  have hne : ∀ᶠ z in 𝓝[≠] (G y), deriv g z ≠ 0 := by
    refine han.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ?_
    obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hb)
    have h3 : ∀ z ∈ Metric.ball (G y) r, g z = g (G y) := fun z hz =>
      (convex_ball (G y) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := g) (h1.mono fun w hw => (hr1 w hw).2) (fun w hw => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
        ext; simpa using (hr1 w hw).1) hz (Metric.mem_ball_self hr)
    have h4 : G y + (r / 2 : ℝ) ∈ Metric.ball (G y) r := by
      rw [mem_ball_iff_norm]; simp [abs_of_pos hr]; linarith
    have h5 := h2 (hr1 _ h4).2 (hG y hy).1 (h3 _ h4)
    have h6 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using h5
    have h7 : r / 2 = 0 := by exact_mod_cast h6
    linarith
  have hGt : Tendsto G (𝓝[≠] y) (𝓝[≠] (G y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hc y hy).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy)] with x hx hx1 h
    exact hx ((hG x hx1).2.symm.trans ((congrArg g h).trans (hG y hy).2))
  have hev : ∀ᶠ x in 𝓝[≠] y, DifferentiableAt ℂ G x := by
    filter_upwards [hGt.eventually hne, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy)] with x hx hx1 using hd x hx1 hx
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hev (hc y hy)).differentiableAt

omit hlam hn hm in
/-- **Lemma 2.1(a)**, uniqueness from the normalisation alone (Schwarz lemma): two injective holomorphic functions on the unit disc with the same image,
`f(0) = 0` and `f(z)/z → 1` agree. The equation `φ ∘ R = φⁿ` is not used. -/
theorem normalised_unique {f g : ℂ → ℂ} (f1 : DifferentiableOn ℂ f (Metric.ball 0 1)) (f2 : InjOn f (Metric.ball 0 1)) (f0 : f 0 = 0)
    (fl : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1)) (g1 : DifferentiableOn ℂ g (Metric.ball 0 1)) (g2 : InjOn g (Metric.ball 0 1)) (g0 : g 0 = 0)
    (gl : Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 1)) (him : f '' Metric.ball 0 1 = g '' Metric.ball 0 1) : EqOn f g (Metric.ball 0 1) := by
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨G, G1, hG⟩ := inverse_hol g1 g2
  have hfm : MapsTo f (Metric.ball 0 1) (g '' Metric.ball 0 1) := fun z hz => him ▸ mem_image_of_mem f hz
  let U := fun z => G (f z)
  have hU : ∀ z ∈ Metric.ball (0 : ℂ) 1, U z ∈ Metric.ball (0 : ℂ) 1 ∧ g (U z) = f z := fun z hz => hG _ (hfm hz)
  have hU1 : DifferentiableOn ℂ U (Metric.ball 0 1) := G1.comp f1 hfm
  have hU0 : U 0 = 0 := g2 (hU 0 hb0).1 hb0 ((hU 0 hb0).2.trans (f0.trans g0.symm))
  have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 := nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ U z ≠ 0 := fun z hz h0 => by
    have h : f z ≠ 0 := fun h => h0 (f2 hz hb0 (h.trans f0.symm))
    exact ⟨h, fun h' => h (by rw [← (hU z hz).2, h', g0])⟩
  have hUt : Tendsto U (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hball, self_mem_nhdsWithin] with z hz h0 using (hne z hz h0).2⟩
    have := (hU1.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto
    rw [hU0] at this; exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (dslope U 0) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := fl.div (gl.comp hUt) one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hball, self_mem_nhdsWithin] with z hz (h0 : z ≠ 0)
    have h2 := hne z hz h0
    rw [dslope_of_ne _ h0, slope_def_field, hU0]
    simp only [Pi.div_apply, Function.comp]
    rw [(hU z hz).2, sub_zero, sub_zero]
    have := h2.1; have := h2.2
    field_simp
  have hds : DifferentiableOn ℂ (dslope U 0) (Metric.ball 0 1) := (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).2 hU1
  have h0 : dslope U 0 0 = 1 := tendsto_nhds_unique
    ((hds.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hmax : IsMaxOn (norm ∘ dslope U 0) (Metric.ball 0 1) 0 := fun z hz => by
    have := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := 1) hU1 (fun w hw => by rw [hU0]; exact Metric.ball_subset_closedBall (hU w hw).1) hz
    change ‖dslope U 0 z‖ ≤ ‖dslope U 0 0‖
    rw [h0, norm_one]; simpa using this
  have key := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hds hb0 hmax
  intro z hz
  have hUz : U z = z := by
    by_cases hz0 : z = 0
    · rw [hz0, hU0]
    have h1 := key hz
    simp only [Function.const_apply, h0] at h1
    rw [dslope_of_ne _ hz0, slope_def_field, hU0, sub_zero, sub_zero, div_eq_one_iff_eq hz0] at h1
    exact h1
  rw [← (hU z hz).2, hUz]

/-- **Lemma 2.1** (Two coordinates). `f(z) = 1/φ⁻¹(1/z)` and `X(v) = χ⁻¹(1/v)` are the inverse coordinates, written on the unit disc.
(a) `φ` exists and is unique, commutes with the rotation, `B` is simply connected, `0 ∉ B`. (b) `T ∩ B = ∅`, `R⁻¹(B) = B ∪ T`, `R : T → B` is proper of
degree `m`, `T` contains no free critical point, and `χ` exists. -/
theorem lemma_2_1 (hB : Boettcher) (hcv : NoCV lam n m) :
    SimplyConnectedSpace (Bas lam n m) ∧ ((0 : ℂ) : Sph) ∉ Bas lam n m ∧
    Trap lam n m ∩ Bas lam n m = ∅ ∧ Rhat lam n m ⁻¹' Bas lam n m = Bas lam n m ∪ Trap lam n m ∧
    (∀ K ⊆ Bas lam n m, IsCompact K → IsCompact (Trap lam n m ∩ Rhat lam n m ⁻¹' K)) ∧
    (∀ y ∈ Bas lam n m, y ≠ ∞ → {x ∈ Trap lam n m | Rhat lam n m x = y}.ncard = m) ∧ (∀ c ∈ Crit lam n m, (c : Sph) ∉ Trap lam n m) ∧
    ∃ f X, OpenCoord lam n m f ∧ (∀ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) → InjOn g (Metric.ball 0 1) → g 0 = 0 →
        Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 1) → (fun z => rcp (g z)) '' Metric.ball 0 1 = Bas lam n m → EqOn g f (Metric.ball 0 1)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f ((omega (n + m))⁻¹ * z) = (omega (n + m))⁻¹ * f z) ∧ ChiCoord lam n m f X := by
  obtain ⟨f, F⟩ := exists_openCoord hB hlam hn hm hcv
  obtain ⟨X, C⟩ := F.exists_chi hlam hn hm hcv
  have h0 := F.zero_notMem hlam hn hm
  have hd := trap_bas_disjoint hlam hn hm h0
  have hp := preimage_Bas hlam hn hm
  refine ⟨?_, h0, hd.inter_eq, hp, fun K hK hKc => ?_, fun y hy hyi => ?_, fun c hc hcT => ?_, f, X, F, fun g g1 g2 g0 gl gi =>
    normalised_unique g1 g2 g0 gl F.hol F.inj F.zero F.norm ?_, ?_, C⟩
  · have hfc : ContinuousOn (fun z => rcp (f z)) (Metric.ball 0 1) := rcp.continuous.comp_continuousOn (continuous_coe.comp_continuousOn F.hol.continuousOn)
    have hfi : InjOn (fun z => rcp (f z)) (Metric.ball 0 1) := fun z hz w hw h => F.inj hz hw (coe_injective (rcp.injective h))
    let e : Metric.ball (0 : ℂ) 1 → Bas lam n m := fun z => ⟨rcp (f z), F.img ▸ ⟨z, z.2, rfl⟩⟩
    have he : Continuous e := (continuousOn_iff_continuous_domRestrict.1 hfc).subtype_mk _
    have hbij : Bijective e := by
      refine ⟨fun z w h => Subtype.ext (hfi z.2 w.2 (congrArg Subtype.val h)), ?_⟩
      rintro ⟨x, hx⟩
      rw [← F.img] at hx
      obtain ⟨z, hz, rfl⟩ := hx; exact ⟨⟨z, hz⟩, rfl⟩
    have heo : IsOpenMap e := by
      intro s hs
      have h1 : IsOpen ((↑) '' s : Set ℂ) := Metric.isOpen_ball.isOpenMap_subtype_val s hs
      have h2 : IsOpen (rcp '' ((↑) '' (f '' ((↑) '' s : Set ℂ)))) :=
        rcp.isOpenMap _ (isOpen_image_coe.2 (open_image F.hol F.inj _ (by rintro _ ⟨z, -, rfl⟩; exact z.2) h1))
      refine ⟨_, h2, ?_⟩
      ext x; constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, h⟩; exact ⟨z, hz, Subtype.ext h⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    let E : Metric.ball (0 : ℂ) 1 ≃ₜ Bas lam n m := (Equiv.ofBijective e hbij).toHomeomorphOfContinuousOpen he heo
    have : ContractibleSpace (Bas lam n m) := E.symm.contractibleSpace
    infer_instance
  · have h1 : Trap lam n m ∩ Rhat lam n m ⁻¹' K = Rhat lam n m ⁻¹' K \ Bas lam n m := by
      ext x; constructor
      · rintro ⟨h2, h3⟩; exact ⟨h3, Set.disjoint_left.1 hd h2⟩
      · rintro ⟨h2, h3⟩
        have h4 : x ∈ Rhat lam n m ⁻¹' Bas lam n m := hK h2
        rw [hp] at h4; exact ⟨h4.resolve_left h3, h2⟩
    rw [h1]
    exact ((hKc.isClosed.preimage (Rhat_continuous hlam (by omega) hm)).sdiff (isOpen_Bas hlam hn hm)).isCompact
  · rw [← F.img] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hu0 : u ≠ 0 := by rintro rfl; exact hyi (by beta_reduce; rw [F.zero, rcp_zero])
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0 < m by omega)
    have hv0 : v ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hv; exact hu0 hv.symm
    have hvb : ∀ w : ℂ, w ^ m = u → w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => by
      by_contra h
      rw [mem_ball_zero_iff, not_lt] at h
      have := one_le_pow₀ (n := m) h
      rw [← norm_pow, hw] at this; exact absurd (mem_ball_zero_iff.1 hu) (not_lt.2 this)
    have h1 : {x ∈ Trap lam n m | Rhat lam n m x = rcp (f u)} = (fun w => (X w : Sph)) '' (rts m v : Set ℂ) := by
      ext x; constructor
      · rintro ⟨h1, h2⟩
        rw [← C.img] at h1
        obtain ⟨w, hw, rfl⟩ := h1
        beta_reduce at h2
        rw [C.conj w hw] at h2
        have h3 : w ^ m = u := F.inj (OpenCoord.pow_ball hm hw) hu (coe_injective (rcp.injective h2))
        exact ⟨w, (mem_rts hm hv0).2 (h3.trans hv.symm), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have h3 : w ^ m = u := ((mem_rts hm hv0).1 hw).trans hv
        exact ⟨C.img ▸ ⟨w, hvb w h3, rfl⟩, by beta_reduce; rw [C.conj w (hvb w h3), h3]⟩
    beta_reduce
    rw [h1, InjOn.ncard_image, Set.ncard_coe_finset, card_rts hm hv0]
    exact fun w hw w' hw' h => C.inj (hvb w (((mem_rts hm hv0).1 hw).trans hv)) (hvb w' (((mem_rts hm hv0).1 hw').trans hv)) (coe_injective h)
  · refine hcv c hc ?_
    rw [← Rhat_coe (crit_ne_zero hlam (by omega) hm hc)]
    have : (c : Sph) ∈ Rhat lam n m ⁻¹' Bas lam n m := by rw [hp]; exact Or.inr hcT
    exact this
  · refine image_injective.2 coe_injective (image_injective.2 rcp.injective ?_)
    rw [image_image, image_image, image_image, image_image]; exact gi.trans F.img.symm
  · exact coord_symm hn hm F.hol F.inj F.zero F.norm F.img F.conj (omega_pow_self (by omega))

end

/-! ### Lemma 2.3 -/

/-- the boundary values of a coordinate which is continuous on the closed disc are the boundary of the image -/
theorem sphere_image {Φ : ℂ → Sph} {V : Set Sph} (hc : ContinuousOn Φ (Metric.closedBall 0 1)) (hi : InjOn Φ (Metric.ball 0 1))
    (ho : ∀ s ⊆ Metric.ball (0 : ℂ) 1, IsOpen s → IsOpen (Φ '' s)) (himg : Φ '' Metric.ball 0 1 = V) : Φ '' Metric.sphere 0 1 = frontier V := by
  have hV : IsOpen V := himg ▸ ho _ subset_rfl Metric.isOpen_ball
  have hcl : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball 0 1) := by rw [closure_ball _ one_ne_zero]
  rw [hV.frontier_eq]
  apply subset_antisymm
  · rintro _ ⟨ζ, hζ, rfl⟩
    have hζc : ζ ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hζ
    have hcw := ((hc ζ hζc).mono Metric.ball_subset_closedBall).mem_closure_image (hcl hζc)
    rw [himg] at hcw
    refine ⟨hcw, fun h => ?_⟩
    rw [← himg] at h
    obtain ⟨z₀, hz₀, h3⟩ := h
    have hne : ζ ≠ z₀ := by rintro rfl; rw [mem_s] at hζ; rw [mem_b] at hz₀; linarith
    obtain ⟨A, A', hA, hA', hζA, hzA, hd⟩ := t2_separation hne
    have h4 : IsOpen (Φ '' (A' ∩ Metric.ball 0 1)) := ho _ inter_subset_right (hA'.inter Metric.isOpen_ball)
    have h5 : ∀ᶠ z in 𝓝[Metric.ball 0 1] ζ, Φ z ∈ Φ '' (A' ∩ Metric.ball 0 1) :=
      ((hc ζ hζc).mono Metric.ball_subset_closedBall) (h4.mem_nhds (h3 ▸ ⟨z₀, ⟨hzA, hz₀⟩, rfl⟩))
    have : NeBot (𝓝[Metric.ball 0 1] ζ) := mem_closure_iff_nhdsWithin_neBot.1 (hcl hζc)
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := ((h5.and (mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hζA))).and self_mem_nhdsWithin).exists
    obtain ⟨z', ⟨hz'A, hz'b⟩, h6⟩ := hz1
    exact Set.disjoint_left.1 hd hz2 (hi hz'b hz3 h6 ▸ hz'A)
  · rintro y ⟨hy1, hy2⟩
    have h3 : closure V ⊆ Φ '' Metric.closedBall 0 1 :=
      closure_minimal (himg ▸ image_mono Metric.ball_subset_closedBall) ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed
    obtain ⟨z, hz, rfl⟩ := h3 hy1
    refine ⟨z, ?_, rfl⟩
    rw [mem_s]
    exact le_antisymm (mem_cb.1 hz) (not_lt.1 fun h => hy2 (himg ▸ ⟨z, mem_b.2 h, rfl⟩))

/-- `V` is a Jordan domain: its boundary is a Jordan curve, and `V` is a component of the complement of the curve. -/
def JordanDomain (V : Set Sph) : Prop :=
  (∃ g : Circle → Sph, Continuous g ∧ Injective g ∧ range g = frontier V) ∧ ∃ x ∈ (frontier V)ᶜ, V = connectedComponentIn (frontier V)ᶜ x

theorem jordanDomain_of {V : Set Sph} (hV : IsOpen V) (hVc : IsPreconnected V) (hVn : V.Nonempty) {g : Circle → Sph} (h1 : Continuous g)
    (h2 : Injective g) (h3 : range g = frontier V) : JordanDomain V := by
  obtain ⟨x, hx⟩ := hVn
  have hoff : V ⊆ (frontier V)ᶜ := fun y hy h => by rw [hV.frontier_eq] at h; exact h.2 hy
  refine ⟨⟨g, h1, h2, h3⟩, x, hoff hx, (hVc.subset_connectedComponentIn hx hoff).antisymm ?_⟩
  have h4 : connectedComponentIn (frontier V)ᶜ x ⊆ V ∪ (closure V)ᶜ := fun y hy => by
    by_cases h : y ∈ V
    · exact Or.inl h
    · refine Or.inr fun h5 => connectedComponentIn_subset _ _ hy ?_
      rw [hV.frontier_eq]; exact ⟨h5, h⟩
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hV isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun y h5 h6 => h6 (subset_closure h5)) h4 ⟨x, mem_connectedComponentIn (hoff hx), hx⟩

/-- **Lemma 2.3** (Boundary extension). `ψ` is a conformal isomorphism of the unit disc onto the domain `V` of the sphere (used: continuous, injective,
open), and `Q` is a rational map of degree at least one (used: continuous, finite fibres). If `Q ∘ ψ` extends continuously to the closed disc, so does `ψ`.
If the extension of `Q ∘ ψ` is injective, then `ψ` extends to a homeomorphism of the closed disc onto `V̄`, `V` is a Jordan domain, and `Q` is a homeomorphism of
`V̄` onto `Q(V̄)`. -/
theorem lemma_2_3 {ψ : ℂ → Sph} {V : Set Sph} {Q : Sph → Sph} {Ψ : ℂ → Sph} (hψ : ContinuousOn ψ (Metric.ball 0 1)) (hi : InjOn ψ (Metric.ball 0 1))
    (ho : ∀ s ⊆ Metric.ball (0 : ℂ) 1, IsOpen s → IsOpen (ψ '' s)) (himg : ψ '' Metric.ball 0 1 = V)
    (hQ : Continuous Q) (hfin : ∀ y, (Q ⁻¹' {y}).Finite) (hΨ : ContinuousOn Ψ (Metric.closedBall 0 1)) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q (ψ z) = Ψ z) :
    ∃ ψ' : ℂ → Sph, ContinuousOn ψ' (Metric.closedBall 0 1) ∧ EqOn ψ' ψ (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, Q (ψ' z) = Ψ z) ∧ ψ' '' Metric.closedBall 0 1 = closure V ∧ ψ' '' Metric.sphere 0 1 = frontier V ∧
      (InjOn Ψ (Metric.closedBall 0 1) → InjOn ψ' (Metric.closedBall 0 1) ∧
        (∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure V, ∀ z, (e z : Sph) = ψ' z) ∧ JordanDomain V ∧
        ∃ q : closure V ≃ₜ Q '' closure V, ∀ x, (q x : Sph) = Q x) := by
  have hcb : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨ψ', h1, h2, h3⟩ := boundary_extension hψ hQ hfin (fun ζ _ => ball_conn ζ) (hcb ▸ hΨ) h
  rw [hcb] at h1 h3
  have h2 : EqOn ψ' ψ (Metric.ball 0 1) := h2
  have himg' : ψ' '' Metric.ball 0 1 = V := h2.image_eq.trans himg
  have hs := sphere_image h1 (hi.congr h2.symm) (fun s hs hso => by rw [(h2.mono hs).image_eq]; exact ho s hs hso) himg'
  have hV : IsOpen V := himg ▸ ho _ subset_rfl Metric.isOpen_ball
  have hc : ψ' '' Metric.closedBall 0 1 = closure V := by
    rw [← Metric.ball_union_sphere, image_union, himg', hs, hV.frontier_eq, union_sdiff_cancel subset_closure]
  refine ⟨ψ', h1, h2, h3, hc, hs, fun hinj => ?_⟩
  have hi' : InjOn ψ' (Metric.closedBall 0 1) := fun x hx y hy hxy => hinj hx hy (by rw [← h3 x hx, ← h3 y hy, hxy])
  have hcs : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨hi', ?_, ?_, ?_⟩
  · let e : Metric.closedBall (0 : ℂ) 1 → closure V := fun z => ⟨ψ' z, hc ▸ ⟨z, z.2, rfl⟩⟩
    have he : Continuous e := (continuousOn_iff_continuous_domRestrict.1 h1).subtype_mk _
    have hb : Bijective e := by
      refine ⟨fun z w h => Subtype.ext (hi' z.2 w.2 (congrArg Subtype.val h)), ?_⟩
      rintro ⟨x, hx⟩
      rw [← hc] at hx
      obtain ⟨z, hz, rfl⟩ := hx; exact ⟨⟨z, hz⟩, rfl⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hb) he, fun z => rfl⟩
  · have hsub := Metric.sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1)
    refine jordanDomain_of hV (himg ▸ (convex_ball (0 : ℂ) 1).isPreconnected.image _ hψ) (himg ▸ ⟨_, 0, Metric.mem_ball_self one_pos, rfl⟩)
      (g := fun z : Circle => ψ' z) (h1.comp_continuous continuous_subtype_val fun z => by rw [mem_cb, Circle.norm_coe])
      (fun z w h => Subtype.ext (hi' (by rw [mem_cb, Circle.norm_coe]) (by rw [mem_cb, Circle.norm_coe]) h)) ?_
    rw [← hs]; ext x; constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, by rw [mem_s, Circle.norm_coe], rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  · have hQi : InjOn Q (closure V) := by
      rw [← hc]; rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
      rw [h3 z hz, h3 w hw] at hzw; rw [hinj hz hw hzw]
    let q : closure V → Q '' closure V := fun x => ⟨Q x, x, x.2, rfl⟩
    have hq : Continuous q := (hQ.comp continuous_subtype_val).subtype_mk _
    have hb : Bijective q := by
      refine ⟨fun x y h => Subtype.ext (hQi x.2 y.2 (congrArg Subtype.val h)), ?_⟩
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have : CompactSpace (closure V) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hb) hq, fun x => rfl⟩

/-! ### Lemma 2.4 -/

/-- The two inverse coordinates with their boundary values: `Φ(z) = φ⁻¹(1/z)`, `Ψ(v) = χ⁻¹(1/v)` on the closed disc (conclusion of Lemma 2.4). -/
structure TwoCoords (lam : ℂ) (n m : ℕ) (f X : ℂ → ℂ) (Φ Ψ : ℂ → Sph) : Prop where
  F : OpenCoord lam n m f
  C : ChiCoord lam n m f X
  D : DiscCoord lam n m Φ
  extΦ : EqOn Φ (fun z => rcp (f z)) (Metric.ball 0 1)
  extΨ : EqOn Ψ (fun v => (X v : Sph)) (Metric.ball 0 1)
  E : DiscMap (Trap lam n m) Ψ
  conj : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, Rhat lam n m (Ψ v) = Φ (v ^ m)
  rot : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, Ψ (omega (n + m) * v) = rot (omega (n + m)) (Ψ v)

section
variable (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include hlam hn hm

theorem exists_twoCoords (hcv : NoCV lam n m) {f : ℂ → ℂ} {Φ : ℂ → Sph} (F : OpenCoord lam n m f) (D : DiscCoord lam n m Φ)
    (hΦ : EqOn Φ (fun z => rcp (f z)) (Metric.ball 0 1)) : ∃ X Ψ, TwoCoords lam n m f X Φ Ψ := by
  obtain ⟨X, C⟩ := F.exists_chi hlam hn hm hcv
  have hpc : MapsTo (fun v : ℂ => v ^ m) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun v hv => by
    rw [mem_cb, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_cb.1 hv)
  obtain ⟨Ψ, h1, h2, h3, -, h5, -⟩ := lemma_2_3 (ψ := fun v => (X v : Sph)) (Q := Rhat lam n m) (Ψ := fun v => Φ (v ^ m))
    (continuous_coe.comp_continuousOn C.hol.continuousOn) (fun v hv w hw h => C.inj hv hw (coe_injective h))
    (fun s hs hso => by
      rw [show (fun v => (X v : Sph)) '' s = (↑) '' (X '' s) by rw [image_image]]
      exact isOpen_image_coe.2 (open_image C.hol C.inj s hs hso)) C.img
    (Rhat_continuous hlam (by omega) hm) (Rhat_fibre_finite hlam (by omega) hm) (D.cont.comp (continuous_pow m).continuousOn hpc)
    (fun v hv => by rw [C.conj v hv, hΦ (OpenCoord.pow_ball hm hv)])
  have hωb : ∀ {s : ℂ → ℝ} {v : ℂ}, ‖omega (n + m) * v‖ = ‖v‖ := fun {_ v} => by
    rw [norm_mul, norm_eq_one_of_pow_eq_one (omega_pow_self (by omega)) (by omega : n + m ≠ 0), one_mul]
  refine ⟨X, Ψ, F, C, D, hΦ, h2, ⟨isOpen_Trap hlam hn hm, h1, ?_, h2.image_eq.trans C.img, h5⟩, h3, ?_⟩
  · exact fun v hv w hw h => C.inj hv hw (coe_injective ((h2 hv).symm.trans (h.trans (h2 hw))))
  · have hmap : MapsTo (fun v : ℂ => omega (n + m) * v) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun v hv => by
      rw [mem_cb, hωb (s := fun _ => 0)]; exact mem_cb.1 hv
    refine (show EqOn (fun v => Ψ (omega (n + m) * v)) (fun v => Gasket.rot (omega (n + m)) (Ψ v)) (Metric.ball 0 1) from fun v hv => ?_).of_subset_closure
      (h1.comp (continuous_const.mul continuous_id).continuousOn hmap) ((rot_continuous (omega_ne_zero _)).comp_continuousOn h1)
      Metric.ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
    have hv' : omega (n + m) * v ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_b, hωb (s := fun _ => 0)]; exact mem_b.1 hv
    beta_reduce
    rw [h2 hv, h2 hv']; beta_reduce; rw [C.rot v hv, rot_coe]

/-- **Lemma 2.4** (Rays), existence of the extensions: no free critical value lies in `B`, and `β` is locally connected. -/
theorem lemma_2_4 (hB : Boettcher) (hC : Caratheodory) (hcv : NoCV lam n m) (hL : LocallyConnectedSpace (frontier (Bas lam n m))) :
    ∃ f X Φ Ψ, TwoCoords lam n m f X Φ Ψ := by
  obtain ⟨f, G, h1, h2, h3, D⟩ := exists_discCoord_ext hB hC hlam hn hm (hcv.crit hlam hn hm) hL
  have F : OpenCoord lam n m f := by
    have e : EqOn (fun z => rcp (G z)) (fun z => rcp (f z)) (Metric.ball 0 1) := fun z hz => by beta_reduce; rw [h3 hz]
    have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    refine ⟨h1, fun z hz w hw h => D.inj hz hw (by beta_reduce; rw [h3 hz, h3 hw, h]), ?_, h2, e.image_eq.symm.trans D.img, fun z hz => ?_⟩
    · have := (e hb0).symm.trans D.zero
      rw [← rcp_zero] at this; exact coe_injective (rcp.injective this)
    · have := D.conj z (Metric.ball_subset_closedBall hz)
      rwa [h3 hz, h3 (OpenCoord.pow_ball (by omega) hz)] at this
  obtain ⟨X, Ψ, h⟩ := exists_twoCoords hlam hn hm hcv F D fun z hz => by beta_reduce; rw [h3 hz]
  exact ⟨f, X, _, Ψ, h⟩

end

namespace TwoCoords

variable {f X : ℂ → ℂ} {Φ Ψ : ℂ → Sph} (W : TwoCoords lam n m f X Φ Ψ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
include W hlam hn hm

theorem infty_off (θ : UnitAddCircle) : Ψ (ee θ) ≠ ∞ := fun h =>
  frontier_component_disjoint (isOpen_basin hlam hn hm) _ (h ▸ W.E.mem_fr (ee_norm θ)) infty_mem_basin

theorem coe_del (t : UnitAddCircle) : (gam Ψ t : Sph) = Ψ (ee (-t)) := coe_low (W.infty_off hlam hn hm _)

/-- `δ : 𝕋 → τ` is surjective -/
theorem range_del : range (fun t => (gam Ψ t : Sph)) = frontier (Trap lam n m) := by
  rw [← W.E.bdry]; ext x; constructor
  · rintro ⟨θ, rfl⟩; exact ⟨_, mem_s.2 (ee_norm (-θ)), (W.coe_del hlam hn hm θ).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := ee_surj (mem_s.1 hz)
    exact ⟨-θ, by beta_reduce; rw [W.coe_del hlam hn hm, neg_neg]⟩

/-- **Lemma 2.4** (Rays), the curves `γ(θ) = φ⁻¹(e(θ))` and `δ(t) = χ⁻¹(e(t))` and their equations, with **Lemma 3.2** for both curves -/
theorem rayData (hS : Schoenflies) : RayData lam n m (gam Φ) (gam Ψ) where
  cont_γ := W.D.gam_cont hlam hn hm
  cont_δ := by
    rw [← continuousOn_univ]
    exact low_continuousOn (W.E.cont.comp (ee_cont.comp continuous_neg).continuousOn fun θ _ => mem_cb.2 (ee_norm (-θ)).le)
      fun θ _ => W.infty_off hlam hn hm (-θ)
  ne_γ := W.D.gam_ne hlam hn hm
  ne_δ t h := by
    refine frontier_component_disjoint (isOpen_basin hlam hn hm) _ (W.range_del hlam hn hm ▸ ⟨t, rfl⟩ : (gam Ψ t : Sph) ∈ frontier (Trap lam n m)) ?_
    rw [h]; exact zero_mem_basin
  R_γ := W.D.R_gam hlam hn hm
  R_δ t := by
    have h0 : gam Ψ t ≠ 0 := fun h => by
      refine frontier_component_disjoint (isOpen_basin hlam hn hm) _ (W.range_del hlam hn hm ▸ ⟨t, rfl⟩ : (gam Ψ t : Sph) ∈ frontier (Trap lam n m)) ?_
      rw [h]; exact zero_mem_basin
    apply coe_injective
    rw [← Rhat_coe h0, W.coe_del hlam hn hm, W.D.coe_gam hlam hn hm, W.conj _ (mem_cb.2 (ee_norm _).le), ← ee_nsmul, smul_neg]
  rot_γ := W.D.rot_gam hlam hn hm
  rot_δ t := by
    apply coe_injective
    rw [← rot_coe, W.coe_del hlam hn hm, W.coe_del hlam hn hm, ← W.rot _ (mem_cb.2 (ee_norm _).le), neg_sub, sub_eq_add_neg, ee_add, ee_one_div]
  unl_γ := W.D.gam_unlinked hlam hn hm hS
  unl_δ := by
    intro a b a' b' h1 h2 h3
    refine W.E.not_linked hS ?_ ?_ fun h => h3 (coe_injective ?_)
    · rw [← W.coe_del hlam hn hm, h1, W.coe_del hlam hn hm]
    · rw [← W.coe_del hlam hn hm, h2, W.coe_del hlam hn hm]
    · rw [W.coe_del hlam hn hm, W.coe_del hlam hn hm, h]

theorem inj_Ψ (hS : Schoenflies) : InjOn Ψ (Metric.closedBall 0 1) := by
  have hdis : ∀ {y}, y ∈ frontier (Trap lam n m) → y ∉ Trap lam n m := fun hy h => by
    rw [(isOpen_Trap hlam hn hm).frontier_eq] at hy; exact hy.2 h
  have hδ := (theoremA hn hm (W.rayData hlam hn hm hS)).2.injective
  intro z hz w hw h
  rw [mem_cb] at hz hw
  rcases hz.lt_or_eq with h1 | h1 <;> rcases hw.lt_or_eq with h2 | h2
  · exact W.E.inj (mem_b.2 h1) (mem_b.2 h2) h
  · exact absurd (h ▸ W.E.mem_V h1) (hdis (W.E.mem_fr h2))
  · exact absurd (h ▸ W.E.mem_V h2) (hdis (W.E.mem_fr h1))
  · obtain ⟨a, rfl⟩ := ee_surj h1
    obtain ⟨b, rfl⟩ := ee_surj h2
    have := @hδ (-a) (-b) (by apply coe_injective; rw [W.coe_del hlam hn hm, W.coe_del hlam hn hm, neg_neg, neg_neg, h])
    rw [neg_injective this]

end TwoCoords

/-! ### Theorem A -/

theorem DiscMap.closed_image {V : Set Sph} {Φ : ℂ → Sph} (D : DiscMap V Φ) : Φ '' Metric.closedBall 0 1 = closure V := by
  rw [← Metric.ball_union_sphere, image_union, D.img, D.bdry, D.op.frontier_eq, union_sdiff_cancel subset_closure]

theorem DiscMap.jordan_domain {V : Set Sph} {Φ : ℂ → Sph} (D : DiscMap V Φ) (hi : InjOn Φ (Metric.closedBall 0 1)) : JordanDomain V := by
  refine jordanDomain_of D.op (D.img ▸ (convex_ball (0 : ℂ) 1).isPreconnected.image _ (D.cont.mono Metric.ball_subset_closedBall))
    (D.img ▸ ⟨_, 0, Metric.mem_ball_self one_pos, rfl⟩)
    (g := fun z : Circle => Φ z) (D.cont.comp_continuous continuous_subtype_val fun z => by rw [mem_cb, Circle.norm_coe])
    (fun z w h => Subtype.ext (hi (by rw [mem_cb, Circle.norm_coe]) (by rw [mem_cb, Circle.norm_coe]) h)) ?_
  rw [← D.bdry]; ext x; constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, by rw [mem_s, Circle.norm_coe], rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩

/-- The conclusions of **Theorem A** for the coordinates `Φ(z) = φ⁻¹(1/z)`, `Ψ(v) = χ⁻¹(1/v)` -/
structure TheoremAFull (lam : ℂ) (n m : ℕ) (Φ Ψ : ℂ → Sph) : Prop where
  /-- (a): `γ` and `δ` are homeomorphisms onto `β` and `τ` -/
  a_γ : Topology.IsClosedEmbedding (gam Φ) ∧ range (fun θ => (gam Φ θ : Sph)) = frontier (Bas lam n m)
  a_δ : Topology.IsClosedEmbedding (gam Ψ) ∧ range (fun t => (gam Ψ t : Sph)) = frontier (Trap lam n m)
  a_B : JordanDomain (Bas lam n m)
  a_T : JordanDomain (Trap lam n m)
  /-- (b): the inverse coordinates extend to homeomorphisms onto `B̄` and `T̄` -/
  b_Φ : ∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (Bas lam n m), ∀ z, (e z : Sph) = Φ z
  b_Ψ : ∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (Trap lam n m), ∀ v, (e v : Sph) = Ψ v
  b_R : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Rhat lam n m (Φ w) = Φ (w ^ n) ∧ Rhat lam n m (Ψ w) = Φ (w ^ m)
  /-- (c) -/
  c : frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' {c ∈ Crit lam n m | (R lam n m c : Sph) ∈ frontier (Bas lam n m)}
  c_or : frontier (Bas lam n m) ∩ frontier (Trap lam n m) = ∅ ∨ frontier (Bas lam n m) ∩ frontier (Trap lam n m) = (↑) '' Crit lam n m

theorem DiscMap.homeo {V : Set Sph} {Φ : ℂ → Sph} (D : DiscMap V Φ) (hi : InjOn Φ (Metric.closedBall 0 1)) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure V, ∀ z, (e z : Sph) = Φ z := by
  have hcs : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let e : Metric.closedBall (0 : ℂ) 1 → closure V := fun z => ⟨Φ z, D.closed_image ▸ ⟨z, z.2, rfl⟩⟩
  have he : Continuous e := (continuousOn_iff_continuous_domRestrict.1 D.cont).subtype_mk _
  have hb : Bijective e := by
    refine ⟨fun z w h => Subtype.ext (hi z.2 w.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    rw [← D.closed_image] at hx
    obtain ⟨z, hz, rfl⟩ := hx; exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hb) he, fun z => rfl⟩

theorem TwoCoords.theoremA {f X : ℂ → ℂ} {Φ Ψ : ℂ → Sph} (W : TwoCoords lam n m f X Φ Ψ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies) :
    TheoremAFull lam n m Φ Ψ := by
  have r := W.rayData hlam hn hm hS
  have h1 := Gasket.theoremA hn hm r
  have hβ := W.D.range_gam hlam hn hm
  have hτ := W.range_del hlam hn hm
  have iΦ := W.D.inj_closed hlam hn hm hS
  have iΨ := W.inj_Ψ hlam hn hm hS
  have DB := W.D.toDiscMap hlam hn hm
  exact ⟨⟨h1.1, hβ⟩, ⟨h1.2, hτ⟩, DB.jordan_domain iΦ, W.E.jordan_domain iΨ, DB.homeo iΦ, W.E.homeo iΨ,
    fun w hw => ⟨W.D.conj w hw, W.conj w hw⟩, theoremA_c r hlam hn hm hβ hτ, theoremA_dichotomy r hlam hn hm hβ hτ⟩

/-- **Theorem A** (Jordan curves), as in the article: no free critical value of `R` lies in `B`, and `β` is locally connected. -/
theorem theoremA_full (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hcv : NoCV lam n m)
    (hL : LocallyConnectedSpace (frontier (Bas lam n m))) : ∃ f X Φ Ψ, TwoCoords lam n m f X Φ Ψ ∧ TheoremAFull lam n m Φ Ψ := by
  obtain ⟨f, X, Φ, Ψ, W⟩ := lemma_2_4 hlam hn hm hB hC hcv hL
  exact ⟨f, X, Φ, Ψ, W, W.theoremA hlam hn hm hS⟩

end Gasket
