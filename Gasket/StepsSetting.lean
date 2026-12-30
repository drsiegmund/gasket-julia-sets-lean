import Gasket.BlocksRest
import Gasket.General
import Gasket.Pcf

/-!
# Step-level refinement of Section 2

Steps of the reasons in Section 2 of the article.
The names say where the sentence stands: `coordB_3` is the third step of the reason of the block "The coordinate of `B`".
-/

namespace Gasket.StepsSetting

open Complex Function Set Filter Topology
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-! ### Symmetry and critical points -/

/-- `R ∘ ρ = ρ^n ∘ R` and `R^k ∘ ρ = ρ^{n^k} ∘ R^k` -/
theorem sym (hN : n + m ≠ 0) (k : ℕ) (x : Sph) :
    Rhat lam n m (rot (omega (n + m)) x) = rot (omega (n + m) ^ n) (Rhat lam n m x) ∧
      (Rhat lam n m)^[k] (rot (omega (n + m)) x) = rot (omega (n + m) ^ n ^ k) ((Rhat lam n m)^[k] x) :=
  ⟨Rhat_rot (omega_ne_zero _) (omega_pow_self hN) x, Rhat_rot_iterate (omega_ne_zero _) (omega_pow_self hN) k x⟩

/-- the free critical points are the zeros of `R'` outside `0`, they are simple, and the critical values are `(N/m) c^n` -/
theorem crit_facts (hn : 2 ≤ n) (hm : 1 ≤ m) {z : ℂ} (hz : z ≠ 0) :
    (deriv (R lam n m) z = 0 ↔ z ^ (n + m) = m * lam / n) ∧
      (z ^ (n + m) = m * lam / n → deriv (deriv (R lam n m)) z ≠ 0 ∧ R lam n m z = ((n + m : ℕ) : ℂ) / m * z ^ n) :=
  ⟨deriv_eq_zero_iff (by omega) hz, fun h => ⟨(second_deriv hn hz h).2, crit_value (by omega) hm hz h⟩⟩

/-! ### Block "The coordinate of `B`" -/

/-- step 1: `R(z) = z^n (1 + λ z^{-N})` -/
theorem coordB_1 {z : ℂ} (hz : z ≠ 0) : R lam n m z = z ^ n * (1 + lam * (z ^ (n + m))⁻¹) := by
  have h1 := pow_ne_zero n hz; have h2 := pow_ne_zero m hz
  rw [R, pow_add]; field_simp

/-- step 3: let `g` be the inverse coordinate on `|w| > r`, continuous and injective with `g(∞) = ∞` and open image (written for a function on the sphere).
If `g(w_i) → x` with `|w_i| → r`, then `R^k(x)` is the limit of the points `g(w_i^{n^k})`, and it is not `∞`. -/
theorem coordB_3 {ι : Type*} {l : Filter ι} [l.NeBot] {f : Sph → Sph} (hf : Continuous f) {g : ℂ → Sph} {r : ℝ} (hr : 1 < r)
    (hconj : ∀ w : ℂ, r < ‖w‖ → f (g w) = g (w ^ n)) (hn : 1 ≤ n)
    (hinf : ∀ M : ℝ, r < M → ∃ U ∈ 𝓝 (∞ : Sph), ∀ w : ℂ, r < ‖w‖ → ‖w‖ < M → g w ∉ U)
    {w : ι → ℂ} (hw : ∀ i, r < ‖w i‖) (hlim : Tendsto (fun i => ‖w i‖) l (𝓝 r)) {x : Sph} (hx : Tendsto (fun i => g (w i)) l (𝓝 x)) (k : ℕ) :
    Tendsto (fun i => g (w i ^ n ^ k)) l (𝓝 (f^[k] x)) ∧ f^[k] x ≠ ∞ := by
  have hr0 : 0 < r := by linarith
  have hpow : ∀ (j : ℕ) (z : ℂ), r < ‖z‖ → r < ‖z ^ n ^ j‖ := fun j z hz => by
    rw [norm_pow]
    calc r < ‖z‖ := hz
      _ = ‖z‖ ^ 1 := (pow_one _).symm
      _ ≤ ‖z‖ ^ n ^ j := pow_le_pow_right₀ (by linarith) (Nat.one_le_pow _ _ (by omega))
  have h1 : ∀ (j : ℕ) (z : ℂ), r < ‖z‖ → f^[j] (g z) = g (z ^ n ^ j) := fun j => by
    induction j with
    | zero => intro z _; simp
    | succ j ih => intro z hz; rw [iterate_succ_apply', ih z hz, hconj _ (hpow j z hz), ← pow_mul, pow_succ]
  have h2 : Tendsto (fun i => g (w i ^ n ^ k)) l (𝓝 (f^[k] x)) :=
    (((hf.iterate k).tendsto x).comp hx).congr fun i => h1 k _ (hw i)
  refine ⟨h2, fun h => ?_⟩
  have h3 : r ≤ r ^ n ^ k := by
    calc r = r ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hr.le (Nat.one_le_pow _ _ (by omega))
  obtain ⟨U, hU, h4⟩ := hinf (r ^ n ^ k + 1) (by linarith)
  have h5 : Tendsto (fun i => ‖w i ^ n ^ k‖) l (𝓝 (r ^ n ^ k)) := (hlim.pow (n ^ k)).congr fun i => (norm_pow _ _).symm
  rw [h] at h2
  obtain ⟨i, h6, h7⟩ := ((h5.eventually (gt_mem_nhds (by linarith : r ^ n ^ k < r ^ n ^ k + 1))).and (h2.eventually hU)).exists
  exact h4 _ (hpow k _ (hw i)) h6 h7

/-- step 4: a critical point `x ∈ B` which is not `0` or `∞` is a free critical point with its critical value in `B` -/
theorem coordB_4 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc : c ∈ Crit lam n m) (hB : (c : Sph) ∈ Bas lam n m) : (R lam n m c : Sph) ∈ Bas lam n m := by
  rw [← Rhat_coe (crit_ne_zero hlam (by omega) hm hc)]
  exact (preimage_Bas hlam hn hm ▸ Or.inl hB : (c : Sph) ∈ Rhat lam n m ⁻¹' Bas lam n m)

/-- step 5: `R` on `B` is conjugate to a power map; so `∞` is the only preimage of `∞` in `B`, and `0 ∉ B` -/
theorem coordB_5 {f : ℂ → ℂ} (F : OpenCoord lam n m f) (hn : 2 ≤ n) {x : Sph} (hx : x ∈ Bas lam n m) (h : Rhat lam n m x = ∞) : x = ∞ := by
  rw [← F.img] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have h1 : z ^ n ∈ Metric.ball (0 : ℂ) 1 := OpenCoord.pow_ball (m := n) (by omega) hz
  have h3 := F.conj z hz
  dsimp only at h ⊢
  rw [h] at h3
  have h4 : ((f (z ^ n) : ℂ) : Sph) = ((0 : ℂ) : Sph) := rcp.injective (h3.symm.trans rcp_zero.symm)
  have h5 : f (z ^ n) = f 0 := (coe_injective h4).trans F.zero.symm
  have h6 := F.inj h1 (by simp) h5
  rw [pow_eq_zero_iff (by omega)] at h6
  rw [h6, F.zero, rcp_zero]

/-! ### Lemma 2.1, Block "The preimage of `B`" -/

/-- step 1: `T ≠ B`, and different components are disjoint -/
theorem twopre_1 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h0 : ((0 : ℂ) : Sph) ∉ Bas lam n m) : Disjoint (Trap lam n m) (Bas lam n m) :=
  trap_bas_disjoint hlam hn hm h0

/-- steps 2 and 3: the only points over `∞` are `0` and `∞`, and `R^{-1}(B) = B ∪ T` -/
theorem twopre_3 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (∀ x, Rhat lam n m x = ∞ → x = ∞ ∨ x = ((0 : ℂ) : Sph)) ∧ Rhat lam n m ⁻¹' Bas lam n m = Bas lam n m ∪ Trap lam n m :=
  ⟨fun _ h => Rhat_eq_infty h, preimage_Bas hlam hn hm⟩

/-- step 4: every point `y ≠ ∞` of `B` has exactly `n` preimages in `B` -/
theorem twopre_4 (hlam : lam ≠ 0) {f : ℂ → ℂ} (F : OpenCoord lam n m f) (hn : 2 ≤ n) (hm : 1 ≤ m) {y : Sph} (hy : y ∈ Bas lam n m) (h : y ≠ ∞) :
    {x ∈ Bas lam n m | Rhat lam n m x = y}.ncard = n := by
  rw [← F.img] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hz0 : z ≠ 0 := by rintro rfl; exact h (by dsimp only; rw [F.zero, rcp_zero])
  have hn0 : n ≠ 0 := by omega
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hn0)
  have hw0 : w ≠ 0 := by rintro rfl; exact hz0 (by rw [← hw, zero_pow hn0])
  have hball : ∀ u : ℂ, u ^ n = z → u ∈ Metric.ball (0 : ℂ) 1 := fun u hu => by
    rw [mem_b] at hz ⊢
    by_contra h1
    have := one_le_pow₀ (n := n) (not_lt.1 h1)
    rw [← norm_pow, hu] at this; linarith
  have e : {x ∈ Bas lam n m | Rhat lam n m x = rcp (f z)} = (fun u => rcp (f u)) '' (rts n w : Set ℂ) := by
    ext x; constructor
    · rintro ⟨hx, hR⟩
      rw [← F.img] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      refine ⟨u, ?_, rfl⟩
      rw [F.conj u hu] at hR
      have := F.inj (OpenCoord.pow_ball (m := n) (by omega) hu) hz (coe_injective (rcp.injective hR))
      exact Finset.mem_coe.2 ((mem_rts (by omega) hw0).2 (this.trans hw.symm))
    · rintro ⟨u, hu, rfl⟩
      have h1 : u ^ n = z := ((mem_rts (by omega) hw0).1 (Finset.mem_coe.1 hu)).trans hw
      exact ⟨F.val_mem hlam hn hm (hball u h1), by rw [F.conj u (hball u h1), h1]⟩
  dsimp only
  rw [e, InjOn.ncard_image, ncard_coe_finset, card_rts (by omega) hw0]
  intro u hu v hv huv
  have h1 : u ^ n = z := ((mem_rts (by omega) hw0).1 (Finset.mem_coe.1 hu)).trans hw
  have h2 : v ^ n = z := ((mem_rts (by omega) hw0).1 (Finset.mem_coe.1 hv)).trans hw
  exact F.inj (hball u h1) (hball v h2) (coe_injective (rcp.injective huv))

/-! ### Block "The coordinate of `T`", last equation -/

/-- step 4: `(χ ∘ ρ)^m = ω^n χ^m`, from `χ^m = φ ∘ R` and `φ ∘ ρ = ω φ` -/
theorem coordT_4 {χ φ : ℂ → ℂ} {ω : ℂ} {z : ℂ} (hR : R lam n m (ω * z) = ω ^ n * R lam n m z) (h1 : ∀ z, χ z ^ m = φ (R lam n m z))
    (h2 : ∀ (k : ℕ) (y : ℂ), φ (ω ^ k * y) = ω ^ k * φ y) : χ (ω * z) ^ m = ω ^ n * χ z ^ m := by
  rw [h1, hR, h2, ← h1]

/-- step 5: a continuous function whose `m`-th power is constant is constant on a connected set -/
theorem coordT_5 {α : Type*} [TopologicalSpace α] [PreconnectedSpace α] (hm : 1 ≤ m) {f : α → ℂ} (hf : Continuous f) (h : ∀ x, f x ^ m = 1) (x y : α) : f x = f y :=
  root_const hm hf h x y

/-- step 7: if `h` is holomorphic near `0` except at `0` and `h^m → λ ≠ 0`, then `h` is bounded, hence has a limit `a`, and `a^m = λ`, `a ≠ 0` -/
theorem coordT_7 (hlam : lam ≠ 0) (hm : 1 ≤ m) {h : ℂ → ℂ} (hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ h z)
    (hl : Tendsto (fun z => h z ^ m) (𝓝[≠] 0) (𝓝 lam)) : ∃ a, a ≠ 0 ∧ a ^ m = lam ∧ Tendsto h (𝓝[≠] 0) (𝓝 a) := by
  have hm0 : m ≠ 0 := by omega
  have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖h z‖ ≤ ‖lam‖ + 1 + 1 := by
    filter_upwards [hl.norm.eventually (gt_mem_nhds (by linarith : ‖lam‖ < ‖lam‖ + 1))] with z hz
    by_contra h1
    have h2 : 1 ≤ ‖h z‖ := by linarith [not_le.1 h1, norm_nonneg lam]
    have h3 := pow_le_pow_right₀ h2 hm
    rw [pow_one] at h3; rw [norm_pow] at hz; linarith [not_le.1 h1]
  have h1 := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    (f := h) (c := 0) hd ⟨‖lam‖ + 1 + 1 + ‖h 0‖, by
      rw [eventually_map]; filter_upwards [hb] with z hz
      exact (norm_sub_le _ _).trans (by linarith)⟩
  have h2 := tendsto_nhds_unique (h1.pow m) hl
  exact ⟨_, fun h0 => hlam (by rw [← h2, h0, zero_pow hm0]), h2, h1⟩

/-- step 8: if `z χ(z) → a ≠ 0` and `χ(ωz) = u χ(z)` near `0`, then `u = ω⁻¹` -/
theorem coordT_8 {χ : ℂ → ℂ} {a u ω : ℂ} (hω : ω ≠ 0) (ha : a ≠ 0) (hl : Tendsto (fun z => z * χ z) (𝓝[≠] 0) (𝓝 a))
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), χ (ω * z) = u * χ z) : u = ω⁻¹ := by
  have h1 : Tendsto (fun z : ℂ => ω * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => ω * z) (𝓝 0) (𝓝 (ω * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using mul_ne_zero hω hz
  have h2 := hl.comp h1
  have h3 : Tendsto (fun z => (ω * u) * (z * χ z)) (𝓝[≠] 0) (𝓝 a) := by
    refine h2.congr' ?_
    filter_upwards [h] with z hz
    change ω * z * χ (ω * z) = _; rw [hz]; ring
  have h4 := tendsto_nhds_unique h3 (hl.const_mul (ω * u))
  have h5 : ω * u = 1 := by
    have : (ω * u - 1) * a = 0 := by linear_combination -h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ha)
  exact eq_inv_of_mul_eq_one_right h5

/-! ### Lemma "Boundary extension" -/

section ext
variable {Q : Sph → Sph} {D : ℂ → ℝ → Set ℂ}

/-- steps 1 and 2: a decreasing intersection of nonempty compact connected sets in the sphere is compact and connected -/
theorem ext_1 {C : ℕ → Set Sph} (h1 : Antitone C) (h2 : ∀ i, IsClosed (C i)) (h3 : ∀ i, IsConnected (C i)) : IsCompact (⋂ i, C i) ∧ IsConnected (⋂ i, C i) :=
  by
  refine ⟨(isClosed_iInter h2).isCompact, ?_, ?_⟩
  · exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C (fun i => h1 (Nat.le_succ i)) (fun i => (h3 i).nonempty) (h2 0).isCompact h2
  · rw [isPreconnected_closed_iff]
    intro s t hs ht hst hs1 ht1
    -- if the intersection split into two closed parts, some `C i` would split
    by_contra hcon
    have hdis : Disjoint ((⋂ i, C i) ∩ s) ((⋂ i, C i) ∩ t) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      rintro ⟨x, hx, hx'⟩; exact hcon ⟨x, hx.1, hx.2, hx'.2⟩
    have hc := isClosed_iInter h2
    obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hc.inter hs).isCompact (hc.inter ht).isCompact hdis
    have hsub : ⋂ i, C i ⊆ U ∪ V := fun x hx => (hst hx).elim (fun h => Or.inl (hsU ⟨hx, h⟩)) fun h => Or.inr (htV ⟨hx, h⟩)
    obtain ⟨i, hi⟩ : ∃ i, C i ⊆ U ∪ V := by
      by_contra hno; push Not at hno
      have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i => C i \ (U ∪ V))
        (fun i => sdiff_subset_sdiff_left (h1 (Nat.le_succ i))) (fun i => by
          obtain ⟨x, hx, hx'⟩ := not_subset.1 (hno i); exact ⟨x, hx, hx'⟩) ((h2 0).sdiff (hU.union hV)).isCompact fun i => (h2 i).sdiff (hU.union hV)
      obtain ⟨x, hx⟩ := this
      exact (mem_iInter.1 hx 0).2 (hsub (mem_iInter.2 fun i => (mem_iInter.1 hx i).1))
    obtain ⟨x, hx, hxs⟩ := hs1
    obtain ⟨y, hy, hyt⟩ := ht1
    obtain ⟨z, -, hz, hz'⟩ := (h3 i).isPreconnected U V hU hV hi ⟨x, mem_iInter.1 hx i, hsU ⟨hx, hxs⟩⟩ ⟨y, mem_iInter.1 hy i, htV ⟨hy, hyt⟩⟩
    exact disjoint_left.1 hUV hz hz'

/-- step 4: a connected subset of a finite set is a single point -/
theorem ext_4 {C F : Set Sph} (hC : IsConnected C) (hF : F.Finite) (h : C ⊆ F) : ∃ x, C = {x} := by
  obtain ⟨x, hx⟩ := hC.nonempty
  exact ⟨x, (hC.isPreconnected.isDiscrete_iff_subsingleton.1 (hF.subset h).isDiscrete).eq_singleton_of_mem hx⟩

end ext

/-! ### MS maps -/

/-- If `Crit ⊆ J`, no free critical point is periodic. -/
theorem not_periodic (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hJ : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m) {c : ℂ} (hc : c ∈ Crit lam n m) {k : ℕ} (hk : 1 ≤ k) :
    (Rhat lam n m)^[k] (c : Sph) ≠ (c : Sph) := lemma_2_8 hlam (by omega) hm hJ hc hc hk

/-- By the symmetry it suffices to look at one free critical point: if its orbit is finite, the orbits of all free critical points are finite. -/
theorem ms_one (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {c c' : ℂ} (hc : c ∈ Crit lam n m) (hc' : c' ∈ Crit lam n m)
    (h : (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite) : (range fun k => (Rhat lam n m)^[k] (c' : Sph)).Finite := by
  have hN : n + m ≠ 0 := by omega
  have hc0 := crit_ne_zero hlam (by omega) hm hc
  have hu : (c' / c) ^ (n + m) = 1 := by rw [div_pow, show c' ^ (n + m) = _ from hc', show c ^ (n + m) = _ from hc, div_self]; rw [← show c ^ (n + m) = _ from hc]; exact pow_ne_zero _ hc0
  have hu0 : c' / c ≠ 0 := fun h0 => by rw [h0, zero_pow hN] at hu; exact zero_ne_one hu
  have hfin : {u : ℂ | u ^ (n + m) = 1}.Finite :=
    ((Polynomial.nthRoots (n + m) (1 : ℂ)).toFinset.finite_toSet).subset fun u hu => by
      simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hN)] using hu
  refine ((hfin.prod h).image fun p => rot p.1 p.2).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨((c' / c) ^ n ^ k, (Rhat lam n m)^[k] (c : Sph)), ⟨?_, ⟨k, rfl⟩⟩, ?_⟩
  · change ((c' / c) ^ n ^ k) ^ (n + m) = 1; rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]
  · dsimp only; rw [← Rhat_rot_iterate hu0 hu, rot_coe, div_mul_cancel₀ _ hc0]

/-! ### Lemma "No critical relations" -/

/-- step 1: if `R^k(c) = c'`, then `R^k` maps `Crit` into itself -/
theorem norel_1 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {c c' : ℂ} (hc : c ∈ Crit lam n m) (hc' : c' ∈ Crit lam n m) {k : ℕ}
    (h : (Rhat lam n m)^[k] (c : Sph) = (c' : Sph)) {e : ℂ} (he : e ∈ Crit lam n m) : ∃ e' ∈ Crit lam n m, (Rhat lam n m)^[k] (e : Sph) = (e' : Sph) := by
  have hN : n + m ≠ 0 := by omega
  have hc0 := crit_ne_zero hlam (by omega) hm hc
  have hu : (e / c) ^ (n + m) = 1 := by rw [div_pow, show e ^ (n + m) = _ from he, show c ^ (n + m) = _ from hc, div_self]; rw [← show c ^ (n + m) = _ from hc]; exact pow_ne_zero _ hc0
  have hu0 : e / c ≠ 0 := fun h0 => by rw [h0, zero_pow hN] at hu; exact zero_ne_one hu
  refine ⟨(e / c) ^ n ^ k * c', ?_, ?_⟩
  · change ((e / c) ^ n ^ k * c') ^ (n + m) = _
    rw [mul_pow, ← pow_mul, mul_comm (n ^ k), pow_mul, hu, one_pow, one_mul]; exact hc'
  · have := Rhat_rot_iterate (lam := lam) hu0 hu k (c : Sph)
    rw [rot_coe, div_mul_cancel₀ _ hc0, h, rot_coe] at this; exact this

/-- step 2: a map of a finite nonempty set into itself has a periodic point -/
theorem norel_2 {α : Type*} {s : Set α} (hs : s.Finite) (hne : s.Nonempty) {f : α → α} (hf : MapsTo f s s) : ∃ x ∈ s, ∃ j ≥ 1, f^[j] x = x := by
  obtain ⟨x, hx⟩ := hne
  have h1 : ∀ i, f^[i] x ∈ s := fun i => hf.iterate i hx
  obtain ⟨i, j, hij, h2⟩ : ∃ i j, i < j ∧ f^[i] x = f^[j] x := by
    by_contra hcon; push Not at hcon
    have hinj : Injective fun i => f^[i] x := fun i j h => by
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (hcon i j h')
      · exact h'
      · exact absurd h.symm (hcon j i h')
    exact infinite_of_injective_forall_mem hinj h1 hs
  refine ⟨f^[i] x, h1 i, j - i, by omega, ?_⟩
  rw [← iterate_add_apply, show j - i + i = j by omega, h2]

/-- step 4: the sets `R^{-k}(Crit)` are pairwise disjoint -/
theorem norel_4 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hJ : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m) {k l : ℕ} (hkl : k < l) :
    Disjoint ((Rhat lam n m)^[k] ⁻¹' ((↑) '' Crit lam n m)) ((Rhat lam n m)^[l] ⁻¹' ((↑) '' Crit lam n m)) := by
  rw [disjoint_left]
  rintro x ⟨c, hc, h1⟩ ⟨c', hc', h2⟩
  refine lemma_2_8 hlam (by omega) hm hJ hc hc' (k := l - k) (by omega) ?_
  rw [h1, h2, ← iterate_add_apply, show l - k + k = l by omega]

end Gasket.StepsSetting
