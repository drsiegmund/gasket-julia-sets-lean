import Gasket.CutTwo
import Gasket.Landing

/-!
# Proposition 5.6 (the pieces shrink) for MS maps, from Mañé's theorem

As in the article: `β` is covered by finitely many arcs, each in a neighbourhood from Mañé's theorem; the image `G_w` of each arc is
connected and lies in a preimage of the neighbourhood, so it is small; hence `G_w(β)` is small; and the piece bounded by `G_w(β)` lies in
every disc which contains `G_w(β)`.
-/

namespace Gasket

open Complex Function Set Filter Topology Polynomial
open GasketSystem hiding X
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-- a bounded set lies in every disc which contains its boundary -/
theorem subset_ball_of_frontier {K : Set ℂ} (hb : Bornology.IsBounded K) {p : ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : frontier K ⊆ Metric.closedBall p ε) : K ⊆ Metric.closedBall p ε := by
  have hA : IsPreconnected {z : ℂ | ε < ‖z - p‖} := by
    have h1 : IsPreconnected {z : ℂ | ε < ‖z‖} := by
      have h3 : {z : ℂ | ε < ‖z‖} = Complex.exp '' {w : ℂ | Real.log ε < w.re} := by
        ext z; constructor
        · intro hz
          have hz' : ε < ‖z‖ := hz
          have hz0 : z ≠ 0 := norm_pos_iff.1 (hε.trans hz')
          exact ⟨Complex.log z, by change Real.log ε < (Complex.log z).re; rw [Complex.log_re]; exact Real.log_lt_log hε hz', Complex.exp_log hz0⟩
        · rintro ⟨w, hw, rfl⟩
          change ε < ‖Complex.exp w‖
          rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp hε]; exact hw
      rw [h3]
      exact ((convex_halfSpace_gt (f := Complex.re) ⟨Complex.add_re, fun c x => by simp⟩ (Real.log ε)).isPreconnected).image _ Complex.continuous_exp.continuousOn
    have h4 : {z : ℂ | ε < ‖z - p‖} = (fun z => z + p) '' {z : ℂ | ε < ‖z‖} := by
      ext z; constructor
      · intro hz; exact ⟨z - p, hz, sub_add_cancel _ _⟩
      · rintro ⟨w, hw, rfl⟩; change ε < ‖w + p - p‖; rw [add_sub_cancel_right]; exact hw
    rw [h4]; exact h1.image _ (continuous_id.add continuous_const).continuousOn
  intro z hz
  by_contra hzp
  have hzA : z ∈ {z : ℂ | ε < ‖z - p‖} := by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hzp; exact hzp
  have hsub : {z : ℂ | ε < ‖z - p‖} ⊆ interior K := by
    refine hA.subset_of_closure_inter_subset isOpen_interior ?_ ?_
    · refine ⟨z, hzA, ?_⟩
      by_contra hi
      have := h ⟨subset_closure hz, hi⟩
      exact hzp this
    · rintro w ⟨hw1, hw2⟩
      by_contra hi
      have h5 := h ⟨closure_mono interior_subset hw1, hi⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at h5
      exact absurd hw2 (not_lt.2 h5)
  obtain ⟨r, hr⟩ := hb.subset_closedBall p
  have hw : p + ((max r ε + 1 : ℝ) : ℂ) ∈ {z : ℂ | ε < ‖z - p‖} := by
    change ε < ‖_‖
    rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith [le_max_right r ε])]; linarith [le_max_right r ε]
  have h6 := hr (interior_subset (hsub hw))
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith [le_max_right r ε])] at h6
  linarith [le_max_left r ε]

namespace Sectors

variable {Φ : ℂ → Sph} [NeZero (n + m)] {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
include T D hlam hn hm

theorem R_BrS (w : List (ZMod (n + m))) {x : Sph} (hx : x ∉ Bas lam n m) : (Rhat lam n m)^[w.length] (BrS b w x) = x := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.length_cons, iterate_succ_apply, BrS, R_brS T.toBranches j (BrS_off T.toBranches hlam hn hm w hx), ih]

omit D in
include hG in
/-- the piece `S̄_w` has its boundary in `G_w(β)` -/
theorem piece_frontier (w : List (ZMod (n + m))) :
    IsClosed (BrS b w '' (Bas lam n m)ᶜ) ∧ IsOpen (BrS b w '' (closure (Bas lam n m))ᶜ) := by
  have hBo := isOpen_Bas hlam hn hm
  have hT := T.toBranches
  refine ⟨((hBo.isClosed_compl.isCompact).image_of_continuousOn (BrS_cont hT hlam hn hm w)).isClosed, ?_⟩
  have hcl : ∀ x, x ∉ closure (Bas lam n m) → x ∉ Bas lam n m ∧ x ∉ frontier (Bas lam n m) := fun x hx =>
    ⟨fun h => hx (subset_closure h), fun h => hx (frontier_subset_closure h)⟩
  have hcl' : ∀ x, x ∉ Bas lam n m → x ∉ frontier (Bas lam n m) → x ∉ closure (Bas lam n m) := fun x h1 h2 h => by
    rw [hBo.frontier_eq] at h2; exact h2 ⟨h, h1⟩
  have hinv : ∀ w : List (ZMod (n + m)), ∀ x, x ∉ closure (Bas lam n m) → BrS b w x ∉ closure (Bas lam n m) := by
    intro w x hx
    induction w with
    | nil => exact hx
    | cons j w ih =>
      obtain ⟨h1, h2⟩ := hcl _ ih
      refine hcl' _ (brS_off hT hlam hn hm j h1) fun h => h2 ?_
      have h3 := (preimage_frontier_Bas hlam hn hm _).2 (Or.inl h)
      change Rhat lam n m (brS b j (BrS b w x)) ∈ frontier (Bas lam n m) at h3
      rwa [R_brS hT j h1] at h3
  induction w with
  | nil => change IsOpen ((fun x => x) '' _); rw [image_id']; exact isClosed_closure.isOpen_compl
  | cons j w ih =>
    have : BrS b (j :: w) '' (closure (Bas lam n m))ᶜ = brS b j '' (BrS b w '' (closure (Bas lam n m))ᶜ) := by rw [image_image]; rfl
    rw [this]
    refine brS_open hT hlam hn hm hG j ih ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact (hcl _ (hinv w x hx)).2
    · rintro _ ⟨x, hx, rfl⟩; exact (hcl _ (hinv w x hx)).1

omit T [NeZero (n + m)] in
/-- finitely many arcs, each in one of the given neighbourhoods -/
theorem finite_arcs {U : UnitAddCircle → Set Sph} (hU : ∀ θ, U θ ∈ 𝓝 (gam Φ θ : Sph)) : ∃ M : ℕ, 0 < M ∧ ∀ i : ℕ, i < M → ∃ θ, ∀ s ∈ Icc ((i : ℝ) / M) ((i + 1) / M), (gam Φ (s : UnitAddCircle) : Sph) ∈ U θ := by
  have hc : Continuous fun s : ℝ => (gam Φ (s : UnitAddCircle) : Sph) :=
    continuous_coe.comp ((D.gam_cont hlam hn hm).comp (AddCircle.continuous_mk' 1))
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1) (c := fun θ : UnitAddCircle => (fun s : ℝ => (gam Φ (s : UnitAddCircle) : Sph)) ⁻¹' interior (U θ))
    isCompact_Icc (fun θ => isOpen_interior.preimage hc) (fun s _ => mem_iUnion.2 ⟨(s : UnitAddCircle), mem_interior_iff_mem_nhds.2 (hU _)⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 1 / δ).trans hM
  refine ⟨M, by exact_mod_cast hM0, fun i hi => ?_⟩
  have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
  obtain ⟨θ, hθ⟩ := h ((i : ℝ) / M) ⟨by positivity, by rw [div_le_one hM0]; linarith⟩
  refine ⟨θ, fun s hs => interior_subset (hθ ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
  have h1 : ((i : ℝ) + 1) / M - i / M = 1 / M := by rw [← sub_div]; congr 1; ring
  have h2 : 1 / (M : ℝ) < δ := by rw [div_lt_iff₀ hM0]; rw [div_lt_iff₀ hδ] at hM; linarith
  linarith [hs.2]

set_option maxHeartbeats 800000 in
include hG in
/-- **Proposition 5.6**, metric form: the pieces `S̄_w` are small -/
theorem small_pieces {U : UnitAddCircle → Set Sph} (hU : ∀ θ, U θ ∈ 𝓝 (gam Φ θ : Sph))
    (hUV : ∀ θ, ∀ V ∈ 𝓝ˢ (diagonal Sph), ∃ k₀, ∀ k ≥ k₀, ∀ C ⊆ (Rhat lam n m)^[k] ⁻¹' U θ, IsPreconnected C → C ×ˢ C ⊆ V)
    {ε : ℝ} (hε : 0 < ε) : ∃ k, ∀ w : List (ZMod (n + m)), w.length = k → ∃ p : ℂ, ∀ y ∉ Bas lam n m, ‖low (BrS b w y) - p‖ ≤ ε / 3 := by
  have hT := T.toBranches
  have hBo := isOpen_Bas hlam hn hm
  obtain ⟨M, hM0, hMa⟩ := finite_arcs D hlam hn hm hU
  choose! θs hθs using hMa
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  -- everything lies in a bounded part of the plane
  obtain ⟨ρ, hρ, hρB⟩ := exists_nbInf_subset hBo (mem_connectedComponentIn infty_mem_basin)
  have hbd : ∀ x : Sph, x ∉ Bas lam n m → (low x : Sph) = x ∧ ‖low x‖ ≤ ρ := fun x hx => by
    obtain ⟨-, h2⟩ := low_KC hx
    refine ⟨h2, not_lt.1 fun h => hx (hρB ?_)⟩
    rw [← h2]; exact coe_mem_nbInf.2 h
  -- the neighbourhood of the diagonal
  set η := ε / 3 / M with hη
  have hη0 : 0 < η := by positivity
  let Bad : Set (Sph × Sph) := (fun p : ℂ × ℂ => ((p.1 : Sph), (p.2 : Sph))) '' ((Metric.closedBall 0 ρ ×ˢ Metric.closedBall 0 ρ) ∩ {p | η ≤ ‖p.1 - p.2‖})
  have hBadc : IsClosed Bad := by
    refine (IsCompact.image ?_ ?_).isClosed
    · exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
        (isClosed_le continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd)))
    · exact (continuous_coe.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd)
  have hV : Badᶜ ∈ 𝓝ˢ (diagonal Sph) := by
    refine hBadc.isOpen_compl.mem_nhdsSet.2 ?_
    rintro ⟨p, q⟩ hpq ⟨⟨z, w⟩, ⟨-, hzw⟩, h⟩
    have hpq : p = q := hpq
    rw [Prod.mk.injEq] at h
    have h1 : z = w := coe_injective (h.1.trans (hpq.trans h.2.symm))
    have hzw : η ≤ ‖z - w‖ := hzw
    rw [h1, sub_self, norm_zero] at hzw; linarith
  choose k₀ hk₀ using fun θ => hUV θ _ hV
  obtain ⟨k, hk⟩ : ∃ k, ∀ i < M, k₀ (θs i) ≤ k :=
    ⟨(Finset.range M).sup fun i => k₀ (θs i), fun i hi => Finset.le_sup (f := fun i => k₀ (θs i)) (Finset.mem_range.2 hi)⟩
  refine ⟨k, fun w hw => ?_⟩
  have hγoff : ∀ θ, (gam Φ θ : Sph) ∉ Bas lam n m := fun θ => D.gam_K hlam hn hm θ
  let F : ℝ → ℂ := fun s => low (BrS b w (gam Φ (s : UnitAddCircle)))
  have hFoff : ∀ s : ℝ, BrS b w (gam Φ (s : UnitAddCircle)) ∉ Bas lam n m := fun s => BrS_off hT hlam hn hm w (hγoff _)
  have hcG : Continuous fun s : ℝ => BrS b w (gam Φ (s : UnitAddCircle)) :=
    (BrS_cont hT hlam hn hm w).comp_continuous (continuous_coe.comp ((D.gam_cont hlam hn hm).comp (AddCircle.continuous_mk' 1))) fun s => hγoff _
  -- one arc
  have harc : ∀ i < M, ∀ s ∈ Icc ((i : ℝ) / M) ((i + 1) / M), ‖F s - F (i / M)‖ < η := by
    intro i hi s hs
    have h1 := hk₀ (θs i) k (hk i hi) ((fun s : ℝ => BrS b w (gam Φ (s : UnitAddCircle))) '' Icc ((i : ℝ) / M) ((i + 1) / M)) (by
        rintro _ ⟨t, ht, rfl⟩
        change (Rhat lam n m)^[k] _ ∈ U (θs i)
        rw [← hw, T.R_BrS D hlam hn hm w (hγoff _)]; exact hθs i hi t ht) (isPreconnected_Icc.image _ hcG.continuousOn)
    have h2 : (i : ℝ) / M ∈ Icc ((i : ℝ) / M) ((i + 1) / M) := ⟨le_rfl, by gcongr; linarith⟩
    have h3 := @h1 (BrS b w (gam Φ (s : UnitAddCircle)), BrS b w (gam Φ ((i / M : ℝ) : UnitAddCircle))) ⟨⟨s, hs, rfl⟩, ⟨_, h2, rfl⟩⟩
    by_contra h4
    obtain ⟨a1, a2⟩ := hbd _ (hFoff s)
    obtain ⟨a3, a4⟩ := hbd _ (hFoff (i / M))
    exact h3 ⟨(F s, F (i / M)), ⟨⟨by simpa using a2, by simpa using a4⟩, not_lt.1 h4⟩, by
      change ((low _ : Sph), (low _ : Sph)) = _; rw [a1, a3]⟩
  have hnode : ∀ i ≤ M, ‖F (i / M) - F 0‖ ≤ i * η := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := harc i (by omega) (((i + 1 : ℕ) : ℝ) / M) ⟨by push_cast; gcongr; linarith, by push_cast; exact le_rfl⟩
      calc _ = ‖(F (((i + 1 : ℕ) : ℝ) / M) - F (i / M)) + (F (i / M) - F 0)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ η + i * η := add_le_add h1.le (ih (by omega))
        _ = _ := by push_cast; ring
  have hcurve : ∀ s ∈ Icc (0 : ℝ) 1, ‖F s - F 0‖ ≤ ε / 3 := by
    intro s hs
    have h9 : (M : ℝ) * η = ε / 3 := by rw [hη]; field_simp
    rcases hs.2.lt_or_eq with h1 | h1
    · have h2 : ⌊s * M⌋₊ < M := by
        rw [Nat.floor_lt (mul_nonneg hs.1 hM0'.le)]; nlinarith
      have h3 := harc _ h2 s ⟨by rw [div_le_iff₀ hM0']; exact Nat.floor_le (mul_nonneg hs.1 hM0'.le), by
        rw [le_div_iff₀ hM0']; exact (Nat.lt_floor_add_one _).le⟩
      have h5 : ((⌊s * M⌋₊ : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast h2
      calc _ = ‖(F s - F ((⌊s * M⌋₊ : ℕ) / M)) + (F ((⌊s * M⌋₊ : ℕ) / M) - F 0)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ η + (⌊s * M⌋₊ : ℕ) * η := add_le_add h3.le (hnode _ h2.le)
        _ = ((⌊s * M⌋₊ : ℕ) + 1) * η := by ring
        _ ≤ M * η := by gcongr
        _ = _ := h9
    · have h2 := hnode M le_rfl
      rw [div_self hM0'.ne', h9] at h2; rw [h1]; exact h2
  -- the piece
  obtain ⟨hcl, hop⟩ := T.piece_frontier hlam hn hm hG w
  let K : Set ℂ := ((↑) : ℂ → Sph) ⁻¹' (BrS b w '' (Bas lam n m)ᶜ)
  have hKb : Bornology.IsBounded K := by
    refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ρ) |>.subset ?_
    rintro z ⟨y, hy, hz⟩
    have := (hbd _ (BrS_off hT hlam hn hm w hy)).2
    rw [hz, low_coe] at this; simpa using this
  have hKf : frontier K ⊆ Metric.closedBall (F 0) (ε / 3) := by
    rintro z hz
    have hKcl : IsClosed K := hcl.preimage continuous_coe
    have hzK : z ∈ K := hKcl.closure_eq ▸ hz.1
    obtain ⟨y, hy, hyz⟩ := hzK
    by_cases hyc : y ∈ closure (Bas lam n m)
    · have hyf : y ∈ frontier (Bas lam n m) := by rw [hBo.frontier_eq]; exact ⟨hyc, hy⟩
      rw [← D.range_gam hlam hn hm] at hyf
      obtain ⟨θ, rfl⟩ := hyf
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) (0 + 1), (s : UnitAddCircle) = θ := by
        have := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm ▸ mem_univ θ; exact this
      have h1 : z = F s := by change z = low (BrS b w _); rw [hyz, low_coe]
      rw [Metric.mem_closedBall, dist_eq_norm, h1]; exact hcurve s (by simpa using hs)
    · exfalso
      refine hz.2 (mem_interior.2 ⟨((↑) : ℂ → Sph) ⁻¹' (BrS b w '' (closure (Bas lam n m))ᶜ), ?_, hop.preimage continuous_coe, ⟨y, hyc, hyz⟩⟩)
      exact preimage_mono (image_mono (compl_subset_compl.2 subset_closure))
  have hKs := subset_ball_of_frontier hKb (by positivity) hKf
  refine ⟨F 0, fun y hy => ?_⟩
  have h1 : low (BrS b w y) ∈ K := ⟨y, hy, ((hbd _ (BrS_off hT hlam hn hm w hy)).1).symm⟩
  have := hKs h1
  rwa [Metric.mem_closedBall, dist_eq_norm] at this

/-- **Proposition 5.6** for MS maps -/
theorem shrink (hM : Mane) (hNI : NoIndifferent) (hfin : ∀ c ∈ Crit lam n m, (range fun k => (Rhat lam n m)^[k] (c : Sph)).Finite) :
    (T.input D hlam hn hm hS hG).Shrink hlam hn hm := by
  choose U hU hUV using fun θ => mane_pt hlam hn hm hG hM hNI hfin (D.range_gam hlam hn hm ▸ ⟨θ, rfl⟩ : (gam Φ θ : Sph) ∈ frontier (Bas lam n m))
  intro x O hO
  obtain ⟨ε, hε, hεO⟩ : ∃ ε > 0, ∀ y : Julia lam n m, ‖low y - low x‖ < ε → y ∈ O := by
    obtain ⟨O', hO', hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hO
    have hx := julia_K D hlam hn hm x.2
    have h1 : ((↑) : ℂ → Sph) ⁻¹' O' ∈ 𝓝 (low x) := continuous_coe.continuousAt (by rw [hx.2]; exact hO')
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨ε, hε, fun y hy => hsub ?_⟩
    have h3 := h2 (show low (y : Sph) ∈ Metric.ball (low x) ε by rw [Metric.mem_ball, dist_eq_norm]; exact hy)
    change ((low (y : Sph) : ℂ) : Sph) ∈ O' at h3
    rw [(julia_K D hlam hn hm y.2).2] at h3; exact h3
  obtain ⟨k, hk⟩ := T.small_pieces D hlam hn hm hG hU hUV hε
  refine ⟨k, fun w hw hxw => ?_⟩
  obtain ⟨p, hp⟩ := hk w hw
  have hpiece : ∀ y ∈ range (((T.input D hlam hn hm hS hG).sys hlam hn hm).G w), ‖low (y : Sph) - p‖ ≤ ε / 3 := by
    rintro _ ⟨y, rfl⟩
    rw [T.coe_G D hlam hn hm hS hG]
    exact hp y fun h => basin_J (connectedComponentIn_subset _ _ h) hlam hn hm y.2
  intro y hy
  refine hεO y ?_
  calc _ = ‖(low (y : Sph) - p) - (low (x : Sph) - p)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add (hpiece y hy) (hpiece x hxw)
    _ < ε := by linarith

end Sectors

end Gasket
