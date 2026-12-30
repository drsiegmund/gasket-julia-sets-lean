import Gasket.Textbook
import Gasket.Angles

/-!
# Lemma 3.2 (rays do not cross), from the Schoenflies theorem

`DiscCoord lam n m Φ`: the inverse of the Böttcher coordinate, written on the closed unit disc (`Φ(z) = φ⁻¹(1/z)`), with its
continuous extension to the boundary.
-/

namespace Gasket

open Complex Function Set Filter Topology
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-- The coordinate on the closed disc: `Φ(z) = φ⁻¹(1/z)`. (Conclusion of Lemmas 2.1(a) and 2.4 for `B`.) -/
structure DiscCoord (lam : ℂ) (n m : ℕ) (Φ : ℂ → Sph) : Prop where
  cont : ContinuousOn Φ (Metric.closedBall 0 1)
  inj : InjOn Φ (Metric.ball 0 1)
  zero : Φ 0 = ∞
  img : Φ '' Metric.ball 0 1 = Bas lam n m
  bdry : Φ '' Metric.sphere 0 1 = frontier (Bas lam n m)
  conj : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Rhat lam n m (Φ z) = Φ (z ^ n)
  rot : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Φ ((omega (n + m))⁻¹ * z) = rot (omega (n + m)) (Φ z)

/-- the point `e^{2πiθ}` -/
noncomputable def ee (θ : UnitAddCircle) : ℂ := (AddCircle.toCircle θ : ℂ)

theorem ee_norm (θ : UnitAddCircle) : ‖ee θ‖ = 1 := Circle.norm_coe _
theorem ee_cont : Continuous ee := continuous_subtype_val.comp AddCircle.continuous_toCircle
theorem ee_inj : Injective ee := Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
theorem ee_add (a b : UnitAddCircle) : ee (a + b) = ee a * ee b := by simp [ee, AddCircle.toCircle_add]
theorem ee_nsmul (k : ℕ) (a : UnitAddCircle) : ee (k • a) = ee a ^ k := by simp [ee, AddCircle.toCircle_nsmul]
theorem ee_neg (a : UnitAddCircle) : ee (-a) = (ee a)⁻¹ := by simp [ee, AddCircle.toCircle_neg]
theorem ee_ne (a : UnitAddCircle) : ee a ≠ 0 := norm_pos_iff.1 (by rw [ee_norm]; exact one_pos)
theorem ee_coe (x : ℝ) : ee (x : UnitAddCircle) = exp (2 * Real.pi * x * I) := by
  rw [ee, AddCircle.toCircle_apply_mk, Circle.coe_exp]; push_cast; rw [div_one]
theorem ee_surj {z : ℂ} (hz : ‖z‖ = 1) : ∃ θ, ee θ = z := by
  refine ⟨((arg z / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [ee_coe]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (2 * Real.pi * ((arg z / (2 * Real.pi) : ℝ) : ℂ) * I : ℂ) = arg z * I := by push_cast; field_simp
  rw [h1]
  have h2 := norm_mul_exp_arg_mul_I z
  rwa [hz, ofReal_one, one_mul] at h2
theorem ee_one_div (N : ℕ) : ee ((1 / N : ℝ) : UnitAddCircle) = omega N := by
  rw [ee_coe, omega]; congr 1; push_cast; ring

theorem mem_cb {z : ℂ} : z ∈ Metric.closedBall (0 : ℂ) 1 ↔ ‖z‖ ≤ 1 := by simp
theorem mem_b {z : ℂ} : z ∈ Metric.ball (0 : ℂ) 1 ↔ ‖z‖ < 1 := by simp
theorem mem_s {z : ℂ} : z ∈ Metric.sphere (0 : ℂ) 1 ↔ ‖z‖ = 1 := by simp

/-- A coordinate of an open set `V` of the sphere on the closed disc: injective on the open disc, continuous on the closed disc. -/
structure DiscMap (V : Set Sph) (Φ : ℂ → Sph) : Prop where
  op : IsOpen V
  cont : ContinuousOn Φ (Metric.closedBall 0 1)
  inj : InjOn Φ (Metric.ball 0 1)
  img : Φ '' Metric.ball 0 1 = V
  bdry : Φ '' Metric.sphere 0 1 = frontier V

namespace DiscMap

variable {Φ : ℂ → Sph} {V : Set Sph} (D : DiscMap V Φ)
include D

theorem mem_V {z : ℂ} (hz : ‖z‖ < 1) : Φ z ∈ V := D.img ▸ ⟨z, mem_b.2 hz, rfl⟩
theorem mem_fr {z : ℂ} (hz : ‖z‖ = 1) : Φ z ∈ frontier V := D.bdry ▸ ⟨z, mem_s.2 hz, rfl⟩

/-- the sector `{r e(-θ) : 0 < r < 1, θ ∈ (a,b)}` -/
theorem sector_conn (a b : ℝ) :
    IsPreconnected ((fun p : ℝ × ℝ => Φ (p.1 * ee (-((p.2 : ℝ) : UnitAddCircle)))) '' (Ioo 0 1 ×ˢ Ioo a b)) := by
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (D.cont.comp ?_ ?_)
  · exact ((continuous_ofReal.comp continuous_fst).mul
      (ee_cont.comp (((AddCircle.continuous_mk' 1).comp continuous_snd).neg))).continuousOn
  · rintro ⟨r, θ⟩ ⟨hr, -⟩
    rw [mem_cb, norm_mul, ee_norm, mul_one, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2.le

/-- **Lemma 3.2** (rays do not cross): the landing map `θ ↦ Φ(e(-θ))` is unlinked. -/
theorem not_linked (hS : Schoenflies) {a b a' b' : UnitAddCircle}
    (hab : Φ (ee (-a)) = Φ (ee (-b))) (hab' : Φ (ee (-a')) = Φ (ee (-b'))) (hne : Φ (ee (-a)) ≠ Φ (ee (-a'))) :
    ¬ Linked a b a' b' := by
  rintro ⟨x, s, u, v, hu, hus, hsv, hv, rfl, rfl, h⟩
  have hBo := D.op
  have hdis : ∀ {y}, y ∈ frontier V → y ∉ V := fun hy h => by
    rw [hBo.frontier_eq] at hy; exact hy.2 h
  -- the closed curve formed by the two rays
  let e1 := ee (-(x : UnitAddCircle))
  let e2 := ee (-((x + s : ℝ) : UnitAddCircle))
  have hn1 : ‖e1‖ = 1 := ee_norm _
  have hn2 : ‖e2‖ = 1 := ee_norm _
  have h12 : e1 ≠ e2 := fun h0 => by
    have h1 := neg_injective (ee_inj h0)
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨k, hk⟩ := h1
    simp only [zsmul_eq_mul, mul_one] at hk
    have k1 : (k : ℝ) < 0 := by linarith
    have k2 : (-1 : ℝ) < k := by linarith
    have k1' : k < 0 := by exact_mod_cast k1
    have k2' : -1 < k := by exact_mod_cast k2
    omega
  let q : ℝ → ℂ := fun t => ((max t 0 : ℝ) : ℂ) * e1 + ((max (-t) 0 : ℝ) : ℂ) * e2
  have qpos : ∀ t, 0 ≤ t → q t = t * e1 := fun t ht => by
    simp [q, max_eq_left ht, max_eq_right (neg_nonpos.2 ht)]
  have qneg : ∀ t, t ≤ 0 → q t = ((-t : ℝ) : ℂ) * e2 := fun t ht => by
    simp only [q, max_eq_right ht, max_eq_left (neg_nonneg.2 ht)]; simp
  have qnorm : ∀ t, ‖q t‖ = |t| := fun t => by
    rcases le_total 0 t with h0 | h0
    · rw [qpos t h0, norm_mul, hn1, mul_one, norm_real, Real.norm_eq_abs]
    · rw [qneg t h0, norm_mul, hn2, mul_one, norm_real, Real.norm_eq_abs, abs_neg]
  have qcont : Continuous q := by
    refine (Continuous.mul ?_ continuous_const).add (Continuous.mul ?_ continuous_const)
    · exact continuous_ofReal.comp (continuous_id.max continuous_const)
    · exact continuous_ofReal.comp (continuous_neg.max continuous_const)
  have qinj : Injective q := by
    intro t t' htt
    have h1 : |t| = |t'| := by rw [← qnorm, ← qnorm, htt]
    rcases abs_eq_abs.1 h1 with h2 | h2
    · exact h2
    · by_contra hne'
      have ht0 : t ≠ 0 := by rintro rfl; apply hne'; linarith
      have : ∀ r : ℝ, 0 < r → q r ≠ q (-r) := by
        intro r hr h3
        rw [qpos r hr.le, qneg (-r) (by linarith), neg_neg] at h3
        exact h12 (mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') h3)
      rcases lt_or_gt_of_ne ht0 with h3 | h3
      · refine this (-t) (by linarith) ?_
        rw [neg_neg, htt, h2, neg_neg]
      · exact this t h3 (by rw [htt, h2, neg_neg])
  let f0 : ℝ → Sph := fun t => Φ (q (2 * t - 1))
  have hIcc : ∀ t ∈ Icc (0 : ℝ) (0 + 1), ‖q (2 * t - 1)‖ ≤ 1 := by
    rintro t ⟨h1, h2⟩; rw [qnorm, abs_le]; constructor <;> linarith
  have hf0 : ContinuousOn f0 (Icc 0 (0 + 1)) :=
    D.cont.comp (qcont.comp (by fun_prop)).continuousOn fun t ht => mem_cb.2 (hIcc t ht)
  have hends : f0 0 = f0 (0 + 1) := by
    change Φ (q (2 * 0 - 1)) = Φ (q (2 * (0 + 1) - 1))
    rw [qneg _ (by norm_num), qpos _ (by norm_num)]
    norm_num
    exact hab.symm
  have hp1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let f1 : UnitAddCircle → Sph := AddCircle.liftIco 1 0 f0
  have hf1 : Continuous f1 := AddCircle.liftIco_continuous hends hf0
  have hf1e : ∀ y : UnitAddCircle, ∃ t ∈ Ico (0 : ℝ) (0 + 1), (t : UnitAddCircle) = y ∧ f1 y = f0 t := by
    intro y
    have := (AddCircle.equivIco (1 : ℝ) 0 y).2
    exact ⟨_, this, AddCircle.coe_equivIco, rfl⟩
  have hf1i : Injective f1 := by
    intro y y' hyy
    obtain ⟨t, ht, rfl, h1⟩ := hf1e y
    obtain ⟨t', ht', rfl, h2⟩ := hf1e y'
    rw [h1, h2] at hyy
    -- `t = 0` gives the landing point, `t ∈ (0,1)` points of `B`
    have hB : ∀ t ∈ Ico (0 : ℝ) (0 + 1), t ≠ 0 → f0 t ∈ V := fun t ht h0 => by
      refine D.mem_V ?_
      have : 0 < t := lt_of_le_of_ne ht.1 h0.symm
      rw [qnorm, abs_lt]; constructor <;> linarith [ht.2]
    have hF : f0 0 ∈ frontier V := D.mem_fr (by rw [qnorm]; norm_num)
    by_cases h0 : t = 0 <;> by_cases h0' : t' = 0
    · rw [h0, h0']
    · exfalso; rw [h0] at hyy; exact hdis hF (hyy ▸ hB t' ht' h0')
    · exfalso; rw [h0'] at hyy; exact hdis hF (hyy ▸ hB t ht h0)
    · have hb : ∀ t ∈ Ico (0 : ℝ) (0 + 1), t ≠ 0 → q (2 * t - 1) ∈ Metric.ball (0 : ℂ) 1 := fun t ht h0 => by
        have : 0 < t := lt_of_le_of_ne ht.1 h0.symm
        rw [mem_b, qnorm, abs_lt]; constructor <;> linarith [ht.2]
      have h3 := qinj (D.inj (hb t ht h0) (hb t' ht' h0') hyy)
      rw [show t = t' by linarith]
  let F : Circle → Sph := f1 ∘ (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
  have hFr : range F = range f1 := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.surjective.range_comp f1
  obtain ⟨W₁, W₂, o1, o2, c1, c2, dW, hW, fr1, fr2⟩ := jordan hS (f := F)
    (hf1.comp (Homeomorph.continuous _)) (hf1i.comp (Homeomorph.injective _))
  rw [hFr] at hW fr1 fr2
  set Γ := range f1 with hΓ
  have hΓe : ∀ y, y ∈ Γ ↔ ∃ t ∈ Icc (-1 : ℝ) 1, y = Φ (q t) := by
    intro y; constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, ht, -, h1⟩ := hf1e z
      exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h1⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases h1 : t = 1
      · refine ⟨((0 : ℝ) : UnitAddCircle), ?_⟩
        have : f1 ((0 : ℝ) : UnitAddCircle) = f0 0 := AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩
        rw [this, hends, h1]; change Φ (q (2 * (0 + 1) - 1)) = _; norm_num
      · refine ⟨(((t + 1) / 2 : ℝ) : UnitAddCircle), ?_⟩
        have : f1 (((t + 1) / 2 : ℝ) : UnitAddCircle) = f0 ((t + 1) / 2) :=
          AddCircle.liftIco_coe_apply ⟨by linarith [ht.1], by
            have := lt_of_le_of_ne ht.2 h1; linarith⟩
        rw [this]; change Φ (q (2 * ((t + 1) / 2) - 1)) = _; congr 2; ring
  -- the two sectors
  let G : ℝ × ℝ → Sph := fun p => Φ (p.1 * ee (-((p.2 : ℝ) : UnitAddCircle)))
  let V₁ := G '' (Ioo 0 1 ×ˢ Ioo x (x + s))
  let V₂ := G '' (Ioo 0 1 ×ˢ Ioo (x + s) (x + 1))
  have hang : ∀ θ θ' : ℝ, |θ - θ'| < 1 → ee (-(θ : UnitAddCircle)) = ee (-(θ' : UnitAddCircle)) → θ = θ' := by
    intro θ θ' h1 h2
    have h1' := neg_injective (ee_inj h2)
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1'
    obtain ⟨k, hk⟩ := h1'
    simp only [zsmul_eq_mul, mul_one] at hk
    rw [← hk, abs_lt] at h1
    have k1' : k < 1 := by exact_mod_cast h1.2
    have k2' : -1 < k := by exact_mod_cast h1.1
    have : k = 0 := by omega
    rw [this] at hk; push_cast at hk; linarith
  have hpol : ∀ r r' : ℝ, 0 < r → 0 < r' → ∀ z z' : ℂ, ‖z‖ = 1 → ‖z'‖ = 1 → (r * z : ℂ) = r' * z' → z = z' := by
    intro r r' hr hr' z z' hz hz' he
    have h1 := congrArg norm he
    rw [norm_mul, norm_mul, hz, hz', mul_one, mul_one, norm_real, norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hr'.le] at h1
    rw [h1] at he; exact mul_left_cancel₀ (ofReal_ne_zero.2 hr'.ne') he
  have hoff : ∀ (r θ : ℝ), r ∈ Ioo (0 : ℝ) 1 → x < θ → θ < x + 1 → θ ≠ x + s → G (r, θ) ∉ Γ := by
    intro r θ hr h1 h2 h3 h4
    obtain ⟨t, ht, h5⟩ := (hΓe _).1 h4
    have hz : ‖(r * ee (-(θ : UnitAddCircle)) : ℂ)‖ = r := by
      rw [norm_mul, ee_norm, mul_one, norm_real, Real.norm_of_nonneg hr.1.le]
    have hzB : G (r, θ) ∈ V := D.mem_V (by change ‖(r * ee (-(θ : UnitAddCircle)) : ℂ)‖ < 1; rw [hz]; exact hr.2)
    have ht1 : ‖q t‖ < 1 := by
      refine lt_of_le_of_ne (by rw [qnorm]; exact abs_le.2 ht) fun h6 => ?_
      rw [h5] at hzB; exact hdis (D.mem_fr h6) hzB
    have h6 : (r * ee (-(θ : UnitAddCircle)) : ℂ) = q t := D.inj (mem_b.2 (by rw [hz]; exact hr.2)) (mem_b.2 ht1) h5
    have htr : |t| = r := by rw [← qnorm, ← h6, hz]
    rcases le_total 0 t with h7 | h7
    · rw [qpos t h7] at h6
      rw [abs_of_nonneg h7] at htr
      have := hang θ x (by rw [abs_lt]; constructor <;> linarith) (hpol r t hr.1 (htr ▸ hr.1) _ _ (ee_norm _) hn1 h6)
      linarith
    · rw [qneg t h7] at h6
      rw [abs_of_nonpos h7] at htr
      exact h3 (hang θ (x + s) (by rw [abs_lt]; constructor <;> linarith)
        (hpol r (-t) hr.1 (htr ▸ hr.1) _ _ (ee_norm _) hn2 h6))
  have V1off : V₁ ⊆ Γᶜ := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    exact hoff r θ hr hθ.1 (by linarith [hθ.2]) (ne_of_lt hθ.2)
  have V2off : V₂ ⊆ Γᶜ := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    exact hoff r θ hr (by linarith [hθ.1]) hθ.2 (ne_of_gt hθ.1)
  have hcov : V \ Γ ⊆ V₁ ∪ V₂ := by
    rintro y ⟨hy, hyΓ⟩
    rw [← D.img] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [mem_b] at hz
    have hz0 : z ≠ 0 := by
      rintro rfl; exact hyΓ ((hΓe _).2 ⟨0, by constructor <;> norm_num, by rw [qpos 0 le_rfl]; simp⟩)
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    obtain ⟨θ', hθ'⟩ := ee_surj (z := z / ‖z‖) (by rw [norm_div, norm_real, norm_norm, div_self hzn.ne'])
    obtain ⟨θ, hθ, he⟩ : ∃ θ ∈ Ico x (x + 1), (θ : UnitAddCircle) = -θ' :=
      ⟨_, (AddCircle.equivIco (1 : ℝ) x (-θ')).2, AddCircle.coe_equivIco⟩
    have hze : z = ‖z‖ * ee (-(θ : UnitAddCircle)) := by
      rw [he, neg_neg, hθ', mul_div_cancel₀ _ (ofReal_ne_zero.2 hzn.ne')]
    have hm : ‖z‖ ∈ Ioo (0 : ℝ) 1 := ⟨hzn, hz⟩
    have h1 : θ ≠ x := by
      rintro rfl
      exact hyΓ ((hΓe _).2 ⟨‖z‖, ⟨by linarith, hz.le⟩, by rw [qpos _ hzn.le]; exact congrArg Φ hze⟩)
    have h2 : θ ≠ x + s := by
      rintro rfl
      exact hyΓ ((hΓe _).2 ⟨-‖z‖, ⟨by linarith, by linarith⟩, by
        rw [qneg _ (by linarith), neg_neg]; exact congrArg Φ hze⟩)
    have h3 : x < θ := lt_of_le_of_ne hθ.1 h1.symm
    rcases lt_or_gt_of_ne h2 with h4 | h4
    · exact Or.inl ⟨(‖z‖, θ), ⟨hm, h3, h4⟩, congrArg Φ hze.symm⟩
    · exact Or.inr ⟨(‖z‖, θ), ⟨hm, h4, hθ.2⟩, congrArg Φ hze.symm⟩
  have hside : ∀ {V' : Set Sph}, IsPreconnected V' → V' ⊆ Γᶜ → V' ⊆ W₁ ∨ V' ⊆ W₂ := by
    intro V' hV hoff
    rw [← hW] at hoff
    exact isPreconnected_iff_subset_of_disjoint.1 hV W₁ W₂ o1 o2 hoff (by
      rw [Set.disjoint_iff_inter_eq_empty.1 dW, inter_empty])
  have s1 := hside (D.sector_conn x (x + s)) V1off
  have s2 := hside (D.sector_conn (x + s) (x + 1)) V2off
  -- a point of the curve in `B` is a boundary point of both sides
  have hq0 : Φ 0 ∈ Γ := (hΓe _).2 ⟨0, by constructor <;> norm_num, by rw [qpos 0 le_rfl]; simp⟩
  have hq0B : Φ 0 ∈ V := D.mem_V (by simp)
  have meets : ∀ {W : Set Sph}, W ⊆ Γᶜ → frontier W = Γ → ∃ y ∈ W, y ∈ V₁ ∪ V₂ := by
    intro W hWΓ hfr
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure (hfr ▸ hq0)) _ hBo hq0B
    exact ⟨y, hy2, hcov ⟨hy1, hWΓ hy2⟩⟩
  obtain ⟨y1, hy1, hy1'⟩ := meets (hW ▸ subset_union_left) fr1
  obtain ⟨y2, hy2, hy2'⟩ := meets (hW ▸ subset_union_right) fr2
  -- the landing points
  have hland : ∀ (c d θ : ℝ), θ ∈ Ioo c d → Φ (ee (-(θ : UnitAddCircle))) ∈ closure (G '' (Ioo 0 1 ×ˢ Ioo c d)) := by
    intro c d θ hθ
    have h1 : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := this.comp (tendsto_add_atTop_nat 2)
      refine h2.congr fun k => ?_
      simp
    rw [sub_zero] at h1
    have hk : ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 2)) ∈ Ioo (0 : ℝ) 1 := fun k => by
      have h3 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h4 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one h3]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h5 : 0 < 1 / ((k : ℝ) + 2) := by positivity
      constructor <;> linarith
    have h2 : Tendsto (fun k : ℕ => (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ee (-(θ : UnitAddCircle)))) atTop
        (𝓝[Metric.closedBall 0 1] (ee (-(θ : UnitAddCircle)))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have := ((continuous_ofReal.tendsto _).comp h1).mul_const (ee (-(θ : UnitAddCircle)))
        rwa [ofReal_one, one_mul] at this
      · rw [mem_cb, norm_mul, ee_norm, mul_one, norm_real, Real.norm_of_nonneg (hk k).1.le]; exact (hk k).2.le
    refine mem_closure_of_tendsto ((D.cont _ (mem_cb.2 (ee_norm _).le)).tendsto.comp h2) (Eventually.of_forall fun k => ?_)
    exact ⟨(_, θ), ⟨hk k, hθ⟩, rfl⟩
  have huv : Φ (ee (-((x + u : ℝ) : UnitAddCircle))) = Φ (ee (-((x + v : ℝ) : UnitAddCircle))) ∧
      Φ (ee (-((x + u : ℝ) : UnitAddCircle))) ≠ Φ e1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab', hne.symm⟩
    · exact ⟨hab'.symm, fun h => hne (h.symm.trans hab'.symm)⟩
  set p' := Φ (ee (-((x + u : ℝ) : UnitAddCircle))) with hp'
  have l1 : p' ∈ closure V₁ := hland x (x + s) (x + u) ⟨by linarith, by linarith⟩
  have l2 : p' ∈ closure V₂ := huv.1 ▸ hland (x + s) (x + 1) (x + v) ⟨by linarith, by linarith⟩
  have hp'Γ : p' ∉ Γ := by
    intro h1
    obtain ⟨t, ht, h2⟩ := (hΓe _).1 h1
    have hfr : p' ∈ frontier V := D.mem_fr (ee_norm _)
    have ht1 : |t| = 1 := by
      by_contra h3
      have : ‖q t‖ < 1 := by rw [qnorm]; exact lt_of_le_of_ne (abs_le.2 ht) h3
      exact hdis hfr (h2 ▸ D.mem_V this)
    rcases (abs_eq one_pos.le).1 ht1 with h3 | h3
    · rw [h3, qpos 1 one_pos.le, ofReal_one, one_mul] at h2; exact huv.2 h2
    · rw [h3, qneg (-1) (by norm_num), neg_neg, ofReal_one, one_mul] at h2; exact huv.2 (h2.trans hab.symm)
  have hcl : ∀ {W : Set Sph}, frontier W = Γ → IsOpen W → p' ∈ closure W → p' ∈ W := by
    intro W hfr hWo h1
    by_contra h2
    exact hp'Γ (hfr ▸ (hWo.frontier_eq ▸ ⟨h1, h2⟩ : p' ∈ frontier W))
  have dj := Set.disjoint_left.1 dW
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
  · exact dj (hy2'.elim (fun h => s1 h) fun h => s2 h) hy2
  · exact dj (hcl fr1 o1 (closure_mono s1 l1)) (hcl fr2 o2 (closure_mono s2 l2))
  · exact dj (hcl fr1 o1 (closure_mono s2 l2)) (hcl fr2 o2 (closure_mono s1 l1))
  · exact dj hy1 (hy1'.elim (fun h => s1 h) fun h => s2 h)

end DiscMap

namespace DiscCoord

variable {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ)
include D

theorem mem_Bas {z : ℂ} (hz : ‖z‖ < 1) : Φ z ∈ Bas lam n m := D.img ▸ ⟨z, mem_b.2 hz, rfl⟩
theorem mem_fr {z : ℂ} (hz : ‖z‖ = 1) : Φ z ∈ frontier (Bas lam n m) := D.bdry ▸ ⟨z, mem_s.2 hz, rfl⟩

theorem toDiscMap (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : DiscMap (Bas lam n m) Φ :=
  ⟨isOpen_Bas hlam hn hm, D.cont, D.inj, D.img, D.bdry⟩

/-- **Lemma 3.2** for `γ` -/
theorem not_linked (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {a b a' b' : UnitAddCircle}
    (hab : Φ (ee (-a)) = Φ (ee (-b))) (hab' : Φ (ee (-a')) = Φ (ee (-b'))) (hne : Φ (ee (-a)) ≠ Φ (ee (-a'))) :
    ¬ Linked a b a' b' :=
  (D.toDiscMap hlam hn hm).not_linked hS hab hab' hne

end DiscCoord

end Gasket
