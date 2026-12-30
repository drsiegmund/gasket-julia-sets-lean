import Gasket.CutOne
import Gasket.Coord

/-!
# Proposition 6.2(b) for two points, second half, and `PlaneInput`

Two points on the boundaries of two disjoint Jordan domains: a crosscut in each domain gives a Jordan curve which meets `J` only in the
two points, and both sides contain points of `J`.
-/

namespace Gasket

open Complex Function Set Filter Topology GasketSystem
open OnePoint hiding some

/-! ### Crosscuts -/

/-- two radii of the unit disc -/
noncomputable def radii (u v : ℂ) (t : ℝ) : ℂ := ((max (-t) 0 : ℝ) : ℂ) * u + ((max t 0 : ℝ) : ℂ) * v

theorem radii_neg {u v : ℂ} {t : ℝ} (h : t ≤ 0) : radii u v t = ((-t : ℝ) : ℂ) * u := by
  rw [radii, max_eq_left (by linarith), max_eq_right h, ofReal_zero, zero_mul, add_zero]
theorem radii_pos {u v : ℂ} {t : ℝ} (h : 0 ≤ t) : radii u v t = (t : ℂ) * v := by
  rw [radii, max_eq_right (by linarith), max_eq_left h, ofReal_zero, zero_mul, zero_add]

theorem radii_cont (u v : ℂ) : Continuous (radii u v) := by unfold radii; fun_prop

theorem norm_radii {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (t : ℝ) : ‖radii u v t‖ = |t| := by
  rcases le_total t 0 with h | h
  · rw [radii_neg h, norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs, abs_neg]
  · rw [radii_pos h, norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs]

theorem radii_inj {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) : Injective (radii u v) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have key : ∀ s t : ℝ, s < t → radii u v s ≠ radii u v t := by
    intro s t hst h
    have h1 := norm_radii hu hv s
    rw [h, norm_radii hu hv t] at h1
    rcases abs_eq_abs.1 h1 with h2 | h2
    · exact hst.ne' h2
    · have ht : 0 < t := by linarith
      rw [radii_neg (by linarith : s ≤ 0), radii_pos ht.le, h2] at h
      have hs0 : ((-s : ℝ) : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; linarith
      exact huv (mul_left_cancel₀ hs0 h)
  intro s t h
  rcases lt_trichotomy s t with h' | h' | h'
  · exact absurd h (key s t h')
  · exact h'
  · exact absurd h.symm (key t s h')

/-- a unit complex number as a point of the circle -/
def mkC (z : ℂ) (hz : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
theorem mkC_coe (z : ℂ) (hz : ‖z‖ = 1) : ((mkC z hz : Circle) : ℂ) = z := rfl

/-- the crosscut of a Jordan domain `D` between two boundary points, with the property that every point of `D` off the crosscut can be
joined to a boundary point off the crosscut -/
theorem crosscut (hS : Schoenflies) {D : Set Sph} (hD : IsOpen D) (hDc : IsPreconnected D) (hne : D.Nonempty) {e : Circle → Sph}
    (he : Continuous e) (hi : Injective e) (hfr : frontier D = range e) {x y : Sph} (hx : x ∈ range e) (hy : y ∈ range e) (hxy : x ≠ y) :
    ∃ c : ℝ → Sph, Continuous c ∧ Injective c ∧ c (-1) = x ∧ c 1 = y ∧ (∀ t : ℝ, |t| < 1 → c t ∈ D) ∧
      ∀ p ∈ D, (∀ t : ℝ, |t| < 1 → c t ≠ p) → ∃ C ⊆ D ∪ (range e \ {x, y}), IsPreconnected C ∧ p ∈ C ∧ (∀ t : ℝ, |t| ≤ 1 → c t ∉ C) ∧
        (C ∩ (range e \ {x, y})).Nonempty := by
  obtain ⟨H, hH, hDH⟩ := straighten hS he hi hD hDc hne hfr
  let K : Sph ≃ₜ Sph := H.trans rcp
  have hK : ∀ z : Circle, K (e z) = (((z : ℂ)⁻¹ : ℂ) : Sph) := fun z => by
    change rcp (H (e z)) = _; rw [hH, rcp_coe z.coe_ne_zero]
  have hKD : ∀ p, p ∈ D ↔ ∃ z : ℂ, ‖z‖ < 1 ∧ K p = z := by
    intro p
    rw [hDH, mem_preimage]
    change _ ↔ ∃ z : ℂ, ‖z‖ < 1 ∧ rcp (H p) = z
    generalize H p = q
    induction q using OnePoint.rec with
    | infty => exact ⟨fun _ => ⟨0, by simp, rcp_infty⟩, fun _ => infty_mem_nbInf 1⟩
    | coe w =>
      rw [coe_mem_nbInf]
      by_cases hw : w = 0
      · subst hw
        rw [rcp_zero]; exact ⟨fun h => by simp at h; linarith, fun ⟨z, _, h⟩ => absurd h (infty_ne_coe z)⟩
      · rw [rcp_coe hw]
        constructor
        · intro h; exact ⟨w⁻¹, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h, rfl⟩
        · rintro ⟨z, hz, h⟩
          rw [← coe_injective h, norm_inv] at hz
          exact (inv_lt_one₀ (norm_pos_iff.2 hw)).1 hz
  have hKe : ∀ z : ℂ, ‖z‖ = 1 → K.symm (z : Sph) ∈ range e := fun z hz => by
    refine ⟨mkC z⁻¹ (by rw [norm_inv, hz, inv_one]), ?_⟩
    rw [K.eq_symm_apply, hK, mkC_coe, inv_inv]
  obtain ⟨u', rfl⟩ := hx
  obtain ⟨v', rfl⟩ := hy
  set u : ℂ := (u' : ℂ)⁻¹ with hudef
  set v : ℂ := (v' : ℂ)⁻¹ with hvdef
  have hu : ‖u‖ = 1 := by rw [hudef, norm_inv, Circle.norm_coe, inv_one]
  have hv : ‖v‖ = 1 := by rw [hvdef, norm_inv, Circle.norm_coe, inv_one]
  have huv : u ≠ v := fun h => hxy (by rw [Circle.coe_injective (inv_injective h)])
  have hKu : K.symm (u : Sph) = e u' := by rw [K.symm_apply_eq, hK]
  have hKv : K.symm (v : Sph) = e v' := by rw [K.symm_apply_eq, hK]
  refine ⟨fun t => K.symm (radii u v t : Sph), K.symm.continuous.comp (continuous_coe.comp (radii_cont u v)),
    fun s t h => radii_inj hu hv huv (coe_injective (K.symm.injective h)), ?_, ?_, ?_, ?_⟩
  · change K.symm (radii u v (-1) : Sph) = _
    rw [radii_neg (by norm_num), neg_neg, ofReal_one, one_mul, hKu]
  · change K.symm (radii u v 1 : Sph) = _
    rw [radii_pos (by norm_num), ofReal_one, one_mul, hKv]
  · intro t ht
    exact (hKD _).2 ⟨radii u v t, by rwa [norm_radii hu hv], K.apply_symm_apply _⟩
  · intro p hp hpc
    obtain ⟨z, hz, hKz⟩ := (hKD p).1 hp
    have hpz : p = K.symm (z : Sph) := by rw [K.eq_symm_apply, hKz]
    have hzr : ∀ t : ℝ, |t| < 1 → radii u v t ≠ z := fun t ht h => hpc t ht (by rw [hpz, ← h])
    have hz0 : z ≠ 0 := fun h => hzr 0 (by simp) (by rw [radii_pos le_rfl, h]; simp)
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
    -- `s z` is not on the radii
    have hoff : ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ 1 → radii u v t ≠ (s : ℂ) * z := by
      intro s hs t ht h
      have hs0 : (0 : ℝ) < s := by linarith
      have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have hn := congrArg norm h
      rw [norm_radii hu hv, norm_mul, norm_real, Real.norm_of_nonneg hs0.le] at hn
      have habs : |t / s| < 1 := by
        rw [abs_div, abs_of_pos hs0, hn, mul_div_cancel_left₀ _ hs0.ne']; exact hz
      refine hzr (t / s) habs ?_
      rcases le_total t 0 with h' | h'
      · rw [radii_neg h'] at h
        rw [radii_neg (div_nonpos_of_nonpos_of_nonneg h' hs0.le), ← mul_right_inj' hsc, ← h]
        push_cast; field_simp
      · rw [radii_pos h'] at h
        rw [radii_pos (div_nonneg h' hs0.le), ← mul_right_inj' hsc, ← h]
        push_cast; field_simp
    have hend : 1 ≤ 1 / ‖z‖ := by rw [le_div_iff₀ hzp]; linarith
    have hendn : ‖((1 / ‖z‖ : ℝ) : ℂ) * z‖ = 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hzp.ne']
    have huvn : ∀ s : ℝ, 1 ≤ s → K.symm (((s : ℂ) * z : ℂ) : Sph) ∉ ({e u', e v'} : Set Sph) := by
      rintro s hs (h | h)
      · rw [← hKu] at h
        refine hoff s hs (-1) (by simp) ?_
        rw [radii_neg (by norm_num), neg_neg, ofReal_one, one_mul]; exact (coe_injective (K.symm.injective h)).symm
      · rw [mem_singleton_iff, ← hKv] at h
        refine hoff s hs 1 (by simp) ?_
        rw [radii_pos (by norm_num), ofReal_one, one_mul]; exact (coe_injective (K.symm.injective h)).symm
    have hcont : Continuous fun s : ℝ => K.symm (((s : ℂ) * z : ℂ) : Sph) :=
      K.symm.continuous.comp (continuous_coe.comp (continuous_ofReal.mul continuous_const))
    refine ⟨(fun s : ℝ => K.symm (((s : ℂ) * z : ℂ) : Sph)) '' Icc 1 (1 / ‖z‖), ?_, isPreconnected_Icc.image _ hcont.continuousOn,
      ⟨1, ⟨le_rfl, hend⟩, by change K.symm _ = p; rw [ofReal_one, one_mul, hpz]⟩, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      have hsn : ‖(s : ℂ) * z‖ = s * ‖z‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
      have hs1 : s * ‖z‖ ≤ 1 := (le_div_iff₀ hzp).1 hs.2
      rcases hs1.lt_or_eq with h | h
      · exact Or.inl ((hKD _).2 ⟨_, by rw [hsn]; exact h, K.apply_symm_apply _⟩)
      · exact Or.inr ⟨hKe _ (by rw [hsn, h]), huvn s hs.1⟩
    · rintro t ht ⟨s, hs, h⟩
      exact hoff s hs.1 t ht (coe_injective (K.symm.injective h)).symm
    · exact ⟨_, ⟨1 / ‖z‖, ⟨hend, le_rfl⟩, rfl⟩, hKe _ hendn, huvn _ hend⟩

/-- **Two common boundary points of two Jordan domains separate.** -/
theorem separate_pair (hS : Schoenflies) {J D D' : Set Sph} (hD : IsOpen D) (hDc : IsPreconnected D) (hne : D.Nonempty)
    (hD' : IsOpen D') (hDc' : IsPreconnected D') (hne' : D'.Nonempty) (hdis : Disjoint D D') (hJ : Disjoint D J) (hJ' : Disjoint D' J)
    {e e' : Circle → Sph} (he : Continuous e) (hi : Injective e) (hfr : frontier D = range e) (he' : Continuous e') (hi' : Injective e')
    (hfr' : frontier D' = range e') (heJ : range e ⊆ J) {x y : Sph} (hx : x ∈ range e) (hy : y ∈ range e) (hx' : x ∈ range e')
    (hy' : y ∈ range e') (hxy : x ≠ y) : ¬ IsPreconnected (J \ {x, y}) := by
  intro hcon
  obtain ⟨c, hc, hci, hc1, hc2, hcD, hcj⟩ := crosscut hS hD hDc hne he hi hfr hx hy hxy
  obtain ⟨c', hc', hci', hc1', hc2', hcD', -⟩ := crosscut hS hD' hDc' hne' he' hi' hfr' hx' hy' hxy
  have hxD' : ∀ p ∈ range e', p ∉ D' := fun p hp h => by rw [← hfr', hD'.frontier_eq] at hp; exact hp.2 h
  have heD' : ∀ p ∈ range e, p ∉ D' := fun p hp h => by
    rw [← hfr, hD.frontier_eq] at hp
    obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 hp.1 _ hD' h
    exact Set.disjoint_left.1 hdis h2 h1
  have hre : ∀ z : Circle, |(z : ℂ).re| ≤ 1 := fun z => (abs_re_le_norm _).trans (Circle.norm_coe z).le
  have hsq : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    have := Circle.normSq_coe z; rw [normSq_apply] at this; linarith
  have hre' : ∀ z : Circle, (z : ℂ).im ≠ 0 → |(z : ℂ).re| < 1 := fun z hz => by
    have h1 := hsq z
    have h2 := pow_pos (abs_pos.2 hz) 2
    rw [sq_abs] at h2
    rw [← sq_lt_one_iff_abs_lt_one]; linarith
  let Γ : Circle → Sph := fun z => if 0 ≤ (z : ℂ).im then c (z : ℂ).re else c' (z : ℂ).re
  have hΓc : Continuous Γ := by
    refine Continuous.if_le (hc.comp (continuous_re.comp continuous_subtype_val)) (hc'.comp (continuous_re.comp continuous_subtype_val))
      continuous_const (continuous_im.comp continuous_subtype_val) fun z hz => ?_
    have h1 := hsq z
    rw [← show (0 : ℝ) = (z : ℂ).im from hz] at h1
    have h2 : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
      have h3 : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h3 with h | h
      · left; linarith
      · right; linarith
    rcases h2 with h2 | h2
    · rw [h2, hc2, hc2']
    · rw [h2, hc1, hc1']
  have hcl : ∀ t : ℝ, |t| ≤ 1 → c t ∈ D ∨ c t = x ∨ c t = y := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact Or.inl (hcD t h)
    · rcases (abs_eq (by norm_num)).1 h with h | h
      · rw [h]; exact Or.inr (Or.inr hc2)
      · rw [h]; exact Or.inr (Or.inl hc1)
  have hcD2 : ∀ t : ℝ, |t| ≤ 1 → c t ∉ D' := fun t ht h => by
    rcases hcl t ht with h' | h' | h'
    · exact Set.disjoint_left.1 hdis h' h
    · exact hxD' x hx' (h' ▸ h)
    · exact hxD' y hy' (h' ▸ h)
  have hΓi : Injective Γ := by
    have aux : ∀ z w : Circle, 0 ≤ (z : ℂ).im → ¬ 0 ≤ (w : ℂ).im → c (z : ℂ).re ≠ c' (w : ℂ).re := fun z w _ hw h =>
      hcD2 _ (hre z) (h ▸ hcD' _ (hre' w (by push Not at hw; exact hw.ne)))
    intro z w h
    change (if _ then _ else _) = (if _ then _ else _) at h
    split_ifs at h with h1 h2 h2
    · have h3 := hci h
      have h4 : (z : ℂ).im = (w : ℂ).im := by
        have a1 := hsq z; have a2 := hsq w; rw [h3] at a1
        exact (sq_eq_sq₀ h1 h2).1 (by linarith)
      exact Circle.coe_injective (Complex.ext h3 h4)
    · exact absurd h (aux z w h1 h2)
    · exact absurd h.symm (aux w z h2 h1)
    · have h3 := hci' h
      push Not at h1 h2
      have h4 : (z : ℂ).im = (w : ℂ).im := by
        have a1 := hsq z; have a2 := hsq w; rw [h3] at a1
        nlinarith
      exact Circle.coe_injective (Complex.ext h3 h4)
  have hΓJ : ∀ p ∈ J \ {x, y}, p ∉ range Γ := by
    rintro p ⟨hp, hpP⟩ ⟨z, rfl⟩
    by_cases h : 0 ≤ (z : ℂ).im
    · have e1 : Γ z = c (z : ℂ).re := if_pos h
      rw [e1] at hp hpP
      rcases hcl _ (hre z) with h' | h' | h'
      · exact Set.disjoint_left.1 hJ h' hp
      · exact hpP (Or.inl h')
      · exact hpP (Or.inr h')
    · have e1 : Γ z = c' (z : ℂ).re := if_neg h
      rw [e1] at hp
      exact Set.disjoint_left.1 hJ' (hcD' _ (hre' z (by push Not at h; exact h.ne))) hp
  obtain ⟨W₁, W₂, o1, o2, -, -, hd, hU, f1, f2⟩ := jordan hS hΓc hΓi
  -- a side which contains `J \ {x, y}` is the only side
  have key : ∀ W W' : Set Sph, IsOpen W → IsOpen W' → Disjoint W W' → W ∪ W' = (range Γ)ᶜ → frontier W' = range Γ → ¬ J \ {x, y} ⊆ W := by
    intro W W' oW oW' hWW hWU hWf hsub
    have h0 : c 0 ∈ frontier W' := by
      rw [hWf]
      refine ⟨mkC I norm_I, ?_⟩
      change (if 0 ≤ (I : ℂ).im then c (I : ℂ).re else _) = _
      rw [if_pos (by simp), I_re]
    obtain ⟨p, hpD, hpW⟩ := mem_closure_iff.1 (frontier_subset_closure h0) D hD (hcD 0 (by simp))
    have hpΓ : p ∉ range Γ := fun h => (hWU ▸ (Or.inr hpW : p ∈ W ∪ W') : p ∈ (range Γ)ᶜ) h
    have hΓt : ∀ t : ℝ, |t| ≤ 1 → c t ∈ range Γ := by
      intro t ht
      have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg t) ht
      refine ⟨mkC ⟨t, Real.sqrt (1 - t ^ 2)⟩ ?_, if_pos (Real.sqrt_nonneg _)⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_mk, Real.mul_self_sqrt (by linarith)]
      ring
    obtain ⟨C, hC1, hC2, hC3, hC4, ⟨q, hq1, hq2⟩⟩ := hcj p hpD fun t ht h => hpΓ (h ▸ hΓt t ht.le)
    have hCΓ : C ⊆ W ∪ W' := by
      rw [hWU]
      rintro r hr ⟨z, rfl⟩
      by_cases h : 0 ≤ (z : ℂ).im
      · have e1 : Γ z = c (z : ℂ).re := if_pos h
        exact hC4 _ (hre z) (e1 ▸ hr)
      · have e1 : Γ z = c' (z : ℂ).re := if_neg h
        have h1 := hcD' _ (hre' z (by push Not at h; exact h.ne))
        rw [← e1] at h1
        rcases hC1 hr with h2 | h2
        · exact Set.disjoint_left.1 hdis h2 h1
        · exact heD' _ h2.1 h1
    have h1 := hC2.subset_left_of_subset_union oW oW' hWW hCΓ ⟨q, hq1, hsub ⟨heJ hq2.1, hq2.2⟩⟩
    exact Set.disjoint_left.1 hWW (h1 hC3) hpW
  have hsub : J \ {x, y} ⊆ W₁ ∪ W₂ := fun p hp => hU ▸ hΓJ p hp
  rcases isPreconnected_iff_subset_of_disjoint.1 hcon W₁ W₂ o1 o2 hsub (by rw [Set.disjoint_iff_inter_eq_empty.1 hd, inter_empty]) with h | h
  · exact key W₁ W₂ o1 o2 hd hU f2 h
  · exact key W₂ W₁ o2 o1 hd.symm (by rw [union_comm]; exact hU) f1 h

/-! ### The components of the basin of `∞` -/

section Domains

variable {lam : ℂ} {n m : ℕ} {Φ : ℂ → Sph} [NeZero (n + m)] {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ}

/-- the branch on the sphere -/
noncomputable def brS (b : ZMod (n + m) → ℂ → ℂ) (j : ZMod (n + m)) (x : Sph) : Sph := (b j (low x) : Sph)

/-- the composition of branches -/
noncomputable def BrS (b : ZMod (n + m) → ℂ → ℂ) : List (ZMod (n + m)) → Sph → Sph
  | [], x => x
  | j :: w, x => brS b j (BrS b w x)

variable (T : Branches lam n m b) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)

theorem low_KC {x : Sph} (hx : x ∉ Bas lam n m) : low x ∈ KC lam n m ∧ (low x : Sph) = x := by
  have h2 : (low x : Sph) = x := coe_low fun h => hx (h ▸ mem_connectedComponentIn infty_mem_basin)
  exact ⟨fun h => hx (h2 ▸ h), h2⟩

include T

theorem R_brS (j : ZMod (n + m)) {x : Sph} (hx : x ∉ Bas lam n m) : Rhat lam n m (brS b j x) = x := by
  obtain ⟨h1, h2⟩ := low_KC hx
  rw [brS, Rhat_coe (T.ne j _ h1), T.R_b j _ h1, h2]

theorem brS_cont (j : ZMod (n + m)) : ContinuousOn (brS b j) (Bas lam n m)ᶜ :=
  continuous_coe.comp_continuousOn ((T.cont j).comp (low_continuousOn continuousOn_id fun x hx h => by
    obtain ⟨-, h2⟩ := low_KC hx
    exact coe_ne_infty _ (h2.trans h)) fun x hx => (low_KC hx).1)

include hlam hn hm

theorem brS_off (j : ZMod (n + m)) {x : Sph} (hx : x ∉ Bas lam n m) : brS b j x ∉ Bas lam n m := fun h => by
  have h1 : brS b j x ∈ Rhat lam n m ⁻¹' Bas lam n m := preimage_Bas hlam hn hm ▸ Or.inl h
  rw [mem_preimage, R_brS T j hx] at h1; exact hx h1

theorem BrS_off (w : List (ZMod (n + m))) {x : Sph} (hx : x ∉ Bas lam n m) : BrS b w x ∉ Bas lam n m := by
  induction w with
  | nil => exact hx
  | cons j w ih => exact brS_off T hlam hn hm j ih

theorem BrS_cont (w : List (ZMod (n + m))) : ContinuousOn (BrS b w) (Bas lam n m)ᶜ := by
  induction w with
  | nil => exact continuousOn_id
  | cons j w ih => exact (brS_cont T j).comp ih fun x hx => BrS_off T hlam hn hm w hx

theorem BrS_basin (w : List (ZMod (n + m))) {x : Sph} (hx : x ∉ Bas lam n m) : BrS b w x ∈ basin lam n m ↔ x ∈ basin lam n m := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [← ih, BrS, ← R_mem_basin, R_brS T j (BrS_off T hlam hn hm w hx)]

/-- the branches are open off `B̄` -/
theorem brS_open (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (j : ZMod (n + m)) {U : Set Sph} (hU : IsOpen U)
    (hUb : ∀ x ∈ U, x ∉ frontier (Bas lam n m)) (hUB : ∀ x ∈ U, x ∉ Bas lam n m) : IsOpen (brS b j '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y₀, hy₀, rfl⟩
  have h0 := hUB y₀ hy₀
  have hz : b j (low y₀) ≠ 0 := T.ne j _ (low_KC h0).1
  have hcr : b j (low y₀) ∉ Crit lam n m := fun h => by
    have h1 := (preimage_frontier_Bas hlam hn hm _).2 (Or.inl (hG _ h))
    exact hUb y₀ hy₀ ((R_brS T j h0) ▸ h1)
  obtain ⟨O, hO, hxO, hOi⟩ := locally_injective (lam := lam) (m := m) (by omega) hz hcr
  have hV : IsOpen (U ∩ brS b j ⁻¹' O) := ((brS_cont T j).mono hUB).isOpen_inter_preimage hU hO
  have hW : IsOpen (O ∩ Rhat lam n m ⁻¹' (U ∩ brS b j ⁻¹' O)) := hO.inter (hV.preimage (Rhat_continuous hlam (by omega) hm))
  refine mem_of_superset (hW.mem_nhds ⟨hxO, ?_⟩) ?_
  · rw [mem_preimage, R_brS T j h0]; exact ⟨hy₀, hxO⟩
  · rintro x ⟨hx, hx1, hx2⟩
    exact ⟨_, hx1, hOi hx2 hx (R_brS T j (hUB _ hx1))⟩

theorem trap_off {x : Sph} (hx : x ∈ closure (Trap lam n m)) (h0 : (0 : ℂ) ∈ KC lam n m) : x ∉ Bas lam n m := by
  have hd : ∀ y ∈ Trap lam n m, y ∉ Bas lam n m := fun y h1 h2 => by
    have : Bas lam n m = Trap lam n m := (connectedComponentIn_eq h2).trans (connectedComponentIn_eq h1).symm
    exact h0 (this ▸ mem_connectedComponentIn zero_mem_basin)
  intro h
  obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 hx _ (isOpen_Bas hlam hn hm) h
  exact hd y h2 h1

/-- the domain `U_w` -/
theorem dom_word (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (h0 : (0 : ℂ) ∈ KC lam n m) (w : List (ZMod (n + m))) :
    IsOpen (BrS b w '' Trap lam n m) ∧ IsPreconnected (BrS b w '' Trap lam n m) ∧ BrS b w '' Trap lam n m ⊆ basin lam n m ∧
      frontier (BrS b w '' Trap lam n m) = BrS b w '' frontier (Trap lam n m) := by
  have hTo := isOpen_Trap hlam hn hm
  have hoff : ∀ x ∈ closure (Trap lam n m), x ∉ Bas lam n m := fun x hx => trap_off T hlam hn hm hx h0
  have hTb : Trap lam n m ⊆ basin lam n m := connectedComponentIn_subset _ _
  have hbas : BrS b w '' Trap lam n m ⊆ basin lam n m := by
    rintro _ ⟨x, hx, rfl⟩; exact (BrS_basin T hlam hn hm w (hoff x (subset_closure hx))).2 (hTb hx)
  have hop : IsOpen (BrS b w '' Trap lam n m) := by
    clear hbas
    induction w with
    | nil => change IsOpen ((fun x => x) '' _); rwa [image_id']
    | cons j w ih =>
      have : BrS b (j :: w) '' Trap lam n m = brS b j '' (BrS b w '' Trap lam n m) := by rw [image_image]; rfl
      rw [this]
      refine brS_open T hlam hn hm hG j ih ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩ h
        exact frontier_component_disjoint (isOpen_basin hlam hn hm) _ h ((BrS_basin T hlam hn hm w (hoff x (subset_closure hx))).2 (hTb hx))
      · rintro _ ⟨x, hx, rfl⟩; exact BrS_off T hlam hn hm w (hoff x (subset_closure hx))
  have hc : ContinuousOn (BrS b w) (closure (Trap lam n m)) := (BrS_cont T hlam hn hm w).mono hoff
  refine ⟨hop, isPreconnected_connectedComponentIn.image _ (hc.mono subset_closure), hbas, ?_⟩
  rw [hop.frontier_eq]
  apply subset_antisymm
  · rintro p ⟨hp1, hp2⟩
    have h1 : closure (BrS b w '' Trap lam n m) ⊆ BrS b w '' closure (Trap lam n m) :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed
    obtain ⟨x, hx, rfl⟩ := h1 hp1
    refine ⟨x, ?_, rfl⟩
    rw [hTo.frontier_eq]; exact ⟨hx, fun h => hp2 ⟨x, h, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hc.image_closure ⟨x, frontier_subset_closure hx, rfl⟩, fun h => ?_⟩
    have h1 := (BrS_basin T hlam hn hm w (hoff x (frontier_subset_closure hx))).1 (hbas h)
    exact frontier_component_disjoint (isOpen_basin hlam hn hm) _ hx h1

end Domains

/-! ### `PlaneInput` -/

namespace Sectors

variable {lam : ℂ} {n m : ℕ} {Φ : ℂ → Sph} [NeZero (n + m)] {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀)
  (D : DiscCoord lam n m Φ) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : Schoenflies)
  (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))

/-- the domain bounded by the curve `bd E` -/
noncomputable def dom (lam : ℂ) (n m : ℕ) [NeZero (n + m)] (b : ZMod (n + m) → ℂ → ℂ) : Comp (n + m) → Set Sph
  | none => Bas lam n m
  | some w => BrS b w '' Trap lam n m

theorem coe_G (w : List (ZMod (n + m))) (x : Julia lam n m) :
    ((((T.input D hlam hn hm hS hG).sys hlam hn hm).G w x : Julia lam n m) : Sph) = BrS b w x := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [BrS, ← ih]; rfl

theorem dom_spec (E : Comp (n + m)) : IsOpen (dom lam n m b E) ∧ IsPreconnected (dom lam n m b E) ∧ (dom lam n m b E).Nonempty ∧
    dom lam n m b E ⊆ basin lam n m ∧
    frontier (dom lam n m b E) = Subtype.val '' ((T.input D hlam hn hm hS hG).sys hlam hn hm).bd E := by
  cases E with
  | none =>
    refine ⟨isOpen_Bas hlam hn hm, isPreconnected_connectedComponentIn, ⟨∞, mem_connectedComponentIn infty_mem_basin⟩,
      connectedComponentIn_subset _ _, ?_⟩
    ext x; constructor
    · intro hx
      exact ⟨⟨x, frontier_Bas_subset hlam hn hm hx⟩, ((T.input D hlam hn hm hS hG).sys_β hlam hn hm _).2 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ((T.input D hlam hn hm hS hG).sys_β hlam hn hm y).1 hy
  | some w =>
    obtain ⟨h1, h2, h3, h4⟩ := dom_word T.toBranches hlam hn hm hG (D.zero_mem_KC hn) w
    refine ⟨h1, h2, ⟨_, ⟨_, mem_connectedComponentIn zero_mem_basin, rfl⟩⟩, h3, ?_⟩
    change frontier (BrS b w '' Trap lam n m) = _
    rw [h4]
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨⟨y, frontier_Trap_subset hlam hn hm hy⟩, ((T.input D hlam hn hm hS hG).sys_τ hlam hn hm _).2 hy, rfl⟩,
        T.coe_G D hlam hn hm hS hG w _⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, ((T.input D hlam hn hm hS hG).sys_τ hlam hn hm y).1 hy, (T.coe_G D hlam hn hm hS hG w y).symm⟩

theorem basin_J {x : Sph} (h : x ∈ basin lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : x ∉ Julia lam n m := fun hx => by
  have h1 : x ∈ frontier (basin lam n m) := hx
  rw [(isOpen_basin hlam hn hm).frontier_eq] at h1; exact h1.2 h

theorem dense_sys (x : Julia lam n m) : x ∈ closure (⋃ k, {y | ((T.input D hlam hn hm hS hG).sys hlam hn hm).R^[k] y ∈
    ((T.input D hlam hn hm hS hG).sys hlam hn hm).β}) := by
  rw [closure_subtype]
  refine closure_mono ?_ (julia_dense hlam hn hm x.2)
  rintro y hy
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  have hyJ : y ∈ Julia lam n m := by
    have h1 : (Rhat lam n m)^[k] y ∈ Julia lam n m := frontier_Bas_subset hlam hn hm hk
    clear hk
    induction k with
    | zero => exact h1
    | succ k ih => rw [iterate_succ_apply', R_mem_Julia hlam hn hm] at h1; exact ih h1
  refine ⟨⟨y, hyJ⟩, mem_iUnion.2 ⟨k, ?_⟩, rfl⟩
  change _ ∈ ((T.input D hlam hn hm hS hG).sys hlam hn hm).β
  rw [(T.input D hlam hn hm hS hG).sys_β hlam hn hm]
  have hit : ∀ (k : ℕ) (x : Julia lam n m), ((((T.input D hlam hn hm hS hG).sys hlam hn hm).R^[k] x : Julia lam n m) : Sph)
      = (Rhat lam n m)^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  rw [hit]; exact hk

/-- **All fields of `PlaneInput`** (Lemma 5.1(a), Proposition 4.2(b), Proposition 6.2(b) for two points) -/
theorem planeInput : (T.input D hlam hn hm hS hG).PlaneInput hlam hn hm := by
  set I := T.input D hlam hn hm hS hG with hI
  have hcont := T.input_cont D hlam hn hm hS hG
  have hγ : Continuous (I.toAngleData hlam hn hm).γ := Continuous.subtype_mk (continuous_coe.comp I.rays.cont_γ) _
  have hδ : Continuous (I.toAngleData hlam hn hm).δ := Continuous.subtype_mk (continuous_coe.comp I.rays.cont_δ) _
  have hg : ∀ j, Continuous ((I.toAngleData hlam hn hm).g j) := I.sys_g_continuous hlam hn hm hcont
  have hR : Continuous (I.toAngleData hlam hn hm).R :=
    Continuous.subtype_mk ((Rhat_continuous hlam (by omega) hm).comp continuous_subtype_val) _
  refine ⟨julia_connected I hlam hn hm hcont, hcont, fun x y hxy => ⟨fun h => ?_, ?_⟩⟩
  · exact (I.toAngleData hlam hn hm).cut_only_if hg hR hγ hδ (T.dense_sys D hlam hn hm hS hG) hxy h
  · rintro ⟨E, E', hne, h1, h2, h3, h4⟩ hcon
    obtain ⟨o, c, ne, sb, fr⟩ := T.dom_spec D hlam hn hm hS hG E
    obtain ⟨o', c', ne', sb', fr'⟩ := T.dom_spec D hlam hn hm hS hG E'
    -- the curves as images of the circle
    have hpar : ∀ E : Comp (n + m), ∃ e : Circle → Sph, Continuous e ∧ Injective e ∧ range e = Subtype.val '' (I.sys hlam hn hm).bd E := by
      intro E
      obtain ⟨e, he, hi, hr⟩ := (I.toAngleData hlam hn hm).param hγ hδ hg E
      let h := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
      refine ⟨fun z => (e (h.symm z) : Sph), continuous_subtype_val.comp (he.comp h.symm.continuous),
        fun a b hab => h.symm.injective (hi (Subtype.ext hab)), ?_⟩
      change _ = Subtype.val '' (I.toAngleData hlam hn hm).toSystem.bd E
      rw [← hr, ← range_comp]
      exact h.symm.surjective.range_comp fun t => (e t : Sph)
    obtain ⟨e, he, hi, hr⟩ := hpar E
    obtain ⟨e', he', hi', hr'⟩ := hpar E'
    have hbJ : ∀ E, Disjoint (dom lam n m b E) (Julia lam n m) := fun E =>
      Set.disjoint_left.2 fun p hp => basin_J ((T.dom_spec D hlam hn hm hS hG E).2.2.2.1 hp) hlam hn hm
    -- the domains are different components of the basin
    have hsub : ∀ E E' : Comp (n + m), (dom lam n m b E ∩ dom lam n m b E').Nonempty → dom lam n m b E ⊆ dom lam n m b E' := by
      intro E E' h
      obtain ⟨o, c, -, sb, -⟩ := T.dom_spec D hlam hn hm hS hG E
      obtain ⟨o', -, -, -, fr'⟩ := T.dom_spec D hlam hn hm hS hG E'
      refine c.subset_of_closure_inter_subset o' h ?_
      rintro p ⟨hp1, hp2⟩
      by_contra hp3
      have : p ∈ frontier (dom lam n m b E') := o'.frontier_eq ▸ ⟨hp1, hp3⟩
      rw [fr'] at this
      obtain ⟨q, -, rfl⟩ := this
      exact basin_J (sb hp2) hlam hn hm q.2
    have hdis : Disjoint (dom lam n m b E) (dom lam n m b E') := by
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hcon'
      have h5 := nonempty_iff_ne_empty.2 hcon'
      have h6 := subset_antisymm (hsub E E' h5) (hsub E' E (by rwa [inter_comm]))
      have h7 : (I.sys hlam hn hm).bd E = (I.sys hlam hn hm).bd E' :=
        (Subtype.val_injective.image_injective) (fr.symm.trans ((congrArg frontier h6).trans fr'))
      -- all points of the curve would be contact points of one level
      have hfin : ((I.sys hlam hn hm).bd E).Finite := by
        refine (((I.sys hlam hn hm).finite_level (max (dep E) (dep E') - 1)).biUnion fun w _ => (I.sys hlam hn hm).K_finite w).subset fun p hp => ?_
        obtain ⟨-, k, hk, hkc⟩ := (I.sys hlam hn hm).contact_level hne hp (h7 ▸ hp)
        obtain ⟨w, hw, hwp⟩ := (I.sys hlam hn hm).G_cover k p
        exact mem_iUnion₂.2 ⟨w, by change w.length = _; omega, ⟨_, hkc, hwp⟩⟩
      have h8 : (range e).Finite := hr ▸ hfin.image _
      have h9 : Finite Circle := (finite_range_iff hi).1 h8
      have h10 : Infinite Circle := by
        have : Infinite UnitAddCircle := by
          have h := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image (f := fun s : ℝ => (s : UnitAddCircle)) fun s hs t ht h => by
            have h1 : ((s - t : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, show (s : UnitAddCircle) = t from h, sub_self]
            exact sub_eq_zero.1 (coe_small h1 (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1]))
          exact Set.infinite_univ_iff.1 (h.mono (subset_univ _))
        exact (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).toEquiv.infinite_iff.1 this
      exact not_finite Circle
    refine separate_pair hS o c ne o' c' ne' hdis (hbJ E) (hbJ E') he hi (fr.trans hr.symm) he' hi' (fr'.trans hr'.symm)
      (by rw [hr]; rintro _ ⟨p, -, rfl⟩; exact p.2) (x := x) (y := y) (hr ▸ ⟨x, h1, rfl⟩) (hr ▸ ⟨y, h2, rfl⟩) (hr' ▸ ⟨x, h3, rfl⟩)
      (hr' ▸ ⟨y, h4, rfl⟩) (fun h => hxy (Subtype.ext h)) ?_
    have : Julia lam n m \ {(x : Sph), (y : Sph)} = Subtype.val '' ({x, y}ᶜ : Set (Julia lam n m)) := by
      ext p; constructor
      · rintro ⟨hp, hpP⟩
        exact ⟨⟨p, hp⟩, fun h => hpP (h.elim (fun h => Or.inl (congrArg Subtype.val h)) fun h => Or.inr (congrArg Subtype.val h)), rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2, fun h => hq (h.elim (fun h => Or.inl (Subtype.ext h)) fun h => Or.inr (Subtype.ext h))⟩
    rw [this]
    exact hcon.image _ continuous_subtype_val.continuousOn

end Sectors

end Gasket
