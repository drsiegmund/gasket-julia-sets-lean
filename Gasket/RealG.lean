import Gasket.Contact
import Gasket.Reflect
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lemma 8.3(b): hypothesis (G) fails for `λ > 0`, and for all real `λ` if `n` is odd
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open OnePoint hiding some

/-- A continuous injective self-map `h` of the circle with `h(θ + 1/N) = h(θ) - 1/N` has at most one fixed point besides a given one. -/
theorem reflection_fixed {N : ℕ} (hN : 3 ≤ N) {h : UnitAddCircle → UnitAddCircle} (hc : Continuous h) (hi : Injective h)
    (hr : ∀ θ, h (θ + ((1 / N : ℝ) : UnitAddCircle)) = h θ - ((1 / N : ℝ) : UnitAddCircle)) {x : ℝ}
    (hx : h x = x) {a b : UnitAddCircle} (ha : h a = a) (hb : h b = b) (hax : a ≠ x) (hbx : b ≠ x) : a = b := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) x
  have es : e.source = Ioo x (x + 1) := rfl
  have et : e.target = {(x : UnitAddCircle)}ᶜ := rfl
  have ee : ∀ s : ℝ, e s = (s : UnitAddCircle) := fun _ => rfl
  have hne : ∀ s ∈ Ioo x (x + 1), h (s : UnitAddCircle) ∈ e.target := by
    intro s hs
    rw [et, mem_compl_singleton_iff, ← hx]
    intro h1
    have h2 := e.map_source hs
    rw [et, ee] at h2
    exact h2 (hi h1)
  let f : ℝ → ℝ := fun s => e.symm (h (s : UnitAddCircle))
  have hf : ContinuousOn f (Ioo x (x + 1)) :=
    e.continuousOn_symm.comp (hc.comp (AddCircle.continuous_mk' 1)).continuousOn hne
  have hfi : InjOn f (Ioo x (x + 1)) := by
    intro s hs s' hs' h1
    have h2 := hi (e.symm.injOn (hne s hs) (hne s' hs') h1)
    exact e.injOn hs hs' h2
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have t0 : (0 : ℝ) < 1 / N := by positivity
  have t1 : (1 / N : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hNr
  have fval : ∀ s s' : ℝ, s' ∈ Ioo x (x + 1) → h (s : UnitAddCircle) = (s' : UnitAddCircle) → f s = s' := by
    intro s s' hs' h1
    change e.symm (h (s : UnitAddCircle)) = s'
    rw [h1, ← ee, e.left_inv hs']
  have c1 : ((x + 1 / N : ℝ) : UnitAddCircle) = x + ((1 / N : ℝ) : UnitAddCircle) := AddCircle.coe_add _ _ _
  have c2 : ((x + 1 / N + 1 / N : ℝ) : UnitAddCircle) = x + ((1 / N : ℝ) : UnitAddCircle) + ((1 / N : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, c1]
  have p1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
  have f1 : f (x + 1 / N) = x + 1 - 1 / N := fval _ _ ⟨by linarith, by linarith⟩ (by
    rw [c1, hr, hx, AddCircle.coe_sub, AddCircle.coe_add, p1, add_zero])
  have f2 : f (x + 1 / N + 1 / N) = x + 1 - 1 / N - 1 / N := fval _ _ ⟨by linarith, by linarith⟩ (by
    rw [c2, hr, hr, hx, AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_add, p1, add_zero])
  have m1 : x + 1 / N ∈ Ioo x (x + 1) := ⟨by linarith, by linarith⟩
  have m2 : x + 1 / N + 1 / N ∈ Ioo x (x + 1) := ⟨by linarith, by linarith⟩
  have hanti : StrictAntiOn f (Ioo x (x + 1)) := by
    rcases hf.strictMonoOn_of_injOn_Ioo (by linarith) hfi with h1 | h1
    · have := h1 m1 m2 (by linarith)
      rw [f1, f2] at this; linarith
    · exact h1
  have lift : ∀ a : UnitAddCircle, h a = a → a ≠ x → ∃ s ∈ Ioo x (x + 1), (s : UnitAddCircle) = a ∧ f s = s := by
    intro a ha hax
    have h1 : a ∈ e.target := hax
    have h2 : ((e.symm a : ℝ) : UnitAddCircle) = a := e.right_inv h1
    exact ⟨e.symm a, e.map_target h1, h2, fval _ _ (e.map_target h1) (by rw [h2, ha])⟩
  obtain ⟨s, hs, rfl, h1⟩ := lift a ha hax
  obtain ⟨s', hs', rfl, h2⟩ := lift b hb hbx
  rcases lt_trichotomy s s' with h3 | h3 | h3
  · have := hanti hs hs' h3; rw [h1, h2] at this; linarith
  · rw [h3]
  · have := hanti hs' hs h3; rw [h1, h2] at this; linarith

variable {lam : ℂ} {n m : ℕ} {γ δ : UnitAddCircle → ℂ}

theorem rot_mem_range (h : RayData lam n m γ δ) (hN : n + m ≠ 0) {w z : ℂ} (hw : w ^ (n + m) = 1) (hz : z ∈ range γ) :
    w * z ∈ range γ := by
  have : NeZero (n + m) := ⟨hN⟩
  obtain ⟨k, -, rfl⟩ := (omega_prim hN).eq_pow_of_pow_eq_one hw
  obtain ⟨θ, rfl⟩ := hz
  exact ⟨_, rot_iterate h.rot_γ k θ⟩

/-- `0 ∉ B` -/
theorem zero_notMem_Bas (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : RayData lam n m γ δ)
    (hγ : range (fun θ => (γ θ : Sph)) = frontier (Bas lam n m)) (hδ : range (fun t => (δ t : Sph)) = frontier (Trap lam n m))
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) : ((0 : ℂ) : Sph) ∉ Bas lam n m := by
  intro h0
  have h1 : Trap lam n m = Bas lam n m := (connectedComponentIn_eq h0).symm
  have h2 := corollary_3_4 h hlam hn hm hγ hδ hG
  rw [h1, inter_self] at h2
  have hfin : (Crit lam n m).Finite := by
    refine (Polynomial.finite_setOf_isRoot (p := (Polynomial.X ^ (n + m) - Polynomial.C (m * lam / n : ℂ)))
      (Polynomial.X_pow_sub_C_ne_zero (by omega) _)).subset fun z hz => ?_
    have : z ^ (n + m) = m * lam / n := hz
    simp [Polynomial.IsRoot, this]
  have h3 : (range fun θ => (γ θ : Sph)).Finite := by rw [hγ, h2]; exact hfin.image _
  have h4 : Injective fun θ => (γ θ : Sph) := coe_injective.comp (theoremA hn hm h).1.injective
  have h5 : Finite UnitAddCircle := finite_range_iff h4 |>.1 h3
  have h6 : (Ico (0 : ℝ) 1).Finite := Finite.of_injOn (f := fun s : ℝ => (s : UnitAddCircle)) (mapsTo_univ _ _)
    (fun s hs s' hs' e => (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hs) (by simpa using hs')).1 e)
    finite_univ
  exact Ico_infinite one_pos h6

/-- every ray from `0` to `∞` meets `β` -/
theorem ray_meets (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h0 : ((0 : ℂ) : Sph) ∉ Bas lam n m) {z : ℂ} (hz : z ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ ((r * z : ℂ) : Sph) ∈ frontier (Bas lam n m) := by
  let f : ℝ → Sph := fun r => ((r * z : ℂ) : Sph)
  have hf : Continuous f := continuous_coe.comp (by fun_prop)
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hr : ((3 + ‖lam‖ + 1) / ‖z‖) ∈ Ici (0 : ℝ) := mem_Ici.2 (by positivity)
  have h1 : f ((3 + ‖lam‖ + 1) / ‖z‖) ∈ Bas lam n m := by
    refine (isPreconnected_nbInf (by positivity)).subset_connectedComponentIn (infty_mem_nbInf _)
      (nbInf_subset_basin (lam := lam) (m := m) hn) (coe_mem_nbInf.2 ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr, div_mul_cancel₀ _ hz'.ne']; linarith
  have h2 : f 0 ∉ Bas lam n m := by simpa [f] using h0
  by_contra hcon
  push Not at hcon
  have hB := isOpen_Bas (lam := lam) hlam hn hm
  have hfr : ∀ r ∈ Ici (0 : ℝ), f r ∉ Bas lam n m → f r ∈ (closure (Bas lam n m))ᶜ := fun r hr h3 h4 =>
    hcon r hr (by rw [hB.frontier_eq]; exact ⟨h4, h3⟩)
  obtain ⟨y, -, h3, h4⟩ := (isPreconnected_Ici.image f hf.continuousOn) _ _ hB isClosed_closure.isOpen_compl
    (by rintro _ ⟨r, hr, rfl⟩
        by_cases h3 : f r ∈ Bas lam n m
        · exact Or.inl h3
        · exact Or.inr (hfr r hr h3))
    ⟨_, ⟨_, hr, rfl⟩, h1⟩ ⟨_, ⟨0, self_mem_Ici, rfl⟩, hfr 0 self_mem_Ici h2⟩
  exact h4 (subset_closure h3)

/-- **Lemma 8.3(b)** (given the statements on rays in Lemmas 2.4 and 3.2): let `λ ≠ 0` be real, and `λ > 0` or `n` odd.
Then (G) fails: not all free critical points lie on `β = ∂B`. -/
theorem lemma_8_3_b {l : ℝ} (hl : l ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hsign : 0 < l ∨ Odd n) (h : RayData (l : ℂ) n m γ δ)
    (hγ : range (fun θ => (γ θ : Sph)) = frontier (Bas (l : ℂ) n m))
    (hδ : range (fun t => (δ t : Sph)) = frontier (Trap (l : ℂ) n m)) :
    ¬ ∀ c ∈ Crit (l : ℂ) n m, (c : Sph) ∈ frontier (Bas (l : ℂ) n m) := by
  intro hG
  have hlam : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN : n + m ≠ 0 := by omega
  have hiff : ∀ z : ℂ, (z : Sph) ∈ frontier (Bas (l : ℂ) n m) ↔ z ∈ range γ := by
    intro z; rw [← hγ]
    exact ⟨fun ⟨θ, e⟩ => ⟨θ, coe_injective e⟩, fun ⟨θ, e⟩ => ⟨θ, congrArg _ e⟩⟩
  obtain ⟨c, hcN⟩ := IsAlgClosed.exists_pow_nat_eq (m * l / n : ℂ) (Nat.pos_of_ne_zero hN)
  have hc : c ∈ Crit (l : ℂ) n m := hcN
  have hc0 : c ≠ 0 := crit_ne_zero hlam (by omega) hm hc
  have hcc : conj c ≠ 0 := by simpa using hc0
  have hnc : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hncC : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hnc.ne'
  set q : ℝ := m * l / n with hq
  have hcq : c ^ (n + m) = (q : ℂ) := by rw [hcN, hq]; push_cast; rfl
  -- the reflection in the line `ℝ c`
  set u : ℂ := c / conj c with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_div, RCLike.norm_conj, div_self hnc.ne']
  have huN : u ^ (n + m) = 1 := by
    rw [hu, div_pow, ← map_pow, hcq, conj_ofReal, div_self]
    rw [← hcq]; exact pow_ne_zero _ hc0
  have hufix : ∀ r : ℝ, u * conj (r * c) = r * c := by
    intro r; rw [map_mul, conj_ofReal, hu]; field_simp
  have hbas := refl_mem_basin (lam := (l : ℂ)) (n := n) (m := m) (conj_ofReal l) hu1 huN
  have hF : ∀ z : ℂ, z ∈ range γ → u * conj z ∈ range γ := by
    intro z hz
    rw [← hiff] at hz ⊢
    exact (homeo_component hbas infty_mem_basin (z : Sph)).2 hz
  have emb := (theoremA hn hm h).1
  choose f hf using fun θ => hF (γ θ) ⟨θ, rfl⟩
  have hfc : Continuous f := by
    rw [emb.isEmbedding.continuous_iff]
    have : γ ∘ f = fun θ => u * conj (γ θ) := funext hf
    rw [this]; exact continuous_const.mul (continuous_conj.comp h.cont_γ)
  have hu0 : u ≠ 0 := div_ne_zero hc0 hcc
  have hfi : Injective f := by
    intro a b hab
    have h1 : u * conj (γ a) = u * conj (γ b) := by rw [← hf, ← hf, hab]
    exact emb.injective ((starRingEnd ℂ).injective (mul_left_cancel₀ hu0 h1))
  have hω0 := omega_ne_zero (n + m)
  have hωn : ‖omega (n + m)‖ = 1 := (omega_prim hN).norm'_eq_one hN
  have hωc : omega (n + m) * conj (omega (n + m)) = 1 := by rw [mul_conj, normSq_eq_norm_sq, hωn]; simp
  have hfr : ∀ θ, f (θ + ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle)) = f θ - ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle) := by
    intro θ
    apply emb.injective
    have h1 := h.rot_γ (f θ - ((1 / (n + m : ℕ) : ℝ) : UnitAddCircle))
    rw [sub_add_cancel, hf] at h1
    apply mul_left_cancel₀ hω0
    rw [← h1, hf, h.rot_γ, map_mul]
    linear_combination (u * conj (γ θ)) * hωc
  -- fixed points of `f` are the points of `β` on the line `ℝ c`
  have hfixp : ∀ θ (r : ℝ), γ θ = r * c → f θ = θ := by
    intro θ r e
    apply emb.injective
    rw [hf, e, hufix]
  -- `c`
  obtain ⟨θc, hθc⟩ := (hiff c).1 (hG c hc)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θc
  change γ (x : UnitAddCircle) = c at hθc
  -- a rotated critical value
  set w : ℂ := c ^ (n - 1) / (‖c‖ : ℂ) ^ (n - 1) with hw
  have hwN : w ^ (n + m) = 1 := by
    have habs : (‖c‖ : ℂ) ^ (n + m) = ((|q| : ℝ) : ℂ) := by
      rw [← ofReal_pow, ← norm_pow, hcq, norm_real, Real.norm_eq_abs]
    have hq0 : q ≠ 0 := by
      intro e; rw [e, ofReal_zero] at hcq; exact pow_ne_zero _ hc0 hcq
    have hqq : q ^ (n - 1) = |q| ^ (n - 1) := by
      rcases hsign with h1 | h1
      · rw [abs_of_nonneg (by rw [hq]; positivity)]
      · have : Even (n - 1) := Nat.Odd.sub_odd h1 odd_one
        exact (this.pow_abs q).symm
    rw [hw, div_pow, pow_right_comm c, pow_right_comm (‖c‖ : ℂ), habs, hcq, ← ofReal_pow, ← ofReal_pow, hqq, div_self]
    rw [ofReal_ne_zero, ← hqq]; exact pow_ne_zero _ hq0
  have hw0 : w ≠ 0 := by rintro e; rw [e, zero_pow hN] at hwN; exact zero_ne_one hwN
  set s : ℝ := (1 + (m : ℝ)⁻¹ * n) * ‖c‖ ^ (n - 1) with hs
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs0 : 0 < s := by positivity
  have hv : R (l : ℂ) n m c = w * (s * c) := by
    have e1 : (l : ℂ) = (m : ℂ)⁻¹ * n * (c ^ n * c ^ m) := by rw [← pow_add, hcN]; field_simp
    have e2 : c ^ n = c ^ (n - 1) * c := by rw [← pow_succ]; congr 1; omega
    have e3 : (l : ℂ) / c ^ m = (m : ℂ)⁻¹ * n * c ^ n := by
      rw [div_eq_iff (pow_ne_zero _ hc0)]; linear_combination e1
    have e4 : (‖c‖ : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hncC
    rw [R, e3, e2, hw, hs]; push_cast; field_simp
  have hvβ : R (l : ℂ) n m c ∈ range γ := by rw [← hθc, h.R_γ]; exact ⟨_, rfl⟩
  have hsc : (s * c : ℂ) ∈ range γ := by
    have h1 := rot_mem_range h hN (w := w⁻¹) (by rw [inv_pow, hwN, inv_one]) hvβ
    rwa [hv, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul] at h1
  have hsne : (s * c : ℂ) ≠ c := by
    intro e
    have hJ : ∀ c ∈ Crit (l : ℂ) n m, (c : Sph) ∈ Julia (l : ℂ) n m := fun c hc => frontier_Bas_subset hlam hn hm (hG c hc)
    have hwc : w * c ∈ Crit (l : ℂ) n m := by
      change (w * c) ^ (n + m) = _
      rw [mul_pow, hwN, one_mul]; exact hcN
    refine lemma_2_8 hlam (by omega) hm hJ hc hwc (k := 1) le_rfl ?_
    rw [iterate_one, Rhat_coe hc0, hv, e]
  -- a point of `β` on the opposite half-line
  obtain ⟨r, hr, hrβ⟩ := ray_meets hlam hn hm (zero_notMem_Bas hlam hn hm h hγ hδ hG) (neg_ne_zero.2 hc0)
  obtain ⟨a, ha⟩ := hsc
  obtain ⟨b, hb⟩ := (hiff _).1 hrβ
  have hr0 : r ≠ 0 := by rintro rfl; exact h.ne_γ b (by rw [hb]; simp)
  have hrpos : 0 < r := lt_of_le_of_ne hr hr0.symm
  have hb' : γ b = ((-r : ℝ) : ℂ) * c := by rw [hb]; push_cast; ring
  have key : ∀ t t' : ℝ, (t * c : ℂ) = t' * c → t = t' := fun t t' e => by exact_mod_cast mul_right_cancel₀ hc0 e
  have hab := reflection_fixed (N := n + m) (by omega) hfc hfi hfr (x := x) (hfixp _ 1 (by rw [hθc]; simp))
    (hfixp a s ha) (hfixp b (-r) hb') (by rintro rfl; exact hsne (ha.symm.trans hθc)) (by
      rintro rfl
      have := key (-r) 1 (by rw [← hb', hθc]; simp)
      linarith)
  have := key s (-r) (by rw [← ha, ← hb', hab])
  linarith

end Gasket
