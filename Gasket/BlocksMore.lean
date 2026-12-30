import Gasket.StepsSetting
import Gasket.BlocksBase
import Gasket.BlocksPoly
import Gasket.CutSets
import Gasket.Classification
import Gasket.PiecesFull
import Gasket.StepsMore

/-!
# The blocks of Lemma 2.3, Lemma 3.2, Proposition 5.6, Proposition 6.2, Lemma 6.5 (Blocks 2 and 4) and Lemma 8.1

Every block is a theorem here, with the statement of the text. `lemma_2_3_block1` is Block 1 in the proof of Lemma 2.3, and so on.
At the end there are two further formulas of the text: the addition to Theorem F(a) on the sign of `h_l`, and the sequence of `c_i` in Lemma 8.9.
-/

namespace Gasket.BlocksMore

open Complex Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

/-! ### Lemma 2.3 (Boundary extension) -/

section ext

/-- `C(ζ)`, the intersection of the closures of `ψ(D_ε(ζ))` over `ε > 0`, where `D_ε(ζ) = {w ∈ D : |w - ζ| < ε}` -/
def cluster (ψ : ℂ → Sph) (ζ : ℂ) : Set Sph := ⋂ ε : {ε : ℝ // 0 < ε}, closure (ψ '' (Metric.ball ζ ε ∩ Metric.ball 0 1))

variable {ψ : ℂ → Sph} {ζ : ℂ}

theorem cluster_seq : cluster ψ ζ = ⋂ i : ℕ, closure (ψ '' (Metric.ball ζ (1 / ((i : ℝ) + 1)) ∩ Metric.ball 0 1)) := by
  apply subset_antisymm
  · exact fun x hx => mem_iInter.2 fun i => mem_iInter.1 hx ⟨_, Nat.one_div_pos_of_nat⟩
  · intro x hx
    refine mem_iInter.2 fun ε => ?_
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt ε.2
    exact closure_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball hi.le))) (mem_iInter.1 hx i)

/-- "This is the set of all limits of sequences `ψ(w_k)` with `w_k ∈ D` and `w_k → ζ`" (in the form of cluster values) -/
theorem mem_cluster {y : Sph} : y ∈ cluster ψ ζ ↔ MapClusterPt y (𝓝[Metric.ball 0 1] ζ) ψ := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h s hs hcon
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hcon
    obtain ⟨_, hy, w, hw, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 h ⟨ε, hε⟩) s hs
    exact h1 hw hy
  · intro h
    refine mem_iInter.2 fun ε => mem_closure_iff_nhds.2 fun s hs => ?_
    obtain ⟨w, hw, hw'⟩ := ((h s hs).and_eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ ε.2)) self_mem_nhdsWithin)).exists
    exact ⟨_, hw, w, hw', rfl⟩

/-- **Lemma 2.3, Block 1** (`C(ζ)` is connected): `C(ζ)` is not empty, compact and connected. -/
theorem lemma_2_3_block1 (hψ : ContinuousOn ψ (Metric.ball 0 1)) (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    (cluster ψ ζ).Nonempty ∧ IsCompact (cluster ψ ζ) ∧ IsConnected (cluster ψ ζ) := by
  have h : IsCompact (cluster ψ ζ) ∧ IsConnected (cluster ψ ζ) := by
    rw [cluster_seq]
    refine StepsSetting.ext_1 (fun i j hij => ?_) (fun i => isClosed_closure) fun i => ⟨?_, ?_⟩
    · exact closure_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball (Nat.one_div_le_one_div hij))))
    · rw [closure_nonempty_iff, image_nonempty]
      rw [← closure_ball (0 : ℂ) one_ne_zero] at hζ
      exact mem_closure_iff_nhds.1 hζ _ (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat)
    · exact ((((convex_ball _ _).inter (convex_ball _ _)).isPreconnected).image _ (hψ.mono inter_subset_right)).closure
  exact ⟨h.2.nonempty, h⟩

variable {Q : Sph → Sph} {Ψ : ℂ → Sph}

/-- the first formula of the reason: `Q(C(ζ)) ⊆ {Ψ(ζ)}` -/
theorem ext_image (hQ : Continuous Q) (hΨ : ContinuousOn Ψ (Metric.closedBall 0 1)) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q (ψ z) = Ψ z)
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) : cluster ψ ζ ⊆ Q ⁻¹' {Ψ ζ} := by
  intro y hy
  have h1 : MapClusterPt (Q y) (𝓝[Metric.ball 0 1] ζ) (Q ∘ ψ) := (mem_cluster.1 hy).continuousAt_comp hQ.continuousAt
  have h2 : Tendsto (Q ∘ ψ) (𝓝[Metric.ball 0 1] ζ) (𝓝 (Ψ ζ)) :=
    Tendsto.congr' (eventually_nhdsWithin_of_forall fun x hx => (h x hx).symm) ((hΨ ζ hζ).mono Metric.ball_subset_closedBall)
  have h3 : (𝓝 (Q y) ⊓ 𝓝 (Ψ ζ)).NeBot := ClusterPt.neBot (ClusterPt.mono h1 h2)
  exact eq_of_nhds_neBot h3

/-- **Lemma 2.3, Block 2** (`C(ζ)` is a point) -/
theorem lemma_2_3_block2 (hψ : ContinuousOn ψ (Metric.ball 0 1)) (hQ : Continuous Q) (hfin : ∀ y, (Q ⁻¹' {y}).Finite)
    (hΨ : ContinuousOn Ψ (Metric.closedBall 0 1)) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q (ψ z) = Ψ z) (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    ∃ y, cluster ψ ζ = {y} :=
  StepsSetting.ext_4 (lemma_2_3_block1 hψ hζ).2.2 (hfin _) (ext_image hQ hΨ h hζ)

/-- **Lemma 2.3, Block 3** (The extension is continuous): every map `ψ'` which is `ψ` on the disc and the point of `C(ζ)` at every boundary point `ζ`
is continuous on the closed disc, and `Q ∘ ψ' = Ψ` there. -/
theorem lemma_2_3_block3 (hψ : ContinuousOn ψ (Metric.ball 0 1)) (hQ : Continuous Q) (hfin : ∀ y, (Q ⁻¹' {y}).Finite)
    (hΨ : ContinuousOn Ψ (Metric.closedBall 0 1)) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q (ψ z) = Ψ z) {ψ' : ℂ → Sph}
    (h1 : EqOn ψ' ψ (Metric.ball 0 1)) (h2 : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, cluster ψ ζ = {ψ' ζ}) :
    ContinuousOn ψ' (Metric.closedBall 0 1) ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Q (ψ' z) = Ψ z := by
  have hcb : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨φ, a1, a2, a3⟩ := boundary_extension hψ hQ hfin (fun ζ _ => ball_conn ζ) (hcb ▸ hΨ) h
  rw [hcb] at a1 a3
  -- the continuous extension takes at `ζ` the only value in `C(ζ)`
  have e : EqOn ψ' φ (Metric.closedBall 0 1) := by
    intro z hz
    rcases (mem_cb.1 hz).lt_or_eq with h3 | h3
    · rw [h1 (mem_b.2 h3), a2 z (mem_b.2 h3)]
    · have hne : (𝓝[Metric.ball 0 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcb ▸ hz)
      have t : Tendsto ψ (𝓝[Metric.ball 0 1] z) (𝓝 (φ z)) :=
        Tendsto.congr' (eventually_nhdsWithin_of_forall fun x hx => a2 x hx) ((a1 z hz).mono Metric.ball_subset_closedBall)
      have : φ z ∈ cluster ψ z := mem_cluster.2 t.mapClusterPt
      rw [h2 z (mem_s.2 h3)] at this; exact this.symm
  exact ⟨a1.congr e, fun z hz => by rw [e hz]; exact a3 z hz⟩

/-- **Lemma 2.3, Block 4** (The injective case), for the continuous extension `ψ'` of the previous block -/
theorem lemma_2_3_block4 {V : Set Sph} (hψ : ContinuousOn ψ (Metric.ball 0 1)) (hi : InjOn ψ (Metric.ball 0 1))
    (ho : ∀ s ⊆ Metric.ball (0 : ℂ) 1, IsOpen s → IsOpen (ψ '' s)) (himg : ψ '' Metric.ball 0 1 = V)
    (hQ : Continuous Q) (hfin : ∀ y, (Q ⁻¹' {y}).Finite) (hΨ : ContinuousOn Ψ (Metric.closedBall 0 1)) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q (ψ z) = Ψ z)
    {ψ' : ℂ → Sph} (h1 : ContinuousOn ψ' (Metric.closedBall 0 1)) (h2 : EqOn ψ' ψ (Metric.ball 0 1)) (hinj : InjOn Ψ (Metric.closedBall 0 1)) :
    (∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure V, ∀ z, (e z : Sph) = ψ' z) ∧ JordanDomain V ∧ ∃ q : closure V ≃ₜ Q '' closure V, ∀ x, (q x : Sph) = Q x := by
  obtain ⟨φ, a1, a2, -, -, -, a6⟩ := lemma_2_3 hψ hi ho himg hQ hfin hΨ h
  obtain ⟨-, ⟨e, he⟩, a7, a8⟩ := a6 hinj
  refine ⟨⟨e, fun z => ?_⟩, a7, a8⟩
  have hcb : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  have a2' : EqOn φ ψ (Metric.ball 0 1) := a2
  have : EqOn φ ψ' (Metric.closedBall 0 1) := (a2'.trans h2.symm).of_subset_closure a1 h1 Metric.ball_subset_closedBall hcb.ge
  rw [he]; exact this z.2

end ext

variable {lam mu : ℂ} {n m n' m' : ℕ}

/-! ### Lemma 3.2 (Rays do not cross) -/

/-- the closed ray with the angle `θ`, from the centre `Φ(0)` to the landing point; for `B` the centre is `∞` -/
def ray (Φ : ℂ → Sph) (θ : ℝ) : Set Sph := (fun t : ℝ => Φ (t * ee (-(θ : UnitAddCircle)))) '' Icc 0 1

/-- the sector `V_i` of the rays with angles in `(a, b)`, without centre and landing points -/
def sector (Φ : ℂ → Sph) (a b : ℝ) : Set Sph := (fun p : ℝ × ℝ => Φ (p.1 * ee (-((p.2 : ℝ) : UnitAddCircle)))) '' (Ioo 0 1 ×ˢ Ioo a b)

set_option maxHeartbeats 1000000 in
/-- **Lemma 3.2, Blocks 1 and 2** (Rays and landing points on different sides of `Γ`). The angles are `a = x` and `b = x + s`; the arcs `I₁`, `I₂`
are `(x, x+s)` and `(x+s, x+1)`. The union `Γ` of the two closed rays is a Jordan curve, its complement has the two components `W₁`, `W₂`, and with the right numbering
`V₁ ⊆ W₁` and `V₂ ⊆ W₂`; and a ray with an angle in `I_i` lands at `p` or in `W_i`. -/
theorem lemma_3_2_block1_2 {V : Set Sph} {Φ : ℂ → Sph} (D : DiscMap V Φ) (hS : Schoenflies) {x s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : Φ (ee (-(x : UnitAddCircle))) = Φ (ee (-((x + s : ℝ) : UnitAddCircle)))) :
    (∃ F : Circle → Sph, Continuous F ∧ Injective F ∧ range F = ray Φ x ∪ ray Φ (x + s)) ∧
    ∃ W₁ W₂ : Set Sph, IsOpen W₁ ∧ IsOpen W₂ ∧ IsConnected W₁ ∧ IsConnected W₂ ∧ Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = (ray Φ x ∪ ray Φ (x + s))ᶜ ∧
      (sector Φ x (x + s) ⊆ W₁ ∧ sector Φ (x + s) (x + 1) ⊆ W₂) ∧
      (∀ θ ∈ Ioo x (x + s), Φ (ee (-(θ : UnitAddCircle))) = Φ (ee (-(x : UnitAddCircle))) ∨ Φ (ee (-(θ : UnitAddCircle))) ∈ W₁) ∧
      ∀ θ ∈ Ioo (x + s) (x + 1), Φ (ee (-(θ : UnitAddCircle))) = Φ (ee (-(x : UnitAddCircle))) ∨ Φ (ee (-(θ : UnitAddCircle))) ∈ W₂ := by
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
  have hΓr : Γ = ray Φ x ∪ ray Φ (x + s) := by
    ext y; rw [hΓe]; constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_total 0 t with h0 | h0
      · exact Or.inl ⟨t, ⟨h0, ht.2⟩, by rw [qpos t h0]⟩
      · exact Or.inr ⟨-t, ⟨by linarith, by linarith [ht.1]⟩, by rw [qneg t h0]⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, by rw [qpos t ht.1]⟩
      · exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [qneg (-t) (by linarith [ht.1]), neg_neg]⟩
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
  have hlp : ∀ {W : Set Sph} (θ : ℝ), frontier W = Γ → IsOpen W → Φ (ee (-(θ : UnitAddCircle))) ∈ closure W →
      Φ (ee (-(θ : UnitAddCircle))) = Φ (ee (-(x : UnitAddCircle))) ∨ Φ (ee (-(θ : UnitAddCircle))) ∈ W := by
    intro W θ hfr hWo h1
    by_cases h2 : Φ (ee (-(θ : UnitAddCircle))) ∈ W
    · exact Or.inr h2
    refine Or.inl ?_
    -- the point lies on `Γ`, and `Γ ∩ ∂V = {p}`
    have h0 : Φ (ee (-(θ : UnitAddCircle))) ∈ frontier W := by rw [hWo.frontier_eq]; exact ⟨h1, h2⟩
    rw [hfr] at h0
    obtain ⟨t, ht, h3⟩ := (hΓe _).1 h0
    have hfr : Φ (ee (-(θ : UnitAddCircle))) ∈ frontier V := D.mem_fr (ee_norm _)
    have ht1 : |t| = 1 := by
      by_contra h4
      have : ‖q t‖ < 1 := by rw [qnorm]; exact lt_of_le_of_ne (abs_le.2 ht) h4
      exact hdis hfr (by rw [h3]; exact D.mem_V this)
    rcases (abs_eq one_pos.le).1 ht1 with h4 | h4
    · rw [h4, qpos 1 one_pos.le, ofReal_one, one_mul] at h3; exact h3
    · rw [h4, qneg (-1) (by norm_num), neg_neg, ofReal_one, one_mul] at h3; exact h3.trans hab.symm
  have dj := Set.disjoint_left.1 dW
  have n1 : W₁.Nonempty := ⟨_, hy1⟩
  have n2 : W₂.Nonempty := ⟨_, hy2⟩
  refine ⟨⟨F, hf1.comp (Homeomorph.continuous _), hf1i.comp (Homeomorph.injective _), hFr.trans hΓr⟩, ?_⟩
  rw [hΓr] at hW
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
  · exact (dj (hy2'.elim (fun h => s1 h) fun h => s2 h) hy2).elim
  · exact ⟨W₁, W₂, o1, o2, ⟨n1, c1⟩, ⟨n2, c2⟩, dW, hW, ⟨s1, s2⟩, fun θ hθ => hlp θ fr1 o1 (closure_mono s1 (hland x (x + s) θ hθ)),
      fun θ hθ => hlp θ fr2 o2 (closure_mono s2 (hland (x + s) (x + 1) θ hθ))⟩
  · exact ⟨W₂, W₁, o2, o1, ⟨n2, c2⟩, ⟨n1, c1⟩, dW.symm, (union_comm _ _).trans hW, ⟨s1, s2⟩, fun θ hθ => hlp θ fr2 o2 (closure_mono s1 (hland x (x + s) θ hθ)),
      fun θ hθ => hlp θ fr1 o1 (closure_mono s2 (hland (x + s) (x + 1) θ hθ))⟩
  · exact (dj hy1 (hy1'.elim (fun h => s1 h) fun h => s2 h)).elim

/-! ### Proposition 6.2 -/

/-- all complementary components of `J` are Jordan domains under (G) (Lemma 5.1) -/
theorem jordan_comps (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hSu : SullivanG) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG lam n m) :
    ∀ F ∈ Comps (Julia lam n m), IsJordanDomain F := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨S, U, -, -, ⟨a1, -, a3, -⟩, -⟩ := BlocksBase.lemma_5_1_block2_3 hlam hn hm hB hC hS hSu h
  intro F hF
  obtain ⟨E, rfl⟩ := (a1 F).1 hF
  exact a3 E

/-- **Proposition 6.2, Block 1** (Two common boundary points separate `J`). The curve `e` parametrises `∂E` with `e(α) = x` and `e(α+t) = y`; the two open arcs of
`∂E` without `x`, `y` are the images of `(α, α+t)` and `(α+t, α+1)`. -/
theorem prop_6_2_block1 (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hSu : SullivanG) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG lam n m)
    {E E' : Set Sph} (hE : E ∈ Comps (Julia lam n m)) (hE' : E' ∈ Comps (Julia lam n m)) (hne : E ≠ E') {x y : Sph} (hxy : x ≠ y)
    (hx : x ∈ frontier E ∩ frontier E') (hy : y ∈ frontier E ∩ frontier E') :
    ∃ I₁ I₂ : Set Sph, (∃ (e : UnitAddCircle → Sph) (α t : ℝ), Continuous e ∧ Injective e ∧ range e = frontier E ∧ t ∈ Ioo (0 : ℝ) 1 ∧
        e (α : UnitAddCircle) = x ∧ e ((α + t : ℝ) : UnitAddCircle) = y ∧ I₁ = (fun s : ℝ => e (s : UnitAddCircle)) '' Ioo α (α + t) ∧
        I₂ = (fun s : ℝ => e (s : UnitAddCircle)) '' Ioo (α + t) (α + 1)) ∧
      ∀ A ⊆ Julia lam n m \ {x, y}, IsPreconnected A → ¬ ((A ∩ I₁).Nonempty ∧ (A ∩ I₂).Nonempty) := by
  have hJ := jordan_comps hB hC hS hSu hlam hn hm h
  obtain ⟨-, -, e, he, hi, hr⟩ := hJ E hE
  obtain ⟨a₀, ha₀⟩ : x ∈ range e := hr ▸ hx.1
  obtain ⟨b₀, hb₀⟩ : y ∈ range e := hr ▸ hy.1
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a₀
  have ha₀ : e (α : UnitAddCircle) = x := ha₀
  obtain ⟨b, hb, rfl⟩ : ∃ s ∈ Ico α (α + 1), (s : UnitAddCircle) = b₀ := by
    have := (AddCircle.coe_image_Ico_eq (1 : ℝ) α).symm ▸ mem_univ b₀; exact this
  have hαb : α < b := lt_of_le_of_ne hb.1 fun h => hxy (by rw [← ha₀, ← hb₀, h])
  have hb' : α + (b - α) = b := by ring
  refine ⟨_, _, ⟨e, α, b - α, he, hi, hr, ⟨by linarith, by linarith [hb.2]⟩, ha₀, by rw [hb']; exact hb₀, rfl, rfl⟩, ?_⟩
  rintro A hA hAc ⟨⟨_, h1, s, hs, rfl⟩, ⟨_, h2, s', hs', rfl⟩⟩
  refine no_join hS isClosed_frontier hJ hE hE' hne he hi hr (α := α) (t := b - α) ⟨by linarith, by linarith [hb.2]⟩ (ha₀ ▸ hx.2) (by rw [hb', hb₀]; exact hy.2)
    hAc ?_ hs hs' h1 h2
  rw [hb', ha₀, hb₀]; exact hA

/-! ### Proposition 5.6 -/

/-- **Proposition 5.6, Block 1** (Small preimages): every `x ∈ J` has a neighbourhood `V_x` such that the diameters of the connected subsets of `R^{-k}(V_x)` tend
to `0`, uniformly. The diameter may be taken in any continuous distance function `d` of the sphere, for example the spherical one. -/
theorem prop_5_6_block1 (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {d : Sph → Sph → ℝ} (hd : Continuous fun p : Sph × Sph => d p.1 p.2) (hd0 : ∀ x, d x x = 0) {x : Sph} (hx : x ∈ Julia lam n m) :
    ∃ V ∈ 𝓝 x, ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ C ⊆ (Rhat lam n m)^[k] ⁻¹' V, IsPreconnected C → ∀ a ∈ C, ∀ b ∈ C, d a b < ε := by
  have hn1 : 1 ≤ n := by omega
  have hJc : ∀ c ∈ Crit lam n m, (c : Sph) ∈ Julia lam n m := fun c hc => frontier_Bas_subset hlam hn hm (h.crit c hc)
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, (z : Sph) = x := by
    induction x using OnePoint.rec with
    | infty => exact absurd hx (infty_notMem_Julia hlam hn hm)
    | coe z => exact ⟨z, rfl⟩
  have key : ∃ U ∈ 𝓝 (z : Sph), ∀ V ∈ 𝓝ˢ (diagonal Sph), ∃ k₀, ∀ k ≥ k₀, ∀ C ⊆ (Rhat lam n m)^[k] ⁻¹' U, IsPreconnected C → C ×ˢ C ⊆ V := by
    have hrat := ratMap_eq (lam := lam) hlam hn1 hm
    obtain ⟨hmon, hdeg⟩ := poly_facts (lam := lam) hn1 m
    have hcop := coprime_PQ (n := n) (m := m) hlam
    have hcs := critSet_sub (lam := lam) hn1 hm
    have h1 := fun hf => hM _ _ n hn hmon (Polynomial.monic_X_pow m) hcop hdeg hf z
    have h2 := hNI _ _ n hn hmon (Polynomial.monic_X_pow m) hcop hdeg
    rw [hrat] at h1 h2
    have horb : ∀ c ∈ critSet (Polynomial.X ^ (n + m) + Polynomial.C lam) (Polynomial.X ^ m), (range fun k => (Rhat lam n m)^[k] c).Finite := by
      intro c hc
      rcases hcs c hc with rfl | ⟨a, rfl, ha | ha⟩
      · refine (finite_singleton (∞ : Sph)).subset ?_
        rintro _ ⟨k, rfl⟩; exact Rhat_iter_infty k
      · refine (toFinite {((0 : ℂ) : Sph), ∞}).subset ?_
        rintro _ ⟨k, rfl⟩
        rw [ha]
        cases k with
        | zero => exact Or.inl rfl
        | succ k => right; change (Rhat lam n m)^[k + 1] _ = _; rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty]
      · exact h.fin a ha
    refine h1 horb hx (fun k q hk hq hper => ?_) (fun c hc hrec => ?_)
    · -- no parabolic point
      rcases h2 horb z k hk hper with h3 | h3
      · rw [h3, zero_pow (Nat.one_le_iff_ne_zero.1 hq)]; exact zero_ne_one
      · intro h4
        have h5 := congrArg norm h4
        rw [norm_pow, norm_one] at h5
        exact (one_lt_pow₀ h3 (Nat.one_le_iff_ne_zero.1 hq)).ne' h5
    · -- no recurrent critical point but `∞`
      rcases hcs c hc with rfl | ⟨a, rfl, ha⟩
      · intro h
        have hO : ({(∞ : Sph)}ᶜ : Set Sph) ∈ 𝓝 (z : Sph) := isOpen_compl_singleton.mem_nhds (coe_ne_infty _)
        obtain ⟨k, hk⟩ := (mapClusterPt_iff_frequently.1 h _ hO).exists
        exact hk (Rhat_iter_infty k)
      · exact absurd hrec (not_recurrent hlam hn hm hJc h.fin ha)
  obtain ⟨U, hU, h1⟩ := key
  refine ⟨U, hU, fun ε hε => ?_⟩
  obtain ⟨k₀, h2⟩ := h1 {p | d p.1 p.2 < ε} ((isOpen_lt hd continuous_const).mem_nhdsSet.2 fun p hp => by
    have hp : p.1 = p.2 := hp
    change d p.1 p.2 < ε; rw [hp, hd0]; exact hε)
  exact ⟨k₀, fun k hk C hC hCc a ha b hb => h2 k hk C hC hCc (mk_mem_prod ha hb)⟩

/-- **Proposition 5.6, Block 2** (Small cells): there are a number `q` and a sequence `η_k → 0` with `diam S̄_w ≤ q η_k` for all words `w` of length `k`. -/
theorem prop_5_6_block2 [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} {θ₀ : ℝ} (T : Sectors lam n m Φ b θ₀) (D : DiscCoord lam n m Φ)
    (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hM : Mane) (hNI : NoIndifferent) (h : IsMS lam n m) :
    ∃ (q : ℕ) (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) ∧ ∀ w : List (ZMod (n + m)), ∀ x ∈ cell lam n m b w, ∀ y ∈ cell lam n m b w, ‖low x - low y‖ ≤ q * η w.length := by
  obtain ⟨ρ, hρ, hρB⟩ := exists_nbInf_subset (isOpen_Bas hlam hn hm) (mem_connectedComponentIn (infty_mem_basin (lam := lam) (n := n) (m := m)))
  have hbd : ∀ (w : List (ZMod (n + m))), ∀ x ∈ cell lam n m b w, ‖low x‖ ≤ ρ := by
    rintro w _ ⟨x, hx, rfl⟩
    have h1 := BrS_off T.toBranches hlam hn hm w hx
    obtain ⟨-, h2⟩ := low_KC h1
    refine not_lt.1 fun h3 => h1 (hρB ?_)
    rw [← h2]; exact coe_mem_nbInf.2 h3
  let A : ℕ → Set ℝ := fun k => insert 0 {r | ∃ w : List (ZMod (n + m)), w.length = k ∧ ∃ x ∈ cell lam n m b w, ∃ y ∈ cell lam n m b w, r = ‖low x - low y‖}
  have hA : ∀ k, BddAbove (A k) := fun k => ⟨2 * ρ, by
    rintro r (rfl | ⟨w, -, x, hx, y, hy, rfl⟩)
    · positivity
    · linarith [norm_sub_le (low x) (low y), hbd w x hx, hbd w y hy]⟩
  refine ⟨1, fun k => sSup (A k), Metric.tendsto_atTop.2 fun ε hε => ?_, fun w x hx y hy => ?_⟩
  · obtain ⟨k₀, hk⟩ := BlocksBase.cells_small hlam hn hm T D hM hNI h (ε := ε / 4) (by positivity)
    refine ⟨k₀, fun k hk' => ?_⟩
    have h1 : sSup (A k) ≤ ε / 2 := by
      refine csSup_le ⟨0, Or.inl rfl⟩ ?_
      rintro r (rfl | ⟨w, hw, x, hx, y, hy, rfl⟩)
      · positivity
      · obtain ⟨p, hp⟩ := hk w (by omega)
        have := norm_sub_le (low x - p) (low y - p)
        rw [sub_sub_sub_cancel_right] at this
        linarith [hp x hx, hp y hy]
    have h2 : 0 ≤ sSup (A k) := le_csSup (hA k) (Or.inl rfl)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith
  · rw [Nat.cast_one, one_mul]; exact le_csSup (hA _) (Or.inr ⟨w, rfl, x, hx, y, hy, rfl⟩)

/-! ### Lemma 8.1 -/

/-- **Lemma 8.1, Block 1** (All critical points end in repelling cycles) -/
theorem lemma_8_1_block1 (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc : c ∈ Crit lam n m)
    {p q : ℕ} {z : ℂ} (hp : (Rhat lam n m)^[p] (c : Sph) = (z : Sph)) (hq : 1 ≤ q) (hper : (Rhat lam n m)^[q] (z : Sph) = (z : Sph))
    (hrep : 1 < ‖multiplier (Rhat lam n m) q z‖) {c' : ℂ} (hc' : c' ∈ Crit lam n m) :
    (∃ (p' q' : ℕ) (z' : ℂ), (Rhat lam n m)^[p'] (c' : Sph) = (z' : Sph) ∧ 1 ≤ q' ∧ (Rhat lam n m)^[q'] (z' : Sph) = (z' : Sph) ∧
      1 < ‖multiplier (Rhat lam n m) q' z'‖) ∧ (c' : Sph) ∈ Julia lam n m ∧
      (range fun k => (Rhat lam n m)^[k] (c' : Sph)).Finite ∧ ∀ k, 1 ≤ k → (Rhat lam n m)^[k] (c' : Sph) ≠ (c' : Sph) := by
  have hn1 : 1 ≤ n := by omega
  have H := (lemma_8_1 hB hM hNI hS hlam hn hm hc hp hq hper hrep).1
  refine ⟨?_, (H c' hc').2.2, (H c' hc').1, (H c' hc').2.1⟩
  have hJ : ∀ k, (Rhat lam n m)^[k] (c' : Sph) ∈ Julia lam n m := fun k => by
    induction k with
    | zero => exact (H c' hc').2.2
    | succ k ih => rw [iterate_succ_apply', R_mem_Julia hlam hn hm]; exact ih
  have hO : ∀ k, (Rhat lam n m)^[k] (c' : Sph) ≠ ∞ := fun k h => infty_notMem_Julia hlam hn hm (h ▸ hJ k)
  -- the orbit ends in a cycle
  obtain ⟨x, ⟨i, hi⟩, j, hj, h1⟩ := StepsSetting.norel_2 (H c' hc').1 ⟨_, 0, rfl⟩ (f := Rhat lam n m) (by
    rintro _ ⟨k, rfl⟩; exact ⟨k + 1, iterate_succ_apply' _ _ _⟩)
  have hw := (orbit_plane hO i).2
  set w := (R lam n m)^[i] c' with hwdef
  have hwp : (Rhat lam n m)^[j] (w : Sph) = (w : Sph) := by
    rw [← hw]; have hi : (Rhat lam n m)^[i] (c' : Sph) = x := hi
    rw [hi]; exact h1
  refine ⟨i, j, w, hw, hj, hwp, ?_⟩
  have hwO := orbit_plane (periodic_off_infty hj hwp)
  -- no critical point on the cycle
  have hmul : multiplier (Rhat lam n m) j w ≠ 0 := by
    obtain ⟨d, hd, hd0⟩ := iterate_deriv hn1 (fun k => (hwO k).1) j
    rw [multiplier_eq hn1 (fun k => (hwO k).1), hd.deriv]
    intro h0
    obtain ⟨l, -, hl⟩ := hd0.1 h0
    refine (H _ hl).2.1 j hj ?_
    rw [← (hwO l).2, ← iterate_add_apply, add_comm, iterate_add_apply, hwp]
  have hrat := ratMap_eq (lam := lam) hlam hn1 hm
  obtain ⟨hmon, hdeg⟩ := poly_facts (lam := lam) hn1 m
  have hNI' := hNI _ _ n hn hmon (Polynomial.monic_X_pow m) (coprime_PQ (n := n) (m := m) hlam) hdeg
  rw [hrat] at hNI'
  refine (hNI' (fun a ha => ?_) w j hj hwp).resolve_left hmul
  rcases critSet_sub (lam := lam) hn1 hm a ha with rfl | ⟨a, rfl, rfl | ha⟩
  · refine (finite_singleton (∞ : Sph)).subset ?_
    rintro _ ⟨k, rfl⟩; exact Rhat_iter_infty k
  · refine (toFinite {((0 : ℂ) : Sph), ∞}).subset ?_
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k => right; change (Rhat lam n m)^[k + 1] _ = _; rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty]
  · exact (H a ha).1

/-- **Lemma 8.1, Block 2** (The three conditions): (L) holds, and (i) `R` is an MS map, (ii) `c ∈ β`, (iii) `R(c) ∈ β` are equivalent. -/
theorem lemma_8_1_block2 (hB : Boettcher) (hM : Mane) (hNI : NoIndifferent) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc : c ∈ Crit lam n m)
    {p q : ℕ} {z : ℂ} (hp : (Rhat lam n m)^[p] (c : Sph) = (z : Sph)) (hq : 1 ≤ q) (hper : (Rhat lam n m)^[q] (z : Sph) = (z : Sph))
    (hrep : 1 < ‖multiplier (Rhat lam n m) q z‖) :
    (NoCV lam n m ∧ LocallyConnectedSpace (frontier (Bas lam n m))) ∧
      List.TFAE [IsMS lam n m, (c : Sph) ∈ frontier (Bas lam n m), (R lam n m c : Sph) ∈ frontier (Bas lam n m)] := by
  obtain ⟨-, h1, h2, h3, h4⟩ := lemma_8_1 hB hM hNI hS hlam hn hm hc hp hq hper hrep
  refine ⟨⟨h1, h2⟩, ?_⟩
  tfae_have 1 ↔ 2 := h3
  tfae_have 2 ↔ 3 := h4
  tfae_finish

/-! ### Lemma 6.5 -/

section canonical
variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']
  {N n m n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'}

/-- **Lemma 6.5, Block 2** (The cyclic order of the pieces), with the uniqueness: there are unique `ε = ±1` (here `sg N b`) and `r` with `h(X_l) = X'_{εl+r}` and `h(J_l) = J'_{εl+r}` for all `l`. -/
theorem lemma_6_5_block2 (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') :
    ∃! p : Bool × ZMod N, ∀ l, h '' S.X l = S'.X (sg N p.1 * l + p.2) ∧ h '' range (S.g l) = range (S'.g (sg N p.1 * l + p.2)) := by
  have hN : 3 ≤ N := S.N_ge
  have : NeZero N := ⟨by omega⟩
  obtain ⟨⟨b, r⟩, hσ⟩ := pieces_canonical H H' h
  have ha : ∀ l : ZMod N, act (b, r) l = sg N b * l + r := fun l => by cases b <;> simp [act, sg]
  have hr : ∀ l, h '' range (S.g l) = range (S'.g (sg N b * l + r)) := fun l => by rw [hσ, ha]
  refine ⟨(b, r), fun l => ⟨?_, hr l⟩, ?_⟩
  · rw [X_eq_sdiff, X_eq_sdiff, image_sdiff h.injective, hr, (crit_invariant H H' h).2]
  · rintro ⟨b', r'⟩ hb
    have e : ∀ l, sg N b' * l + r' = sg N b * l + r := fun l => Blocks.piece_inj ((hb l).2.symm.trans (hr l))
    have e0 := e 0; have e1 := e 1
    rw [mul_zero, mul_zero, zero_add, zero_add] at e0
    rw [mul_one, mul_one, e0] at e1
    exact Prod.ext (Blocks.sg_inj hN (add_right_cancel e1)) e0

/-- **Lemma 6.5, Block 4** (Pieces of all levels): `h_w = R'^{|w|} ∘ h ∘ G_w` is a homeomorphism with `h ∘ G_w = G'_{w'} ∘ h_w`, where `|w'| = |w|`; moreover
`h_{wl} = (h_w)_l`, and `w'i` belongs to `wl` if `h_w(J_l) = J'_i`. -/
theorem lemma_6_5_block4 (H : S.Plane) (H' : S'.Plane) (h : J ≃ₜ J') (w : List (ZMod N)) :
    ∃ (w' : List (ZMod N)) (u : J ≃ₜ J'), w'.length = w.length ∧ (∀ x, u x = S'.R^[w.length] (h (S.G w x))) ∧ (∀ x, h (S.G w x) = S'.G w' (u x)) ∧
      ∀ l, (∀ x, S'.R^[(w ++ [l]).length] (h (S.G (w ++ [l]) x)) = S'.R (u (S.g l x))) ∧
        ∀ i, u '' range (S.g l) = range (S'.g i) → ∀ x, h (S.G (w ++ [l]) x) = S'.G (w' ++ [i]) (S'.R (u (S.g l x))) := by
  obtain ⟨w', u, hl, hu⟩ := restrict_word H H' w h
  have h1 : ∀ x, u x = S'.R^[w.length] (h (S.G w x)) := fun x => by rw [hu, ← hl, S'.R_iter_G]
  refine ⟨w', u, hl, h1, hu, fun l => ⟨fun x => ?_, fun i hi x => ?_⟩⟩
  · rw [List.length_append, List.length_singleton, iterate_succ_apply', S.G_append, h1]; rfl
  · rw [S.G_append, S'.G_append]
    change h (S.G w (S.g l x)) = S'.G w' (S'.g i _)
    obtain ⟨y, hy⟩ : u (S.g l x) ∈ range (S'.g i) := hi ▸ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [hu, ← hy, S'.R_g]; rfl

end canonical

/-! ### Theorem F(a): the sign -/

section sign
variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- **Addition to Theorem F(a)**, for the angle data: let `u = R' ∘ h ∘ g_l` be one of the homeomorphisms `h_l`, and let `ε` be its sign, that is `u(J_j) = J'_{εj+r}`
for all `j`. Then `κ' = εκ` in `ℝ/ℤ`. Here `b = true` stands for `ε = 1`. -/
theorem kappa_sign {N : ℕ} [NeZero N] (A : AngleData J N n m) (A' : AngleData J' N n' m') (H : A.toSystem.Plane) (H' : A'.toSystem.Plane)
    (h : J ≃ₜ J') (l : ZMod N) (u : J ≃ₜ J') (hu : ∀ x, u x = A'.R (h (A.g l x))) (b : Bool) (r : ZMod N)
    (hb : ∀ j, u '' range (A.g j) = range (A'.g (sg N b * j + r))) :
    ((A'.kap : ℝ) : UnitAddCircle) = if b then ((A.kap : ℝ) : UnitAddCircle) else -((A.kap : ℝ) : UnitAddCircle) := by
  obtain ⟨σ, ch, T⟩ := exists_tree H H'
  have hσ : (b, r) = σ u := (Blocks.tree_unique T u).1 b r hb
  obtain ⟨rfl, h1, h2⟩ := Blocks.theoremF_a_block6_digits T ⟨h, l, (Blocks.tree_unique T h).2 l u hu⟩
  have a := Int.floor_add_fract A.kap; have a' := Int.floor_add_fract A'.kap
  rw [← hσ] at h1 h2
  cases b
  · have k := (Blocks.theoremF_a_block2 A A').2 (h2 rfl)
    rw [if_neg (by simp), ← AddCircle.coe_neg, coe_eq_iff]
    refine ⟨⌊A'.kap⌋ + ⌊A.kap⌋ + 1, ?_⟩; unfold Blocks.kappa at k; push_cast; linarith
  · have k := (Blocks.theoremF_a_block2 A A').1 (h1 rfl)
    rw [if_pos rfl, coe_eq_iff]
    refine ⟨⌊A'.kap⌋ - ⌊A.kap⌋, ?_⟩; unfold Blocks.kappa at k; push_cast; linarith

end sign

/-- **Addition to Theorem F(a)** for the Julia sets of two maps with (G) and the same exponents. The pieces `J_j`, `J'_j` are those of the critical angles of the given
representations of `κ(λ)` and `κ(μ)`. Whenever `u = R_μ ∘ h ∘ g_l` for a homeomorphism `h : J(R_λ) → J(R_μ)`, and `u(J_j) = J'_{εj+r}` for all `j`, then `κ(μ) = εκ(λ)`. -/
theorem kappa_sign_julia [NeZero (n + m)] (hS : Schoenflies) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG lam n m) (h' : HypG mu n m)
    {k k' : UnitAddCircle} (hk : IsKappa lam n m k) (hk' : IsKappa mu n m k') :
    ∃ (I : Input lam n m) (I' : Input mu n m), I.PlaneInput hlam hn hm ∧ I'.PlaneInput hmu hn hm ∧
      ∀ (f u : Julia lam n m ≃ₜ Julia mu n m) (l : ZMod (n + m)) (b : Bool) (r : ZMod (n + m)),
        (∀ x y : Julia lam n m, (y : Sph) = I.g l x → (u x : Sph) = Rhat mu n m (f y)) →
        (∀ j, (fun x => (u x : Sph)) '' {x | (x : Sph) ∈ I.g j '' Julia lam n m} = I'.g (sg (n + m) b * j + r) '' Julia mu n m) →
        k' = if b then k else -k := by
  obtain ⟨I, P, rfl⟩ := hk.model hS hlam hn hm h.crit
  obtain ⟨I', P', rfl⟩ := hk'.model hS hmu hn hm h'.crit
  have H := I.plane hlam hn hm P
  have H' := I'.plane hmu hn hm P'
  have : CompactSpace (Julia lam n m) := isCompact_iff_compactSpace.1 (isClosed_frontier.isCompact)
  have : CompactSpace (Julia mu n m) := isCompact_iff_compactSpace.1 (isClosed_frontier.isCompact)
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have : PreconnectedSpace (Julia mu n m) := isPreconnected_iff_preconnectedSpace.1 P'.conn
  refine ⟨I, I', P, P', fun f u l b r hu hb => ?_⟩
  have r1 : ∀ (j) (x : Julia lam n m), x ∈ range ((I.toAngleData hlam hn hm).g j) ↔ (x : Sph) ∈ I.g j '' Julia lam n m := fun j x =>
    ⟨by rintro ⟨y, rfl⟩; exact ⟨y, y.2, rfl⟩, by rintro ⟨y, hy, e⟩; exact ⟨⟨y, hy⟩, Subtype.ext e⟩⟩
  have r2 : ∀ (j) (x : Julia mu n m), x ∈ range ((I'.toAngleData hmu hn hm).g j) ↔ (x : Sph) ∈ I'.g j '' Julia mu n m := fun j x =>
    ⟨by rintro ⟨y, rfl⟩; exact ⟨y, y.2, rfl⟩, by rintro ⟨y, hy, e⟩; exact ⟨⟨y, hy⟩, Subtype.ext e⟩⟩
  refine kappa_sign _ _ H H' f l u (fun x => Subtype.ext (hu x _ rfl)) b r fun j => ?_
  ext y
  rw [r2, ← hb j]; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, (r1 j x).1 hx, rfl⟩
  · rintro ⟨x, hx, e⟩; exact ⟨x, (r1 j x).2 hx, Subtype.ext e⟩

/-! ### Lemma 8.9: the sequence of `c_i` -/

/-- **Lemma 8.9 with the formula `π_J(i⟨ni+a⟩) = c_i`**; the other statements are those of `BlocksPoly.juliacode`. Here `c_i = γ(θ₀ + i/N)`. The last part is the step
"the angles `n^j l/N` are not critical, so `γ(l/N)` has only one sequence" of the proof. -/
theorem code_crit [NeZero (n + m)] (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) {θ₀ : ℝ} (h0 : θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ))) (hc : gam Φ θ₀ ∈ Crit lam n m) {a : ℕ}
    (ha : (n : ℝ) * θ₀ = a / (n + m : ℕ)) :
    ∃ π₀ : (ℕ → ZMod (n + m)) → Julia lam n m, (∀ s, (π₀ (sh s) : Sph) = Rhat lam n m (π₀ s)) ∧
      (∀ l : ZMod (n + m), (π₀ (BlocksPoly.geo n l) : Sph) = gam Φ (ang (n + m) l)) ∧
      Glued (fun i => BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) (fun i => BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) π₀ ∧
      (∀ i : ZMod (n + m), (π₀ (scons i (BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m))))) : Sph) = gam Φ (θ₀ + ang (n + m) i)) ∧
      (∀ (l : ZMod (n + m)) (s : ℕ → ZMod (n + m)), (π₀ s : Sph) = gam Φ (ang (n + m) l) → s = BlocksPoly.geo n l) ∧
      ∃ I : Input lam n m, I.γ = gam Φ ∧ I.θ₀ = θ₀ ∧ ∀ (l : ZMod (n + m)) (x : Julia lam n m), (∃ s, s 0 = l ∧ π₀ s = x) ↔ (x : Sph) ∈ I.g (l - 1) '' Julia lam n m := by
  obtain ⟨π₀, -, a2, a3, a4, I, e1, e2, a5⟩ := BlocksPoly.juliacode hS hM hNI hlam hn hm h D h0 hc ha
  refine ⟨π₀, a2, a3, a4, ?_⟩
  suffices a6 : ∀ i : ZMod (n + m), (π₀ (scons i (BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m))))) : Sph) = gam Φ (θ₀ + ang (n + m) i) by
    refine ⟨a6, fun l s e => funext fun k => ?_, I, e1, e2, a5⟩
    -- no `ω^l γ(0)` is critical, so its orbit never meets `Crit` and its sequence is unique
    have hc' : ∀ (l i : ZMod (n + m)) (t : ℕ → ZMod (n + m)), (π₀ t : Sph) = gam Φ (ang (n + m) l) → t 0 = i →
        sh t = BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m))) → False := by
      intro l i t e h1 h2
      have h3 : t = scons i (BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) := by
        funext k; cases k with
        | zero => exact h1
        | succ k => exact congrFun h2 k
      rw [h3, a6] at e
      exact StepsMore.vertex_not_critical h0 l i (D.gam_inj hlam hn hm hS (coe_injective e)).symm
    induction k generalizing s l with
    | zero =>
      by_contra hne
      have hne' : s 0 ≠ BlocksPoly.geo n l 0 := hne
      rcases (a4.glue _ _ hne').1 (Subtype.ext (e.trans (a3 l).symm)) with ⟨j, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩⟩
      · exact hc' l j s e h1 h2
      · exact hc' l j _ (a3 l) h1 h2
    | succ k ih =>
      have e' : (π₀ (sh s) : Sph) = gam Φ (ang (n + m) ((n : ZMod (n + m)) * l)) := by
        rw [a2, e, ← a3 l, ← a2, ← a3]
        congr 2; funext k; change (n : ZMod (n + m)) ^ (k + 1) * l = (n : ZMod (n + m)) ^ k * (n * l); ring
      have := ih _ _ e'
      change s (k + 1) = (n : ZMod (n + m)) ^ (k + 1) * l
      change s (k + 1) = (n : ZMod (n + m)) ^ k * (n * l) at this
      rw [this]; ring
  intro i
  let A := I.toAngleData hlam hn hm
  have hγ : ∀ θ, ((A.γ θ : Julia lam n m) : Sph) = gam Φ θ := fun θ => by change (I.γ θ : Sph) = _; rw [e1]
  have hci : ((A.c i : Julia lam n m) : Sph) = gam Φ (θ₀ + ang (n + m) i) := by rw [← e2]; exact hγ _
  -- `c_i` lies in the piece `J_{i-1}`, so it has a sequence with the first letter `i`
  obtain ⟨y, hy⟩ : A.c i ∈ range (A.toSystem.g (i - 1)) := by
    have := c_mem_left (S := A.toSystem) (i - 1); rwa [sub_add_cancel] at this
  obtain ⟨s, hs, hs'⟩ := (a5 i (A.c i)).2 ⟨y, y.2, congrArg Subtype.val hy⟩
  rw [← hci, ← hs']
  refine congrArg Subtype.val ((a4.step _ _ hs.symm).2 (Subtype.ext ?_))
  -- both images are `γ((ni+a)/N)`
  change (π₀ (BlocksPoly.geo n _) : Sph) = _
  rw [a3, a2, hs', hci, ← hγ, ← hγ]
  change ((A.γ _ : Julia lam n m) : Sph) = ((A.R (A.γ _) : Julia lam n m) : Sph)
  refine congrArg Subtype.val ?_
  rw [A.R_γ, nsmul_add, AngleData.nsmul_ang, ang_add, add_comm (ang (n + m) ((n : ZMod (n + m)) * i))]
  congr 2
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ha]
  have := ang_intCast (n + m) a
  rw [Int.cast_natCast] at this; rw [this]; rfl

/-- **Lemma 8.9 as one theorem**: if all free critical values have the form `ω^l γ(0)`, then `θ₀ ∈ (0, 1/N)` can be chosen, `nθ₀ = a/N` with `0 < a < n`, and there is a code
`π_J` with the pairs of the text and with all the properties stated there. The piece `J_{l-1}` is `g_{l-1}(J)`. -/
theorem juliacode [NeZero (n + m)] (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) (hv : ∀ c ∈ Crit lam n m, ∃ l : ℕ, R lam n m c = omega (n + m) ^ l * gam Φ 0) :
    ∃ (θ₀ : ℝ) (a : ℕ), θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ)) ∧ gam Φ θ₀ ∈ Crit lam n m ∧ (n : ℝ) * θ₀ = a / (n + m : ℕ) ∧ 0 < a ∧ a < n ∧
      ∃ π₀ : (ℕ → ZMod (n + m)) → Julia lam n m, (∀ s, (π₀ (sh s) : Sph) = Rhat lam n m (π₀ s)) ∧
        (∀ l : ZMod (n + m), (π₀ (BlocksPoly.geo n l) : Sph) = gam Φ (ang (n + m) l)) ∧
        Glued (fun i => BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) (fun i => BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) π₀ ∧
        (∀ i : ZMod (n + m), (π₀ (scons i (BlocksPoly.geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m))))) : Sph) = gam Φ (θ₀ + ang (n + m) i)) ∧
        ∃ I : Input lam n m, I.γ = gam Φ ∧ I.θ₀ = θ₀ ∧ ∀ (l : ZMod (n + m)) (x : Julia lam n m), (∃ s, s 0 = l ∧ π₀ s = x) ↔ (x : Sph) ∈ I.g (l - 1) '' Julia lam n m := by
  obtain ⟨θ₀, a, h0, hc, ha, a0, a1, -⟩ := prop_8_12_values hS hM hNI hlam hn hm h D hv
  obtain ⟨π₀, b1, b2, b3, b4, -, b5⟩ := code_crit hS hM hNI hlam hn hm h D.toDiscCoord h0 hc ha
  exact ⟨θ₀, a, h0, hc, ha, a0, a1, π₀, b1, b2, b3, b4, b5⟩

end Gasket.BlocksMore
