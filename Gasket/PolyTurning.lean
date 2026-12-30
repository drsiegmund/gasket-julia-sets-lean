import Gasket.PolyMain
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Connected.PathConnected

set_option linter.unusedSectionVars false

/-!
# Theorem 8.7, Block 4: the polygasket is of bounded turning

The arcwise connectedness of the polygasket is proved directly, by refining polygonal paths; the theorem on locally connected continua is not used.
-/

namespace Gasket

open Function Set Filter Topology unitInterval

variable {N : ℕ} [NeZero N]

/-! ### Paths in the polygasket -/

theorem fN_sub (r : ℝ) (i : ZMod N) (z w : ℂ) : fN r i z - fN r i w = r * (z - w) := by simp only [fN]; ring

theorem fN_dist {r : ℝ} (h0 : 0 ≤ r) (i : ZMod N) (z w : ℂ) : dist (fN r i z) (fN r i w) = r * dist z w := by
  rw [dist_eq_norm, dist_eq_norm, fN_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]

theorem fN_cont (r : ℝ) (i : ZMod N) : Continuous (fN r i) := by unfold fN; fun_prop

theorem fN_vx (r : ℝ) (i : ZMod N) : fN r i (vx i) = vx i := by rw [fN, sub_self, mul_zero, add_zero]

/-- the inverse of `f_i` -/
noncomputable def gN (r : ℝ) (i : ZMod N) (z : ℂ) : ℂ := vx i + (r : ℂ)⁻¹ * (z - vx i)

theorem fN_gN {r : ℝ} (hr : r ≠ 0) (i : ZMod N) (z : ℂ) : fN r i (gN r i z) = z := by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [fN, gN, add_sub_cancel_left, mul_inv_cancel_left₀ this, add_sub_cancel]

theorem gN_fN {r : ℝ} (hr : r ≠ 0) (i : ZMod N) (z : ℂ) : gN r i (fN r i z) = z := by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [fN, gN, add_sub_cancel_left, inv_mul_cancel_left₀ this, add_sub_cancel]

/-- the common point `x_i` of `Y_i` and `Y_{i+1}` -/
noncomputable def xN (N : ℕ) [NeZero N] (i : ZMod N) : ℂ := fN (rP N) i (vx (i + (kN N : ZMod N)))

section
variable (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N)
include hN h4

theorem xN_eq (i : ZMod N) : xN N i = fN (rP N) (i + 1) (vx (i + 1 - (kN N : ZMod N))) := by
  have h : scons i (tailA (kN N : ZMod N) i) 0 ≠ scons (i + 1) (tailB (kN N : ZMod N) i) 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    change i ≠ i + 1; simp
  have := congrArg Subtype.val (((poly_glued hN h4).glue _ _ h).2 ⟨i, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
  change pgt _ _ = pgt _ _ at this
  rw [pt_cons hN, pt_cons hN, pt_tailA hN, pt_tailB hN] at this; exact this

theorem rP_ne : rP N ≠ 0 := (rN_facts hN).1.ne'

end

section Refine
variable (hr : rP N ≠ 0) (Γ : ∀ y y' : ℂ, Path y y')

/-- the path in the piece `Y_i` -/
noncomputable def seg (i : ZMod N) (y y' : ℂ) : Path y y' :=
  ((Γ (gN (rP N) i y) (gN (rP N) i y')).map (fN_cont (rP N) i)).cast (fN_gN hr i y).symm (fN_gN hr i y').symm

/-- the path through the pieces `Y_i, …, Y_{i+k}` -/
noncomputable def polyChain : ℕ → ZMod N → ∀ y y' : ℂ, Path y y'
  | 0, i, y, y' => seg hr Γ i y y'
  | k + 1, i, y, y' => (seg hr Γ i y (xN N i)).trans (polyChain k (i + 1) (xN N i) y')

theorem seg_apply (i : ZMod N) (y y' : ℂ) (t : I) : seg hr Γ i y y' t = fN (rP N) i (Γ (gN (rP N) i y) (gN (rP N) i y') t) := rfl

end Refine

section
variable (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N)
include hN h4

/-- an estimate for the segments is an estimate for the chains -/
theorem chain_ind (hr : rP N ≠ 0) {Γ : ∀ y y' : ℂ, Path y y'} {Γ' : ∀ y y' : ℂ, Path y y'} {S : ℂ → ℂ → Prop}
    (h : ∀ u ∈ PN N, ∀ v ∈ PN N, ∀ t, ∀ i : ZMod N, S (fN (rP N) i (Γ u v t)) (fN (rP N) i (Γ' u v t))) (k : ℕ) (i : ZMod N) {y y' : ℂ}
    (hy : y ∈ fN (rP N) i '' PN N) (hy' : y' ∈ fN (rP N) (i + (k : ZMod N)) '' PN N) (t : I) :
    S (polyChain hr Γ k i y y' t) (polyChain hr Γ' k i y y' t) := by
  have hseg : ∀ i, ∀ y ∈ fN (rP N) i '' PN N, ∀ y' ∈ fN (rP N) i '' PN N, ∀ t, S (seg hr Γ i y y' t) (seg hr Γ' i y y' t) := by
    rintro i _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ t
    rw [seg_apply, seg_apply, gN_fN hr, gN_fN hr]; exact h u hu v hv t i
  induction k generalizing i y t with
  | zero => rw [Nat.cast_zero, add_zero] at hy'; exact hseg i y hy y' hy' t
  | succ k ih =>
    have h1 : xN N i ∈ fN (rP N) i '' PN N := ⟨_, vx_mem hN _, rfl⟩
    have h2 : xN N i ∈ fN (rP N) (i + 1) '' PN N := ⟨_, vx_mem hN _, (xN_eq hN h4 i).symm⟩
    rw [polyChain, polyChain, Path.trans_apply, Path.trans_apply]
    split_ifs with h3
    · exact hseg i y hy _ h1 _
    · exact ih (i + 1) h2 (by rw [Nat.cast_add, Nat.cast_one] at hy'; rwa [show i + 1 + (k : ZMod N) = i + ((k : ZMod N) + 1) by ring]) _

theorem piece_exists {y : ℂ} (hy : y ∈ PN N) : ∃ i : ZMod N, y ∈ fN (rP N) i '' PN N := by
  obtain ⟨s, rfl⟩ := hy; exact ⟨s 0, _, ⟨sh s, rfl⟩, (pt_scons (r0 hN) (r1 hN) s).symm⟩

/-- **the polygasket is path connected** -/
theorem PN_path {u v : ℂ} (hu : u ∈ PN N) (hv : v ∈ PN N) : ∃ γ : Path u v, ∀ t, γ t ∈ PN N := by
  classical
  have hr := rP_ne hN h4
  have h0 := r0 hN; have h1 := r1 hN
  let first : ℂ → ZMod N := fun y => if h : y ∈ PN N then (piece_exists hN h4 h).choose else 0
  have hfirst : ∀ y ∈ PN N, y ∈ fN (rP N) (first y) '' PN N := fun y hy => by
    simp only [first, dif_pos hy]; exact (piece_exists hN h4 hy).choose_spec
  let next : (∀ y y' : ℂ, Path y y') → ∀ y y' : ℂ, Path y y' := fun Γ y y' => polyChain hr Γ (first y' - first y).val (first y) y y'
  have hnext : ∀ (Γ Γ' : ∀ y y' : ℂ, Path y y') (S : ℂ → ℂ → Prop),
      (∀ u ∈ PN N, ∀ v ∈ PN N, ∀ t, ∀ i : ZMod N, S (fN (rP N) i (Γ u v t)) (fN (rP N) i (Γ' u v t))) →
      ∀ u ∈ PN N, ∀ v ∈ PN N, ∀ t, S (next Γ u v t) (next Γ' u v t) := fun Γ Γ' S h u hu v hv t => by
    refine chain_ind hN h4 hr h _ _ (hfirst u hu) ?_ t
    rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hfirst v hv
  let line : ∀ y y' : ℂ, Path y y' := fun y y' =>
    { toFun := fun t => y + (t : ℝ) * (y' - y)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let G : ℕ → ∀ y y' : ℂ, Path y y' := fun n => next^[n] line
  have hG : ∀ n, G (n + 1) = next (G n) := fun n => iterate_succ_apply' _ _ _
  have hnorm : ∀ z ∈ PN N, ‖z‖ ≤ 1 := by rintro _ ⟨s, rfl⟩; exact norm_pt_le h0 h1 s
  have hline : ∀ u ∈ PN N, ∀ v ∈ PN N, ∀ t : I, ‖line u v t‖ ≤ 3 := fun u hu v hv t => by
    change ‖u + ((t : ℝ) : ℂ) * (v - u)‖ ≤ 3
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    have h2 : ‖v - u‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hnorm u hu, hnorm v hv])
    have h3 := mul_le_mul t.2.2 h2 (norm_nonneg _) zero_le_one
    linarith [hnorm u hu]
  -- the paths approach the polygasket
  have near : ∀ n, ∀ u ∈ PN N, ∀ v ∈ PN N, ∀ t, ∃ w ∈ PN N, dist (G n u v t) w ≤ rP N ^ n * 4 := by
    intro n
    induction n with
    | zero =>
      intro u hu v hv t
      refine ⟨u, hu, ?_⟩
      rw [pow_zero, one_mul, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by have := hline u hu v hv t; change ‖line u v t‖ + _ ≤ _; linarith [hnorm u hu])
    | succ n ih =>
      rw [hG]
      refine hnext (G n) (G n) (fun x _ => ∃ w ∈ PN N, dist x w ≤ rP N ^ (n + 1) * 4) fun u hu v hv t i => ?_
      obtain ⟨w, hw, h2⟩ := ih u hu v hv t
      refine ⟨_, fN_mem hN i hw, ?_⟩
      rw [fN_dist h0, pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left h2 h0
  have step : ∀ n, ∀ u ∈ PN N, ∀ v ∈ PN N, ∀ t, dist (G n u v t) (G (n + 1) u v t) ≤ rP N ^ n * 8 := by
    intro n
    induction n with
    | zero =>
      intro u hu v hv t
      obtain ⟨w, hw, h2⟩ := near 1 u hu v hv t
      have h3 := hline u hu v hv t
      have h5 := hnorm w hw
      rw [pow_zero, one_mul]
      refine (dist_triangle _ w _).trans ?_
      have h6 : dist (G 0 u v t) w ≤ 4 := by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by change ‖line u v t‖ + _ ≤ _; linarith)
      rw [dist_comm w]; rw [pow_one] at h2; nlinarith
    | succ n ih =>
      rw [hG, hG (n + 1)]
      refine hnext (G n) (G (n + 1)) (fun x y => dist x y ≤ rP N ^ (n + 1) * 8) fun u hu v hv t i => ?_
      rw [fN_dist h0, pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih u hu v hv t) h0
  -- the limit
  let c : ℕ → C(I, ℂ) := fun n => (G n u v).toContinuousMap
  have hc : CauchySeq c := by
    refine cauchySeq_of_le_geometric (rP N) 8 h1 fun n => ?_
    rw [ContinuousMap.dist_le (by positivity)]
    intro t; rw [mul_comm]; exact step n u hu v hv t
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hc
  have hev : ∀ t, Tendsto (fun n => G n u v t) atTop (𝓝 (F t)) := fun t => ((continuous_eval_const t).tendsto F).comp hF
  refine ⟨⟨F, ?_, ?_⟩, fun t => ?_⟩
  · refine tendsto_nhds_unique (hev 0) ?_
    simp only [Path.source]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hev 1) ?_
    simp only [Path.target]; exact tendsto_const_nhds
  · choose w hw hd using fun n => near n u hu v hv t
    have hlim : Tendsto (fun n : ℕ => rP N ^ n * 4) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const 4; rwa [zero_mul] at this
    have h2 : Tendsto w atTop (𝓝 (F t)) := by
      refine (tendsto_iff_dist_tendsto_zero).2 ?_
      have h3 := (tendsto_iff_dist_tendsto_zero).1 (hev t)
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle_left (w n) (F t) (G n u v t)) ?_
      have := hlim.add h3
      rw [add_zero] at this
      exact squeeze_zero (fun _ => add_nonneg dist_nonneg dist_nonneg) (fun n => add_le_add (hd n) le_rfl) this
    exact ((attractor_exists h0 h1).1.isClosed).mem_of_tendsto h2 (Eventually.of_forall hw)

/-! ### Bounded turning -/

/-- `u` and `v` are joined by a curve in the polygasket of diameter at most `D` -/
def BT (N : ℕ) [NeZero N] (u v : ℂ) (D : ℝ) : Prop := ∃ γ : Path u v, (∀ t, γ t ∈ PN N) ∧ ∀ s t, dist (γ s) (γ t) ≤ D

omit hN h4 in
theorem BT.mono {u v : ℂ} {D E : ℝ} (h : BT N u v D) (hE : D ≤ E) : BT N u v E := by
  obtain ⟨γ, h1, h2⟩ := h; exact ⟨γ, h1, fun s t => (h2 s t).trans hE⟩

omit hN h4 in
theorem BT.symm {u v : ℂ} {D : ℝ} (h : BT N u v D) : BT N v u D := by
  obtain ⟨γ, h1, h2⟩ := h; exact ⟨γ.symm, fun t => h1 _, fun s t => h2 _ _⟩

omit hN h4 in
theorem BT.trans {u v w : ℂ} {D E : ℝ} (h : BT N u v D) (h' : BT N v w E) : BT N u w (D + E) := by
  obtain ⟨γ, h1, h2⟩ := h
  obtain ⟨γ', h1', h2'⟩ := h'
  have hD : 0 ≤ D := dist_nonneg.trans (h2 0 0)
  have hE : 0 ≤ E := dist_nonneg.trans (h2' 0 0)
  have key : ∀ s t, dist (γ s) (γ' t) ≤ D + E := fun s t => by
    refine (dist_triangle _ v _).trans (add_le_add ?_ ?_)
    · have := h2 s 1; rwa [γ.target] at this
    · have := h2' 0 t; rwa [γ'.source] at this
  refine ⟨γ.trans γ', fun t => ?_, fun s t => ?_⟩
  · rw [Path.trans_apply]; split_ifs
    · exact h1 _
    · exact h1' _
  · rw [Path.trans_apply, Path.trans_apply]; split_ifs
    · exact (h2 _ _).trans (by linarith)
    · exact key _ _
    · rw [dist_comm]; exact key _ _
    · exact (h2' _ _).trans (by linarith)

omit h4 in
theorem BT.scale {u v : ℂ} {D : ℝ} (h : BT N u v D) (i : ZMod N) : BT N (fN (rP N) i u) (fN (rP N) i v) (rP N * D) := by
  obtain ⟨γ, h1, h2⟩ := h
  refine ⟨γ.map (fN_cont _ i), fun t => fN_mem hN i (h1 t), fun s t => ?_⟩
  change dist (fN _ i (γ s)) (fN _ i (γ t)) ≤ _
  rw [fN_dist (r0 hN)]; exact mul_le_mul_of_nonneg_left (h2 s t) (r0 hN)

theorem BT_two {u v : ℂ} (hu : u ∈ PN N) (hv : v ∈ PN N) : BT N u v 2 := by
  obtain ⟨γ, h⟩ := PN_path hN h4 hu hv
  have hnorm : ∀ z ∈ PN N, ‖z‖ ≤ 1 := by rintro _ ⟨s, rfl⟩; exact norm_pt_le (r0 hN) (r1 hN) s
  refine ⟨γ, h, fun s t => ?_⟩
  rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [hnorm _ (h s), hnorm _ (h t)])

omit h4 in
theorem piece_compact (i : ZMod N) : IsCompact (fN (rP N) i '' PN N) := (attractor_exists (r0 hN) (r1 hN)).1.image (fN_cont _ i)

omit h4 in
theorem k_ne_zero : (kN N : ZMod N) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  have := Int.le_of_dvd (by rw [kN]; omega) h
  rw [kN] at this; omega

/-- **Curves to a vertex** -/
theorem turning_vertex : ∃ C > (0 : ℝ), ∀ (l : ZMod N), ∀ z ∈ PN N, BT N z (vx l) (C * dist z (vx l)) := by
  classical
  have h0 := r0 hN; have h1 := r1 hN
  -- `d₁`
  have hnot : ∀ l j : ZMod N, j ≠ l → vx l ∉ fN (rP N) j '' PN N := by
    rintro l j hj ⟨_, ⟨s, rfl⟩, e⟩
    rw [← pt_cons hN, ← pt_const h0 h1] at e
    rcases ((poly_glued hN h4).glue (scons j s) (fun _ => l) hj).1 (Subtype.ext e) with ⟨i, ⟨-, -, e1, e2⟩ | ⟨e1, e2, -, -⟩⟩
    · have := congrFun e2 0
      change l = i + 1 - _ at this
      rw [← e1] at this; exact k_ne_zero hN (sub_eq_self.1 this.symm)
    · have := congrFun e2 0
      change l = i + _ at this
      rw [← e1] at this; exact k_ne_zero hN (left_eq_add.1 this)
  let g : ZMod N × ZMod N → ℝ := fun p => if p.2 = p.1 then 1 else Metric.infDist (vx p.1) (fN (rP N) p.2 '' PN N)
  have hne : ∀ j : ZMod N, (fN (rP N) j '' PN N).Nonempty := fun j => ⟨_, _, vx_mem hN 0, rfl⟩
  have hg : ∀ p, 0 < g p := fun p => by
    by_cases h : p.2 = p.1
    · simp only [g, if_pos h]; exact one_pos
    · simp only [g, if_neg h]
      exact ((piece_compact hN p.2).isClosed.notMem_iff_infDist_pos (hne _)).1 (hnot _ _ h)
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min g
  have hd : ∀ l (s : ℕ → ZMod N), s 0 ≠ l → g p₀ ≤ dist (pgt (rP N) s) (vx l) := fun l s hs => by
    have h2 := hp₀ (l, s 0)
    simp only [g, if_neg hs] at h2
    refine h2.trans ?_
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem ⟨_, ⟨sh s, rfl⟩, (pt_scons h0 h1 s).symm⟩
  refine ⟨2 / g p₀, div_pos two_pos (hg p₀), ?_⟩
  have key : ∀ (k : ℕ) (l : ZMod N) (s : ℕ → ZMod N), s k ≠ l → BT N (pgt (rP N) s) (vx l) (2 / g p₀ * dist (pgt (rP N) s) (vx l)) := by
    intro k
    have base : ∀ (l : ZMod N) (s : ℕ → ZMod N), s 0 ≠ l → BT N (pgt (rP N) s) (vx l) (2 / g p₀ * dist (pgt (rP N) s) (vx l)) := fun l s hs => by
      refine (BT_two hN h4 ⟨s, rfl⟩ (vx_mem hN l)).mono ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (hg p₀)]
      exact mul_le_mul_of_nonneg_left (hd l s hs) zero_le_two
    induction k with
    | zero => exact base
    | succ k ih =>
      intro l s hs
      by_cases h2 : s 0 = l
      · have h3 := (ih l (sh s) hs).scale hN l
        have e := pt_scons h0 h1 s
        rw [h2] at e
        rw [e]
        rw [fN_vx] at h3
        have e2 : rP N * (2 / g p₀ * dist (pgt (rP N) (sh s)) (vx l)) = 2 / g p₀ * dist (fN (rP N) l (pgt (rP N) (sh s))) (vx l) := by
          conv_rhs => rw [← fN_vx (rP N) l, fN_dist h0]
          ring
        rw [← e2]; exact h3
      · exact base l s h2
  rintro l _ ⟨s, rfl⟩
  by_cases h : ∃ k, s k ≠ l
  · obtain ⟨k, hk⟩ := h; exact key k l s hk
  · push Not at h
    have : s = fun _ => l := funext h
    rw [this, pt_const h0 h1, dist_self, mul_zero]
    exact ⟨Path.refl _, fun _ => vx_mem hN l, fun _ _ => by simp⟩

/-- **Neighbouring pieces**: `|z₀ - z₁| ≥ ε (|z₀ - x_i| + |z₁ - x_i|)` -/
theorem neighbour_estimate : ∃ ε > (0 : ℝ), ∀ s t : ℕ → ZMod N, t 0 = s 0 + 1 →
    ε * (dist (pgt (rP N) s) (xN N (s 0)) + dist (pgt (rP N) t) (xN N (s 0))) ≤ dist (pgt (rP N) s) (pgt (rP N) t) := by
  have h0 := r0 hN; have h1 := r1 hN
  obtain ⟨ε, hε, h⟩ := exists_eps_pt hN h4
  refine ⟨ε, hε, ?_⟩
  -- the lower side
  have low : ∀ s : ℕ → ZMod N, s 0 = 0 → ht N (pgt (rP N) s) ≤ -(ε * dist (pgt (rP N) s) (xN N 0)) := fun s hs => by
    rw [pt_scons h0 h1, hs, ht_f0 hN, xN, zero_add, fN_dist h0, dist_eq_norm]
    have := mul_le_mul_of_nonneg_left (h (sh s)) h0
    linarith
  -- the common point is fixed by the reflection
  have hx : vx (1 : ZMod N) * (starRingEnd ℂ) (xN N 0) = xN N 0 := by
    have e1 : xN N 0 = pgt (rP N) (scons 0 (tailA (kN N : ZMod N) 0)) := by rw [pt_cons hN, pt_tailA hN]; rfl
    have e2 : xN N 0 = pgt (rP N) (scons 1 (tailB (kN N : ZMod N) 0)) := by
      rw [pt_cons hN, pt_tailB hN, xN_eq hN h4 0]; congr 1; ring
    rw [e2, ← pt_refl hN h4, ← e2, e1]
    congr 1; funext k
    cases k with
    | zero => simp [scons]
    | succ k => simp only [scons, tailA, tailB]; ring
  have key : ∀ s t : ℕ → ZMod N, s 0 = 0 → t 0 = 1 →
      ε * (dist (pgt (rP N) s) (xN N 0) + dist (pgt (rP N) t) (xN N 0)) ≤ dist (pgt (rP N) s) (pgt (rP N) t) := by
    intro s t hs ht1
    have h2 := low s hs
    have h3 := low (fun k => -t k + 1) (by simp [ht1])
    rw [pt_refl hN h4, ht_refl] at h3
    have e : dist (vx (1 : ZMod N) * (starRingEnd ℂ) (pgt (rP N) t)) (xN N 0) = dist (pgt (rP N) t) (xN N 0) := by
      conv_lhs => rw [← hx]
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, ← map_sub, norm_mul, norm_vx, one_mul, RCLike.norm_conj]
    rw [e] at h3
    have h5 := abs_ht_le (N := N) (pgt (rP N) s - pgt (rP N) t)
    rw [ht_sub] at h5
    rw [dist_eq_norm (pgt (rP N) s) (pgt (rP N) t)]
    have := neg_abs_le (ht N (pgt (rP N) s) - ht N (pgt (rP N) t))
    linarith
  intro s t hst
  have h2 := key (fun k => s k + -(s 0)) (fun k => t k + -(s 0)) (by simp) (by simp only [hst]; ring)
  have e : xN N 0 = vx (-(s 0)) * xN N (s 0) := by
    simp only [xN, fN]
    have a1 : (vx (0 : ZMod N) : ℂ) = vx (-(s 0)) * vx (s 0) := by rw [← vx_add, neg_add_cancel]
    have a2 : (vx (0 + (kN N : ZMod N)) : ℂ) = vx (-(s 0)) * vx (s 0 + (kN N : ZMod N)) := by rw [← vx_add]; congr 1; ring
    rw [a1, a2]; ring
  have hrot : ∀ a b : ℂ, dist (vx (-(s 0)) * a) (vx (-(s 0)) * b) = dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_vx, one_mul]
  rw [pt_shift, pt_shift, e, hrot, hrot, hrot] at h2
  exact h2

/-- **Theorem 8.7, Block 4: the polygasket is of bounded turning**: any two points `z₀`, `z₁` are joined by a curve in `𝒫_N` of diameter at most `L |z₀ - z₁|`. -/
theorem bounded_turning : ∃ L > (0 : ℝ), ∀ z₀ ∈ PN N, ∀ z₁ ∈ PN N, BT N z₀ z₁ (L * dist z₀ z₁) := by
  classical
  have h0 := r0 hN; have h1 := r1 hN
  obtain ⟨C, hC, hvert⟩ := turning_vertex hN h4
  obtain ⟨ε, hε, hnb⟩ := neighbour_estimate hN h4
  -- `d₀`
  let g : ZMod N × ZMod N → ℝ := fun p => if p.2 = p.1 ∨ p.2 = p.1 + 1 ∨ p.1 = p.2 + 1 then 1 else
    Metric.infDist (vx (0 : ZMod N)) ((fun q : ℂ × ℂ => q.1 - q.2 + vx (0 : ZMod N)) '' ((fN (rP N) p.1 '' PN N) ×ˢ (fN (rP N) p.2 '' PN N)))
  have hcomp : ∀ p : ZMod N × ZMod N, IsCompact ((fun q : ℂ × ℂ => q.1 - q.2 + vx (0 : ZMod N)) '' ((fN (rP N) p.1 '' PN N) ×ˢ (fN (rP N) p.2 '' PN N))) := fun p =>
    ((piece_compact hN p.1).prod (piece_compact hN p.2)).image (by fun_prop)
  have hg : ∀ p, 0 < g p := fun p => by
    by_cases h : p.2 = p.1 ∨ p.2 = p.1 + 1 ∨ p.1 = p.2 + 1
    · simp only [g, if_pos h]; exact one_pos
    · simp only [g, if_neg h]
      refine ((hcomp p).isClosed.notMem_iff_infDist_pos ((Set.Nonempty.prod (s := fN (rP N) p.1 '' PN N) (t := fN (rP N) p.2 '' PN N) ⟨_, ⟨_, vx_mem hN 0, rfl⟩⟩ ⟨_, ⟨_, vx_mem hN 0, rfl⟩⟩).image _)).1 ?_
      rintro ⟨⟨_, _⟩, ⟨⟨_, ⟨s, rfl⟩, rfl⟩, ⟨_, ⟨t, rfl⟩, rfl⟩⟩, e⟩
      have e : fN (rP N) p.1 (pgt (rP N) s) - fN (rP N) p.2 (pgt (rP N) t) + vx (0 : ZMod N) = vx (0 : ZMod N) := e
      have e2 := sub_eq_zero.1 (add_eq_right.1 e)
      rw [← pt_cons hN, ← pt_cons hN] at e2
      push Not at h
      rcases ((poly_glued hN h4).glue (scons p.1 s) (scons p.2 t) (fun e => h.1 e.symm)).1 (Subtype.ext e2) with ⟨i, ⟨a1, -, a2, -⟩ | ⟨a1, -, a2, -⟩⟩
      · exact h.2.1 (by rw [← a1] at a2; exact a2)
      · exact h.2.2 (by rw [← a1] at a2; exact a2)
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min g
  set L := C / ε + 2 / g p₀ with hL
  have hL1 : C / ε ≤ L := by rw [hL]; linarith [div_pos two_pos (hg p₀)]
  have hL2 : 2 / g p₀ ≤ L := by rw [hL]; linarith [div_pos hC hε]
  have hLpos : 0 < L := (div_pos hC hε).trans_le hL1
  refine ⟨L, hLpos, ?_⟩
  -- points in adjacent pieces
  have adj : ∀ s t : ℕ → ZMod N, t 0 = s 0 + 1 → BT N (pgt (rP N) s) (pgt (rP N) t) (L * dist (pgt (rP N) s) (pgt (rP N) t)) := by
    intro s t hst
    have a1 := (hvert (s 0 + (kN N : ZMod N)) _ ⟨sh s, rfl⟩).scale hN (s 0)
    have a2 := (hvert (s 0 + 1 - (kN N : ZMod N)) _ ⟨sh t, rfl⟩).scale hN (s 0 + 1)
    rw [mul_left_comm, ← fN_dist h0 (s 0), ← pt_scons h0 h1] at a1
    rw [mul_left_comm, ← fN_dist h0 (s 0 + 1), ← hst, ← pt_scons h0 h1, hst, ← xN_eq hN h4] at a2
    refine (BT.trans a1 a2.symm).mono ?_
    have h2 := hnb s t hst
    change C * dist (pgt (rP N) s) (xN N (s 0)) + C * dist (pgt (rP N) t) (xN N (s 0)) ≤ _
    calc _ = C / ε * (ε * (dist (pgt (rP N) s) (xN N (s 0)) + dist (pgt (rP N) t) (xN N (s 0)))) := by field_simp
      _ ≤ C / ε * dist (pgt (rP N) s) (pgt (rP N) t) := mul_le_mul_of_nonneg_left h2 (div_pos hC hε).le
      _ ≤ _ := mul_le_mul_of_nonneg_right hL1 dist_nonneg
  have base : ∀ s t : ℕ → ZMod N, s 0 ≠ t 0 → BT N (pgt (rP N) s) (pgt (rP N) t) (L * dist (pgt (rP N) s) (pgt (rP N) t)) := by
    intro s t hst
    by_cases h2 : t 0 = s 0 + 1
    · exact adj s t h2
    by_cases h3 : s 0 = t 0 + 1
    · rw [dist_comm]; exact (adj t s h3).symm
    have h5 := hp₀ (s 0, t 0)
    have h6 : ¬ (t 0 = s 0 ∨ t 0 = s 0 + 1 ∨ s 0 = t 0 + 1) := by push Not; exact ⟨hst.symm, h2, h3⟩
    simp only [g, if_neg h6] at h5
    have h7 : g p₀ ≤ dist (pgt (rP N) s) (pgt (rP N) t) := by
      have h8 : pgt (rP N) s - pgt (rP N) t + vx (0 : ZMod N) ∈
          (fun q : ℂ × ℂ => q.1 - q.2 + vx (0 : ZMod N)) '' ((fN (rP N) (s 0) '' PN N) ×ˢ (fN (rP N) (t 0) '' PN N)) :=
        ⟨(pgt (rP N) s, pgt (rP N) t), ⟨⟨_, ⟨sh s, rfl⟩, (pt_scons h0 h1 s).symm⟩, ⟨_, ⟨sh t, rfl⟩, (pt_scons h0 h1 t).symm⟩⟩, rfl⟩
      refine h5.trans ((Metric.infDist_le_dist_of_mem h8).trans (le_of_eq ?_))
      rw [dist_comm, dist_eq_norm, dist_eq_norm]; congr 1; ring
    refine (BT_two hN h4 ⟨s, rfl⟩ ⟨t, rfl⟩).mono ?_
    calc (2 : ℝ) = 2 / g p₀ * g p₀ := (div_mul_cancel₀ _ (hg p₀).ne').symm
      _ ≤ _ := mul_le_mul hL2 h7 (hg p₀).le hLpos.le
  have key : ∀ (k : ℕ) (s t : ℕ → ZMod N), s k ≠ t k → BT N (pgt (rP N) s) (pgt (rP N) t) (L * dist (pgt (rP N) s) (pgt (rP N) t)) := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih =>
      intro s t hst
      by_cases h2 : s 0 = t 0
      · have h3 := (ih (sh s) (sh t) hst).scale hN (s 0)
        rw [mul_left_comm, ← fN_dist h0 (s 0), ← pt_scons h0 h1, h2, ← pt_scons h0 h1] at h3
        exact h3
      · exact base s t h2
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  by_cases h : ∃ k, s k ≠ t k
  · obtain ⟨k, hk⟩ := h; exact key k s t hk
  · push Not at h
    rw [funext h, dist_self, mul_zero]
    exact ⟨Path.refl _, fun _ => ⟨t, rfl⟩, fun _ _ => by simp⟩

end

end Gasket
