import Gasket.BlocksPieces
import Gasket.BlocksRigid
import Gasket.BlocksBase
import Gasket.BlocksSectors

/-!
# Further clauses of the blocks

Clauses of the block statements of the article which are not part of the theorem of the block in the other files.
-/

namespace Gasket.BlocksRest

open Gasket Complex Function Set Filter Topology Polynomial
open OnePoint hiding some

variable {lam mu : ℂ} {n m : ℕ}

/-- Block "The coordinate of `B`", last clause: `∞` is the only preimage of `∞` in `B`, if no free critical value lies in `B`. -/
theorem coordB_infty (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hB : Boettcher) (hcv : NoCV lam n m) {x : Sph} (hx : x ∈ Bas lam n m)
    (h : Rhat lam n m x = ∞) : x = ∞ :=
  (Rhat_eq_infty h).resolve_right fun h0 => (BlocksBase.lemma_2_1_block1 hlam hn hm hB hcv).2.1 (h0 ▸ hx)

/-- Block "Local connectivity", the clauses on `β` and on the free critical values. -/
theorem Jloc_beta (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (h : IsMS lam n m) :
    IsConnected (frontier (Bas lam n m)) ∧ LocallyConnectedSpace (frontier (Bas lam n m)) ∧ NoCV lam n m := by
  obtain ⟨γ, δ, h1, -, -, -, h2, -, h3, -⟩ := theoremA_MS hB hS hM hNI hlam hn hm h
  refine ⟨?_, (BlocksBase.lemma_2_7_block2 hlam hn hm hB hS hM hNI h).2.2.lc, fun c hc hcB => ?_⟩
  · rw [← h2]; exact isConnected_range (continuous_coe.comp h1)
  · obtain ⟨θ, hθ⟩ := (h2 ▸ h.crit c hc : (c : Sph) ∈ range fun θ => (γ θ : Sph))
    have h4 : (R lam n m c : Sph) ∈ frontier (Bas lam n m) := by
      rw [← h2, ← coe_injective hθ, h3]; exact ⟨_, rfl⟩
    exact frontier_component_disjoint (isOpen_basin hlam hn hm) _ h4 (connectedComponentIn_subset _ _ hcB)

/-- Block "One zero in each sector", last clause of the first sentence: the zero `g_j(0)` lies in the open sector `S_j = g_j(Ω)`, because `0 ∈ Ω`. -/
theorem onezero_open [NeZero (n + m)] {Φ : ℂ → Sph} {b : ZMod (n + m) → ℂ → ℂ} (D : DiscCoord lam n m Φ)
    (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : ((0 : ℂ) : Sph) ∈ Om lam n m ∧ ∀ j, (b j 0 : Sph) ∈ brS b j '' Om lam n m := by
  have h0 : ((0 : ℂ) : Sph) ∈ Om lam n m := fun h => by
    rcases (closure_eq_self_union_frontier (Bas lam n m) ▸ h : _ ∈ Bas lam n m ∪ frontier (Bas lam n m)) with h | h
    · exact D.zero_mem_KC hn h
    · exact zero_notMem_frontier hlam hn hm h
  exact ⟨h0, fun j => ⟨_, h0, rfl⟩⟩

/-- Block "Möbius conjugacies are rotations", with the formula for `M`. The hypothesis `hbc` says that the Fatou set of `R_μ` is the basin of `∞`. -/
theorem moebius_full (hn : 2 ≤ n) (hm : 1 ≤ m) (hbc : basin mu n m = (Julia mu n m)ᶜ)
    (M : Sph ≃ₜ Sph) (hM : ∀ x, M (Rhat lam n m x) = Rhat mu n m (M x))
    (hab : ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ z : ℂ, c * z + d ≠ 0 → M (z : Sph) = (((a * z + b) / (c * z + d) : ℂ) : Sph)) :
    ∃ ζ : ℂ, ζ ^ (n - 1) = 1 ∧ (∀ z : ℂ, M (z : Sph) = ((ζ * z : ℂ) : Sph)) ∧ mu = lam * ζ ^ (m + 1) ∧ mu = lam * ζ ^ (n + m) := by
  suffices h : ∃ ζ : ℂ, ζ ^ (n - 1) = 1 ∧ (∀ z : ℂ, M (z : Sph) = ((ζ * z : ℂ) : Sph)) ∧ mu = lam * ζ ^ (m + 1) by
    obtain ⟨ζ, h1, h2, h3⟩ := h
    exact ⟨ζ, h1, h2, h3, by rw [h3, show n + m = (n - 1) + (m + 1) by omega, pow_add ζ (n - 1), h1, one_mul]⟩
  have hit : ∀ (k : ℕ) (x : Sph), M ((Rhat lam n m)^[k] x) = (Rhat mu n m)^[k] (M x) := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hM, ih, iterate_succ_apply']
  have hinf : M ∞ = ∞ := by
    by_contra hne
    have hfix : ∀ k : ℕ, (Rhat mu n m)^[k] (M ∞) = M ∞ := fun k => by rw [← hit, Rhat_iter_infty]
    have h1 : M ∞ ∉ basin mu n m := fun h1 => by
      have h2 : Tendsto (fun k => (Rhat mu n m)^[k] (M ∞)) atTop (𝓝 ∞) := h1
      simp_rw [hfix] at h2
      exact hne (tendsto_nhds_unique tendsto_const_nhds h2)
    have h2 : M ∞ ∈ closure (basin mu n m) := by
      rw [hbc, mem_compl_iff, not_not] at h1; exact frontier_subset_closure h1
    have h3 : IsOpen (M '' nbInf (3 + ‖lam‖)) := M.isOpenMap _ (isOpen_nbInf _)
    obtain ⟨_, ⟨x, hx, rfl⟩, h4⟩ := mem_closure_iff.1 h2 _ h3 ⟨∞, infty_mem_nbInf _, rfl⟩
    have h5 : Tendsto (fun k => (Rhat lam n m)^[k] x) atTop (𝓝 ∞) := nbInf_subset_basin hn hx
    have h6 := (M.continuous.tendsto ∞).comp h5
    have h7 : Tendsto (fun k => (Rhat mu n m)^[k] (M x)) atTop (𝓝 ∞) := h4
    exact hne (tendsto_nhds_unique (h6.congr fun k => hit k x) h7)
  have h0 : M ((0 : ℂ) : Sph) = ((0 : ℂ) : Sph) := by
    have h1 := hM ((0 : ℂ) : Sph)
    rw [Rhat_zero, hinf] at h1
    exact (Rhat_eq_infty h1.symm).resolve_left fun h2 => coe_ne_infty (0 : ℂ) (M.injective (h2.trans hinf.symm))
  obtain ⟨a, b, c, d, hdet, hab⟩ := hab
  have hne : ∀ z : ℂ, M (z : Sph) ≠ ∞ := fun z h => coe_ne_infty z (M.injective (h.trans hinf.symm))
  have hc : c = 0 := by
    by_contra hc
    have hcont : Continuous fun z : ℂ => (c * z + d) * low (M (z : Sph)) :=
      ((continuous_const.mul continuous_id).add continuous_const).mul
        (continuousOn_univ.1 (low_continuousOn (M.continuous.comp continuous_coe).continuousOn fun z _ => hne z))
    have hcont' : Continuous fun z : ℂ => a * z + b := (continuous_const.mul continuous_id).add continuous_const
    have hd : Dense ({-d / c}ᶜ : Set ℂ) := dense_compl_singleton _
    have h1 := Continuous.ext_on hd hcont hcont' fun z hz => by
      have h2 : c * z + d ≠ 0 := fun h => hz (by change z = _; rw [eq_div_iff hc]; linear_combination h)
      rw [hab z h2, low_coe, mul_div_cancel₀ _ h2]
    have h2 := congrFun h1 (-d / c)
    beta_reduce at h2
    rw [mul_div_cancel₀ _ hc, neg_add_cancel, zero_mul] at h2
    apply hdet
    field_simp at h2; linear_combination h2
  subst hc
  rw [mul_zero, sub_zero] at hdet
  have ha : a ≠ 0 := left_ne_zero_of_mul hdet
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hdet
  have hz : ∀ z : ℂ, M (z : Sph) = (((a * z + b) / d : ℂ) : Sph) := fun z => by
    have := hab z (by rw [zero_mul, zero_add]; exact hd0)
    rwa [zero_mul, zero_add] at this
  have hb : b = 0 := by
    have h1 := (hz 0).symm.trans h0
    have h2 := coe_injective h1
    rw [mul_zero, zero_add, div_eq_zero_iff, or_iff_left hd0] at h2; exact h2
  subst hb
  set ζ := a / d with hζ
  have hζ0 : ζ ≠ 0 := div_ne_zero ha hd0
  have hz : ∀ z : ℂ, M (z : Sph) = ((ζ * z : ℂ) : Sph) := fun z => by rw [hz, add_zero, hζ, div_mul_eq_mul_div]
  have key : ∀ z : ℂ, z ≠ 0 → z ^ (n + m) * (ζ - ζ ^ n) = mu / ζ ^ m - ζ * lam := fun z h1 => by
    have h2 := hM (z : Sph)
    rw [Rhat_coe h1, hz, hz, Rhat_coe (mul_ne_zero hζ0 h1)] at h2
    have h3 := coe_injective h2
    rw [R, R, mul_pow, mul_pow] at h3
    have h4 := pow_ne_zero m h1
    have h5 := pow_ne_zero m hζ0
    rw [pow_add]
    field_simp at h3 ⊢
    linear_combination h3
  have h1 := key 1 one_ne_zero
  have h2 := key 2 two_ne_zero
  rw [one_pow, one_mul] at h1
  have h3 : ((2 : ℂ) ^ (n + m) - 1) * (ζ - ζ ^ n) = 0 := by linear_combination h2 - h1
  have h4 : ((2 : ℂ) ^ (n + m) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    intro h5
    have h6 : (2 : ℕ) ^ (n + m) = 1 := by exact_mod_cast h5
    have := Nat.one_lt_two_pow (show n + m ≠ 0 by omega); omega
  have h5 : ζ ^ n = ζ := (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4)).symm
  refine ⟨ζ, ?_, hz, ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rw [pow_succ] at h5; exact mul_right_cancel₀ hζ0 (h5.trans (one_mul ζ).symm)
  · rw [h5, sub_self, eq_comm, sub_eq_zero, div_eq_iff (pow_ne_zero m hζ0)] at h1
    rw [h1, pow_succ]; ring

/-- Block "Möbius conjugacies are rotations", as in the text: under (G). -/
theorem moebius_G (hSu : SullivanG) (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : HypG mu n m)
    (M : Sph ≃ₜ Sph) (hM : ∀ x, M (Rhat lam n m x) = Rhat mu n m (M x))
    (hab : ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ z : ℂ, c * z + d ≠ 0 → M (z : Sph) = (((a * z + b) / (c * z + d) : ℂ) : Sph)) :
    ∃ ζ : ℂ, ζ ^ (n - 1) = 1 ∧ (∀ z : ℂ, M (z : Sph) = ((ζ * z : ℂ) : Sph)) ∧ mu = lam * ζ ^ (m + 1) ∧ mu = lam * ζ ^ (n + m) :=
  moebius_full hn hm (fatou_G hSu hmu hn hm h) M hM hab

/-- Block "The images of `B` and `T`", first sentence, for a homeomorphism of the sphere: the pair `B, T` goes to the pair `B', T'`, also if `n = m`. -/
theorem _root_.Gasket.Model.sphere_pair {mu : ℂ} {n' m' : ℕ} [NeZero (n + m)] [NeZero (n' + m')] {hlam : lam ≠ 0} {hn : 2 ≤ n} {hm : 1 ≤ m} {hmu : mu ≠ 0} {hn' : 2 ≤ n'} {hm' : 1 ≤ m'}
    {I : Input lam n m} {d} (M : Model hlam hn hm I d) {I' : Input mu n' m'} {d'} (M' : Model hmu hn' hm' I' d') (h1 : basin lam n m = (Julia lam n m)ᶜ)
    (h2 : basin mu n' m' = (Julia mu n' m')ᶜ) (H : Sph ≃ₜ Sph) (hJ : H '' Julia lam n m = Julia mu n' m') :
    (H '' Bas lam n m = Bas mu n' m' ∧ H '' Trap lam n m = Trap mu n' m') ∨ (H '' Bas lam n m = Trap mu n' m' ∧ H '' Trap lam n m = Bas mu n' m') := by
  obtain ⟨hnn, hmm⟩ := (M.theoremD_c M' h1 h2 H hJ).1
  have C := M.comps
  have C' := M'.comps
  have hb := image_basin hJ h1 h2
  have hb' : H.symm '' basin mu n' m' = basin lam n m := by rw [← hb, ← image_comp]; simp
  choose φ hφ using fun E => C'.mem_FC.1 (image_FC H hb (C.mem_FC.2 ⟨E, rfl⟩))
  have hinj : Injective φ := fun E E' h => C.inj (H.injective.image_injective ((hφ E).symm.trans (h ▸ hφ E')))
  have hsurj : Surjective φ := fun E' => by
    obtain ⟨E, hE⟩ := C.mem_FC.1 (image_FC H.symm hb' (C'.mem_FC.2 ⟨E', rfl⟩))
    refine ⟨E, C'.inj ?_⟩
    rw [hφ, hE, ← image_comp]; simp
  rw [← C.none', ← C.nil, ← C'.none', ← C'.nil, ← hφ, ← hφ]
  rcases BlocksPieces.theoremD_c_block2_pair (I.sys hlam hn hm) (I'.sys hmu hn' hm') (Equiv.ofBijective φ ⟨hinj, hsurj⟩) (fun E E' => by
    change (I'.sys hmu hn' hm').cn (φ E) (φ E') = _
    rw [← C'.cn_eq, ← C.cn_eq, hφ, hφ, ← H.image_frontier, ← H.image_frontier, ← image_inter H.injective,
      ncard_image_of_injective _ H.injective]) (by rw [hnn, hmm]) with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · have h5 : φ none = none := h5
    have h6 : φ (some []) = some [] := h6
    exact Or.inl ⟨by rw [h5], by rw [h6]⟩
  · have h5 : φ none = some [] := h5
    have h6 : φ (some []) = none := h6
    exact Or.inr ⟨by rw [h5], by rw [h6]⟩

/-- The same for the maps with (G), without the data of the model. -/
theorem theoremD_c_block2_pair_G {n' m' : ℕ} (hB : Boettcher) (hC : Caratheodory) (hS : Schoenflies) (hSu : SullivanG) (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hn' : 2 ≤ n') (hm' : 1 ≤ m') (h : HypG lam n m) (h' : HypG mu n' m') (H : Sph ≃ₜ Sph)
    (hJ : H '' Julia lam n m = Julia mu n' m') :
    (H '' Bas lam n m = Bas mu n' m' ∧ H '' Trap lam n m = Trap mu n' m') ∨ (H '' Bas lam n m = Trap mu n' m' ∧ H '' Trap lam n m = Bas mu n' m') := by
  have : NeZero (n + m) := ⟨by omega⟩
  have : NeZero (n' + m') := ⟨by omega⟩
  obtain ⟨I, d, M⟩ := model_G hlam hn hm hB hC hS h
  obtain ⟨I', d', M'⟩ := model_G hmu hn' hm' hB hC hS h'
  exact M.sphere_pair M' (fatou_G hSu hlam hn hm h) (fatou_G hSu hmu hn' hm' h') H hJ

end Gasket.BlocksRest
