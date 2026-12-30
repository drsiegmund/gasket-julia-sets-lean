import Gasket.SymmMain
import Gasket.Blocks

/-!
# The homeomorphisms of the Julia set in blocks (Corollary 7.6)

`corollary_7_6_block4` is Block 4 in the proof of Corollary 7.6, and so on. For a homeomorphism `h : J → J` the sign `ε(h)` is `(σ h).1` (`true` is `+1`, and `sg N`
turns it into `±1`), and `ch h l` is `h_l = R ∘ h ∘ g_l`; by `Blocks.tree_unique` both are determined by `h`. `chw T h w` is `h_w`, and `Start A h e b` says that
`h(c_0) = c_e` and `h(c_1) = c_{e+ε}`, where `b` is the sign `ε`; the article calls the pair `(e, ε)` the *type* of `h`. On the sphere `rot u` is `z ↦ uz`, `refl u` is `z ↦ u z̄`, and `rcp` is `z ↦ 1/z`.
-/

namespace Gasket.BlocksHomeo

open Function Set GasketSystem

/-! ### A homeomorphism is known by its start and its signs -/

section tree
variable {J : Type*} [TopologicalSpace J] {N n m : ℕ} [NeZero N] {A : AngleData J N n m} {σ : (J ≃ₜ J) → Aut N} {ch : (J ≃ₜ J) → ZMod N → (J ≃ₜ J)}

/-- the start of `h` is `(e, ε)`: `h(c_0) = c_e`, `h(c_1) = c_{e+ε}` -/
def Start (A : AngleData J N n m) (h : J ≃ₜ J) (e : ZMod N) (b : Bool) : Prop :=
  h (A.toSystem.c 0) = A.toSystem.c e ∧ h (A.toSystem.c 1) = A.toSystem.c (e + sg N b)

/-- the maps `h_w`: `h_∅ = h`, `h_{lw} = (h_l)_w` -/
def chw (_ : Tree A.toSystem A.toSystem σ ch) (h : J ≃ₜ J) : List (ZMod N) → (J ≃ₜ J)
  | [] => h
  | l :: w => chw ‹_› (ch h l) w

variable (T : Tree A.toSystem A.toSystem σ ch)
include T

theorem chw_append (h : J ≃ₜ J) (w : List (ZMod N)) (l) : chw T h (w ++ [l]) = ch (chw T h w) l := by
  induction w generalizing h with
  | nil => rfl
  | cons a w ih => exact ih _

omit T [TopologicalSpace J] in
theorem three_le (A : AngleData J N n m) : 3 ≤ N := by have := A.hn; have := A.hm; have := A.hN; omega

theorem start_sigma {h : J ≃ₜ J} {e b} (hs : Start A h e b) : (σ h).1 = b ∧ cor (σ h) 0 = e := by
  have h0 := hs.1; have h1 := hs.2
  rw [crit_image h (T.im h)] at h0 h1
  have e0 := A.toSystem.c_inj h0
  have e1 := A.toSystem.c_inj h1
  rw [← zero_add (1 : ZMod N), cor_succ, e0] at e1
  exact ⟨sg_inj (three_le A) (add_left_cancel e1), e0⟩

theorem sigma_eq {h h' : J ≃ₜ J} {e b} (hs : Start A h e b) (hs' : Start A h' e b) : σ h = σ h' := by
  obtain ⟨a1, a2⟩ := start_sigma T hs
  obtain ⟨b1, b2⟩ := start_sigma T hs'
  have e1 : (σ h).1 = (σ h').1 := a1.trans b1.symm
  refine Prod.ext e1 ?_
  rw [← b2, cor_eq, cor_eq, act_eq, act_eq, e1] at a2
  simpa using a2

theorem start_self (h : J ≃ₜ J) : Start A h (cor (σ h) 0) (σ h).1 :=
  ⟨crit_image h (T.im h) 0, by rw [crit_image h (T.im h), ← cor_succ, zero_add]⟩

/-- **Corollary 7.6, Block 1** (The type of a homeomorphism). Every homeomorphism `h` has exactly one start `(e, ε)`, and `ε` is its sign. The start determines what `h` does with all critical points and with all
pieces: `h(c_j) = c_{e+εj}`, and `h(J_l)` is `J_{e+l}` for `ε = 1` and `J_{e-l-1}` for `ε = -1`. -/
theorem corollary_7_6_block1 (h : J ≃ₜ J) : (∃! p : ZMod N × Bool, Start A h p.1 p.2) ∧ ∀ e b, Start A h e b → b = (σ h).1 ∧
    (∀ j, h (A.toSystem.c j) = A.toSystem.c (e + sg N b * j)) ∧
    ∀ l, h '' range (A.toSystem.g l) = range (A.toSystem.g (if b then e + l else e - l - 1)) := by
  refine ⟨⟨(_, _), start_self T h, ?_⟩, ?_⟩
  · rintro ⟨e, b⟩ hs
    obtain ⟨a1, a2⟩ := start_sigma T hs
    exact Prod.ext a2.symm a1.symm
  · rintro e b hs
    obtain ⟨rfl, rfl⟩ := start_sigma T hs
    refine ⟨rfl, fun j => ?_, fun l => ?_⟩
    · rw [crit_image h (T.im h)]; congr 1
      rcases σ h with ⟨_ | _, r⟩ <;> simp [cor, act, sg] <;> ring
    · rw [T.im]; congr 2
      rcases σ h with ⟨_ | _, r⟩ <;> simp [cor, act] <;> ring

/-- **Corollary 7.6, Block 2** (The type of h_l): if `h`, `h'` have the same start and `h_l`, `h'_l` have the same sign, then `h_l`, `h'_l` have the same start. -/
theorem corollary_7_6_block2 {h h' : J ≃ₜ J} {e b} (hs : Start A h e b) (hs' : Start A h' e b) (l : ZMod N) (hl : (σ (ch h l)).1 = (σ (ch h' l)).1) :
    ∃ e' b', Start A (ch h l) e' b' ∧ Start A (ch h' l) e' b' := by
  have hσ := sigma_eq T hs hs'
  have hv := v_orbit (S := A.toSystem) l 0
  have e1 := Blocks.ix_map T (ch h l) hv
  have e2 := Blocks.ix_map T (ch h' l) hv
  change Blocks.ix _ (ch h l (A.toSystem.v l)) = _ at e1
  change Blocks.ix _ (ch h' l (A.toSystem.v l)) = _ at e2
  rw [T.v1] at e1 e2
  rw [hσ, e2, act_eq, act_eq, hl] at e1
  have hσ' : σ (ch h l) = σ (ch h' l) := Prod.ext hl (add_left_cancel e1).symm
  exact ⟨_, _, start_self T _, hσ' ▸ start_self T (ch h' l)⟩

/-- **Type and signs determine h on every level**: if `h`, `h'` have the same start, and `ε(h_w) = ε(h'_w)` for all words `w` with `|w| ≤ k`, then `h(x) = h'(x)` for all `x` with
`R^k(x) ∈ Crit`. -/
theorem decide_levels (k : ℕ) {h h' : J ≃ₜ J} {e b} (hs : Start A h e b) (hs' : Start A h' e b)
    (hw : ∀ w : List (ZMod N), w.length ≤ k → (σ (chw T h w)).1 = (σ (chw T h' w)).1) {x : J} (hx : A.toSystem.R^[k] x ∈ range A.toSystem.c) : h x = h' x := by
  induction k generalizing h h' e b x with
  | zero =>
    obtain ⟨j, rfl⟩ := hx
    rw [((corollary_7_6_block1 T h).2 _ _ hs).2.1, ((corollary_7_6_block1 T h').2 _ _ hs').2.1]
  | succ k ih =>
    rw [iterate_succ_apply] at hx
    obtain ⟨l, hl⟩ := A.toSystem.cover x
    obtain ⟨e', b', s1, s2⟩ := corollary_7_6_block2 T hs hs' l (hw [l] (by simp))
    have h1 := ih s1 s2 (fun w hk => hw (l :: w) (by simpa using hk)) hx
    rw [T.res, T.res, hl] at h1
    have m1 : h x ∈ range (A.toSystem.g (if b then e + l else e - l - 1)) := by rw [← ((corollary_7_6_block1 T h).2 _ _ hs).2.2]; exact ⟨x, ⟨_, hl⟩, rfl⟩
    have m2 : h' x ∈ range (A.toSystem.g (if b then e + l else e - l - 1)) := by rw [← ((corollary_7_6_block1 T h').2 _ _ hs').2.2]; exact ⟨x, ⟨_, hl⟩, rfl⟩
    rw [← g_R m1, ← g_R m2, h1]

/-- **Corollary 7.6, Block 3** (Type and signs determine h): if `h`, `h'` have the same start and `ε(h_w) = ε(h'_w)` for all words `w`, then `h = h'`. The density is `dense_crit`. -/
theorem corollary_7_6_block3 [T2Space J] (hd : Dense {x : J | ∃ k, A.toSystem.R^[k] x ∈ range A.toSystem.c}) {h h' : J ≃ₜ J} {e b} (hs : Start A h e b) (hs' : Start A h' e b)
    (hw : ∀ w : List (ZMod N), (σ (chw T h w)).1 = (σ (chw T h' w)).1) : h = h' := by
  refine Homeomorph.ext fun x => congrFun (Continuous.ext_on hd h.continuous h'.continuous fun x hx => ?_) x
  obtain ⟨k, hk⟩ := hx
  exact decide_levels T k hs hs' (fun w _ => hw w) hk

/-! ### The signs are not free -/

/-- **The signs**: for `n ≠ m` all signs of `h` are equal; for `κ ≠ 1/2` all signs after the first one are `+1`. -/
theorem signs (h : J ≃ₜ J) : (n ≠ m → ∀ w, (σ (chw T h w)).1 = (σ h).1) ∧ (Blocks.kappa A ≠ 1 / 2 → ∀ w, w ≠ [] → (σ (chw T h w)).1 = true) := by
  constructor
  · intro hnm w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w l ih => rw [chw_append, Blocks.signs_agree T hnm, ih]
  · intro hk w hw
    obtain ⟨w, l, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
    rw [List.concat_eq_append] at *
    rw [chw_append]
    by_contra hc
    exact hk (Blocks.kappa_half_of_reflection T ⟨_, _, rfl⟩ (by simpa using hc))

/-- **Corollary 7.6, Block 4** (The type determines h): let `n ≠ m` or `κ ≠ 1/2`. Homeomorphisms with the same start are equal. The start `(e, -1)` needs `n = m` or `κ = 1/2`. -/
theorem corollary_7_6_block4 [T2Space J] (hd : Dense {x : J | ∃ k, A.toSystem.R^[k] x ∈ range A.toSystem.c}) (hk : n ≠ m ∨ Blocks.kappa A ≠ 1 / 2) :
    (∀ (h h' : J ≃ₜ J) e b, Start A h e b → Start A h' e b → h = h') ∧ ∀ (h : J ≃ₜ J) e, Start A h e false → n = m ∨ Blocks.kappa A = 1 / 2 := by
  constructor
  · intro h h' e b hs hs'
    have h0 : (σ h).1 = (σ h').1 := (start_sigma T hs).1.trans (start_sigma T hs').1.symm
    refine corollary_7_6_block3 T hd hs hs' fun w => ?_
    rcases hk with hk | hk
    · rw [(signs T h).1 hk, (signs T h').1 hk, h0]
    · by_cases hw : w = []
      · subst hw; exact h0
      · rw [(signs T h).2 hk w hw, (signs T h').2 hk w hw]
  · intro h e hs
    by_contra hc
    push Not at hc
    have h1 := (signs T h).1 hc.1 [0]
    rw [(signs T h).2 hc.2 [0] (by simp), (start_sigma T hs).1] at h1
    exact absurd h1 (by decide)

end tree

/-! ### The actual maps -/

section maps
open Complex OnePoint ComplexConjugate

variable {lam : ℂ} {n m : ℕ}

/-- The density of the preimages of `Crit` in the model which belongs to an external angle of a point of `Crit` -/
theorem dense_model [NeZero (n + m)] (I : Input lam n m) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hg : ∀ l, Continuous ((I.toAngleData hlam hn hm).toSystem.g l)) :
    Dense {x | ∃ k, (I.toAngleData hlam hn hm).toSystem.R^[k] x ∈ range (I.toAngleData hlam hn hm).toSystem.c} := by
  set A := I.toAngleData hlam hn hm with hA
  have hit : ∀ (k : ℕ) (x : Julia lam n m), (((I.sys hlam hn hm).R^[k] x : Julia lam n m) : Sph) = (Rhat lam n m)^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  have hd : Dense (Pre A.toSystem) := by
    refine dense_Pre A (Continuous.subtype_mk (continuous_coe.comp I.rays.cont_γ) _) hg fun x => ?_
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
    change _ ∈ (I.sys hlam hn hm).β
    rw [I.sys_β hlam hn hm]
    change (((I.sys hlam hn hm).R^[k] ⟨y, hyJ⟩ : Julia lam n m) : Sph) ∈ _
    rw [hit]; exact hk
  refine hd.mono fun x hx => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  exact ⟨k, hk⟩

/-- **The preimages of Crit are dense**: the points which some iterate of `R` maps into `Crit` are dense in `J`. As in all theorems on the actual maps, `Crit` lies on the boundary of `B`,
`κ` is given, and the Schoenflies theorem is a hypothesis. -/
theorem dense_crit {k} (hk : IsKappa lam n m k) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) :
    Dense {x : Julia lam n m | ∃ k, ∃ c ∈ Crit lam n m, (Rhat lam n m)^[k] x = (c : Sph)} := by
  have : NeZero (n + m) := ⟨by omega⟩
  obtain ⟨I, P, -⟩ := hk.model hS hlam hn hm hG
  refine (dense_model I hlam hn hm (I.plane hlam hn hm P).hg).mono fun x hx => ?_
  obtain ⟨k, j, hj⟩ := hx
  have hit : ∀ (k : ℕ) (x : Julia lam n m), (((I.sys hlam hn hm).R^[k] x : Julia lam n m) : Sph) = (Rhat lam n m)^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  refine ⟨k, _, (I.crit_eq hn).2 ⟨j, rfl⟩, ?_⟩
  rw [← hit]; exact (congrArg Subtype.val hj).symm

theorem crit_facts (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc : c ∈ Crit lam n m) : c ≠ 0 ∧ c ^ (n + m) = m * lam / n :=
  ⟨crit_ne_zero hlam (by omega) hm hc, hc⟩

/-- **Corollary 7.6, Block 5** (The types of the rotations and the involution): every rotation `z ↦ uz` with `u^N = 1` maps `J` onto itself; and for `c, c' ∈ Crit` exactly one of them maps `c` to `c'`; it maps `ωc` to `ωc'`. -/
theorem corollary_7_6_block5 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (∀ u : ℂ, u ^ (n + m) = 1 → ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = rot u x) ∧
    ∀ c ∈ Crit lam n m, ∀ c' ∈ Crit lam n m, (∃! u : ℂ, u ^ (n + m) = 1 ∧ u * c = c') ∧
      ∀ u : ℂ, u * c = c' → u * (omega (n + m) * c) = omega (n + m) * c' := by
  refine ⟨fun u hu => rot_sym hn hu, fun c hc c' hc' => ⟨?_, ?_⟩⟩
  · obtain ⟨h0, h1⟩ := crit_facts hlam hn hm hc
    obtain ⟨h0', h1'⟩ := crit_facts hlam hn hm hc'
    refine ⟨c' / c, ⟨by rw [div_pow, h1', ← h1, div_self (pow_ne_zero _ h0)], div_mul_cancel₀ _ h0⟩, ?_⟩
    rintro u ⟨-, hu⟩; rw [← hu, mul_div_cancel_right₀ _ h0]
  · rintro u rfl; ring

/-- **Corollary 7.6, Block 5** (The types of the rotations and the involution): let `n = m`, `a^n = λ` and `H(z) = a/z`. Then `R ∘ H = R`, and `z ↦ u H(z)` with `u^N = 1` maps `J` onto itself. For `c, c' ∈ Crit` exactly
one of these maps takes `c` to `c'`; it takes `ωc` to `ω⁻¹c'`. -/
theorem corollary_7_6_block5_involution (hlam : lam ≠ 0) (hn : 2 ≤ n) {a : ℂ} (ha : a ^ n = lam) :
    (∀ z : ℂ, z ≠ 0 → R lam n n (a / z) = R lam n n z) ∧
    (∀ u : ℂ, u ^ (n + n) = 1 → ∃ q : Julia lam n n ≃ₜ Julia lam n n, ∀ x, (q x : Sph) = rot u (rot a (rcp x))) ∧
    ∀ c ∈ Crit lam n n, ∀ c' ∈ Crit lam n n, (∃! u : ℂ, u ^ (n + n) = 1 ∧ u * (a / c) = c') ∧
      ∀ u : ℂ, u * (a / c) = c' → u * (a / (omega (n + n) * c)) = (omega (n + n))⁻¹ * c' := by
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ha; exact hlam ha.symm
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hω0 : omega (n + n) ≠ 0 := by unfold omega; exact exp_ne_zero _
  refine ⟨fun z hz => ?_, fun u hu => inv_sym hlam hn ha hu, fun c hc c' hc' => ⟨?_, ?_⟩⟩
  · simp only [R]; rw [div_pow, ha]; field_simp; ring
  · obtain ⟨h0, h1⟩ := crit_facts hlam hn (by omega) hc
    obtain ⟨h0', h1'⟩ := crit_facts hlam hn (by omega) hc'
    have e : (n : ℂ) * lam / n = lam := by field_simp
    rw [e] at h1 h1'
    refine ⟨c' * c / a, ⟨by rw [div_pow, mul_pow, h1, h1', pow_add, ha, div_self (mul_ne_zero hlam hlam)], by field_simp⟩, ?_⟩
    rintro u ⟨-, hu⟩; rw [← hu]; field_simp
  · rintro u rfl; field_simp

/-- **The case `κ = 1/2`**: then `R` is an MS map, and `λ̄^{n-1} = λ^{n-1}`. -/
theorem kappa_half (hT : ThurstonMS) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hB : Boettcher) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (hk : IsKappa lam n m ((1 / 2 : ℝ) : UnitAddCircle)) :
    IsMS lam n m ∧ conj lam ^ (n - 1) = lam ^ (n - 1) :=
  ⟨isMS_of_half hlam hn hm hG hk, conj_pow_of_half hT hS hM hNI hB hlam hn hm hG hk⟩

theorem norm_one_of (hlam : lam ≠ 0) (hn : 2 ≤ n) {u : ℂ} (hu : u ^ (n + m) * conj lam = lam) : ‖u‖ = 1 := by
  have h1 := congrArg norm hu
  rw [norm_mul, norm_conj, norm_pow] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 (mul_eq_right₀ (norm_ne_zero_iff.2 hlam) |>.1 h1)

/-- **Corollary 7.6, Block 6** (The types of the reflections): let `λ̄^{n-1} = λ^{n-1}`. If `u^N λ̄ = λ`, then `|u| = 1`, and the reflection `z ↦ u z̄` maps `J` onto itself. For `c, c' ∈ Crit` exactly one of
these reflections takes `c` to `c'`; it takes `ωc` to `ω⁻¹c'`. -/
theorem corollary_7_6_block6 (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hc : conj lam ^ (n - 1) = lam ^ (n - 1)) :
    (∀ u : ℂ, u ^ (n + m) * conj lam = lam → ∃ hu : ‖u‖ = 1, ∃ q : Julia lam n m ≃ₜ Julia lam n m, ∀ x, (q x : Sph) = refl u hu x) ∧
    ∀ c ∈ Crit lam n m, ∀ c' ∈ Crit lam n m, (∃! u : ℂ, u ^ (n + m) * conj lam = lam ∧ u * conj c = c') ∧
      ∀ u : ℂ, u * conj c = c' → u * conj (omega (n + m) * c) = (omega (n + m))⁻¹ * c' := by
  have hl : conj lam ≠ 0 := by simpa using hlam
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hω1 : conj (omega (n + m)) = (omega (n + m))⁻¹ :=
    (Complex.inv_eq_conj (norm_eq_one_of_pow_eq_one (omega_pow_self (by omega)) (by omega))).symm
  refine ⟨fun u hu => ⟨norm_one_of hlam hn hu, ?_⟩, fun c hc c' hc' => ⟨?_, ?_⟩⟩
  · obtain ⟨q, hq⟩ := refl_sym hn hc hlam hu
    refine ⟨q, fun x => ?_⟩
    rw [hq]
    induction (x : Sph) using OnePoint.rec with
    | infty => rfl
    | coe w => rw [refl_coe, refl_coe, rot_coe, one_mul]
  · obtain ⟨h0, h1⟩ := crit_facts hlam hn hm hc
    obtain ⟨h0', h1'⟩ := crit_facts hlam hn hm hc'
    have h2 : conj c ≠ 0 := by simpa using h0
    refine ⟨c' / conj c, ⟨?_, div_mul_cancel₀ _ h2⟩, ?_⟩
    · rw [div_pow, h1', ← map_pow, h1]; simp only [map_div₀, map_mul, map_natCast]; field_simp
    · rintro u ⟨-, hu⟩; rw [← hu, mul_div_cancel_right₀ _ h2]
  · rintro u rfl; rw [map_mul, hω1]; ring

/-- Blocks 1 and 4, and `dense_crit`, for the actual maps: the critical points are numbered as `z_j`, `z_{j+1} = ω z_j`; `τ q` is the start of `q`, with the sign first. -/
theorem starts [NeZero (n + m)] {k} (hk : IsKappa lam n m k) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (h : n ≠ m ∨ k ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    ∃ (τ : (Julia lam n m ≃ₜ Julia lam n m) → Aut (n + m)) (c : ZMod (n + m) → Julia lam n m) (z : ZMod (n + m) → ℂ), (∀ j, (c j : Sph) = z j) ∧
      (∀ j, z j ∈ Crit lam n m) ∧ (∀ j, z (j + 1) = omega (n + m) * z j) ∧ Injective c ∧
      (∀ q, q (c 0) = c (τ q).2 ∧ q (c 1) = c ((τ q).2 + sg (n + m) (τ q).1)) ∧ (∀ q q' : Julia lam n m ≃ₜ Julia lam n m, q (c 0) = q' (c 0) → q (c 1) = q' (c 1) → q = q') ∧
      ∀ q, (τ q).1 = false → n = m ∨ k = ((1 / 2 : ℝ) : UnitAddCircle) := by
  obtain ⟨I, P, hIk⟩ := hk.model hS hlam hn hm hG
  have H := I.plane hlam hn hm P
  have : PreconnectedSpace (Julia lam n m) := isPreconnected_iff_preconnectedSpace.1 P.conn
  have hd := dense_model I hlam hn hm H.hg
  set A := I.toAngleData hlam hn hm with hA
  have hhalf : Blocks.kappa A = 1 / 2 → k = ((1 / 2 : ℝ) : UnitAddCircle) := by
    intro h2
    rw [← hIk, coe_eq_iff]
    exact ⟨⌊A.kap⌋, by have := Int.floor_add_fract A.kap; unfold Blocks.kappa at h2; linarith⟩
  obtain ⟨σ, ch, T⟩ := exists_tree (S := A.toSystem) (S' := A.toSystem) H H
  obtain ⟨b1, b2⟩ := corollary_7_6_block4 T hd (h.imp_right fun h1 h2 => h1 (hhalf h2))
  have hst := fun q => start_self T q
  refine ⟨fun q => ((σ q).1, cor (σ q) 0), A.toSystem.c, fun j => I.γ (I.θ₀ + ang (n + m) j), fun j => rfl, fun j => (I.crit_eq hn).2 ⟨j, rfl⟩, fun j => ?_,
    A.toSystem.c_inj, hst, fun q q' h0 h1 => b1 q q' _ _ (hst q) ⟨h0 ▸ (hst q).1, h1 ▸ (hst q).2⟩, fun q hq => ?_⟩
  · rw [← I.rays.rot_γ, add_assoc]; change I.γ (_ + ang (n + m) (j + 1)) = _; congr 2
    rw [ang_add]; congr 1
    have h1 := ang_intCast (n + m) 1
    rw [Int.cast_one] at h1; rw [h1]; push_cast; rfl
  · have h1 := hst q
    change (σ q).1 = false at hq
    rw [hq] at h1
    exact (b2 q _ h1).imp_right hhalf

/-- **Corollary 7.6, Block 4 for the actual maps**: let `n ≠ m` or `κ ≠ 1/2`. For every `c ∈ Crit`, a homeomorphism of `J` is determined by its values at `c` and `ωc`. It maps `c`, `ωc` to
`c'`, `ωc'` or to `c'`, `ω⁻¹c'` with some `c' ∈ Crit`, and the second case needs `n = m` or `κ = 1/2`. -/
theorem corollary_7_6_block4_map {k} (hk : IsKappa lam n m k) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (h : n ≠ m ∨ k ≠ ((1 / 2 : ℝ) : UnitAddCircle))
    (x y : Julia lam n m) (c : ℂ) (hc : c ∈ Crit lam n m) (hx : (x : Sph) = c) (hy : (y : Sph) = ((omega (n + m) * c : ℂ) : Sph)) :
    (∀ q q' : Julia lam n m ≃ₜ Julia lam n m, q x = q' x → q y = q' y → q = q') ∧
    ∀ q : Julia lam n m ≃ₜ Julia lam n m, ∃ c' ∈ Crit lam n m, (q x : Sph) = c' ∧ ((q y : Sph) = ((omega (n + m) * c' : ℂ) : Sph) ∨
      (n = m ∨ k = ((1 / 2 : ℝ) : UnitAddCircle)) ∧ (q y : Sph) = (((omega (n + m))⁻¹ * c' : ℂ) : Sph)) := by
  have : NeZero (n + m) := ⟨by omega⟩
  have hω0 : omega (n + m) ≠ 0 := by unfold omega; exact exp_ne_zero _
  obtain ⟨τ, d, z, hcz, hz, hω, -, hτ, huniq, hneg⟩ := starts hk hS hlam hn hm hG h
  obtain ⟨u, ⟨hu, huc⟩, -⟩ := ((corollary_7_6_block5 hlam hn hm).2 _ (hz 0) c hc).1
  have huc' := ((corollary_7_6_block5 hlam hn hm).2 _ (hz 0) c hc).2 u huc
  obtain ⟨ρ, hρ⟩ := (corollary_7_6_block5 (lam := lam) hlam hn hm).1 u hu
  have r0 : ρ (d 0) = x := Subtype.ext (by rw [hρ, hcz, rot_coe, huc, hx])
  have r1 : ρ (d 1) = y := Subtype.ext (by rw [hρ, hcz, rot_coe, ← zero_add (1 : ZMod (n + m)), hω, huc', hy])
  refine ⟨fun q q' h0 h1 => ?_, fun q => ?_⟩
  · have := huniq (ρ.trans q) (ρ.trans q') (by simp only [Homeomorph.trans_apply, r0, h0]) (by simp only [Homeomorph.trans_apply, r1, h1])
    refine Homeomorph.ext fun t => ?_
    have h2 := DFunLike.congr_fun this (ρ.symm t)
    simpa using h2
  · obtain ⟨a0, a1⟩ := hτ (ρ.trans q)
    rw [Homeomorph.trans_apply, r0] at a0
    rw [Homeomorph.trans_apply, r1] at a1
    refine ⟨_, hz _, by rw [a0, hcz], ?_⟩
    cases hs : (τ (ρ.trans q)).1
    · refine Or.inr ⟨hneg _ hs, ?_⟩
      have h1 := hω ((τ (ρ.trans q)).2 - 1)
      rw [sub_add_cancel] at h1
      rw [a1, hcz, hs, sg, if_neg (by decide), ← sub_eq_add_neg, h1, inv_mul_cancel_left₀ hω0]
    · left; rw [a1, hcz, hs, sg, if_pos rfl, hω]

/-- The list of all homeomorphisms, in the way of the text: a homeomorphism `q` maps some `c` to `c'` and `ωc` to `ω^{±1}c'`; one of Blocks 5 and 6 gives a listed map with the same two values, and by
Block 4 it is `q`. -/
theorem all_route {k} (hk : IsKappa lam n m k) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (h : n ≠ m ∨ k ≠ ((1 / 2 : ℝ) : UnitAddCircle))
    (hc : k = ((1 / 2 : ℝ) : UnitAddCircle) → conj lam ^ (n - 1) = lam ^ (n - 1)) (q : Julia lam n m ≃ₜ Julia lam n m) :
    (∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u x) ∨
    (n = m ∧ ∀ a : ℂ, a ^ n = lam → ∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u (rot a (rcp x))) ∨
    (k = ((1 / 2 : ℝ) : UnitAddCircle) ∧ ∃ (u : ℂ) (hu : ‖u‖ = 1), u ^ (n + m) * conj lam = lam ∧ ∀ x, (q x : Sph) = refl u hu x) := by
  have : NeZero (n + m) := ⟨by omega⟩
  have hω0 : omega (n + m) ≠ 0 := by unfold omega; exact exp_ne_zero _
  obtain ⟨-, -, z, -, hz, hω, -⟩ := starts hk hS hlam hn hm hG h
  have hcr := hz 0
  have hcr' : omega (n + m) * z 0 ∈ Crit lam n m := by rw [← hω]; exact hz _
  set c := z 0
  let x : Julia lam n m := ⟨(c : Sph), frontier_Bas_subset hlam hn hm (hG c hcr)⟩
  let y : Julia lam n m := ⟨((omega (n + m) * c : ℂ) : Sph), frontier_Bas_subset hlam hn hm (hG _ hcr')⟩
  have hc0 := (crit_facts hlam hn hm hcr).1
  obtain ⟨huniq, hval⟩ := corollary_7_6_block4_map hk hS hlam hn hm hG h x y c hcr rfl rfl
  obtain ⟨c', hc', e0, e1 | ⟨hcase, e1⟩⟩ := hval q
  · obtain ⟨u, ⟨hu, huc⟩, -⟩ := ((corollary_7_6_block5 hlam hn hm).2 c hcr c' hc').1
    obtain ⟨ρ, hρ⟩ := (corollary_7_6_block5 (lam := lam) hlam hn hm).1 u hu
    have : q = ρ := huniq q ρ (Subtype.ext (by rw [e0, hρ]; change _ = rot u (c : Sph); rw [rot_coe, huc]))
      (Subtype.ext (by rw [e1, hρ]; change _ = rot u ((omega (n + m) * c : ℂ) : Sph); rw [rot_coe, ((corollary_7_6_block5 hlam hn hm).2 c hcr c' hc').2 u huc]))
    exact Or.inl ⟨u, hu, fun t => by rw [this, hρ]⟩
  · rcases hcase with hnm | hk2
    · subst hnm
      refine Or.inr (Or.inl ⟨rfl, fun a ha => ?_⟩)
      obtain ⟨-, B1, B2⟩ := corollary_7_6_block5_involution hlam hn ha
      obtain ⟨⟨u, ⟨hu, huc⟩, -⟩, B4⟩ := B2 c hcr c' hc'
      obtain ⟨ρ, hρ⟩ := B1 u hu
      have : q = ρ := huniq q ρ
        (Subtype.ext (by rw [e0, hρ]; change _ = rot u (rot a (rcp (c : Sph))); rw [rcp_coe hc0, rot_coe, rot_coe, ← div_eq_mul_inv, huc]))
        (Subtype.ext (by
          rw [e1, hρ]; change _ = rot u (rot a (rcp ((omega (n + n) * c : ℂ) : Sph)))
          rw [rcp_coe (mul_ne_zero hω0 hc0), rot_coe, rot_coe, ← div_eq_mul_inv, B4 u huc]))
      exact ⟨u, hu, fun t => by rw [this, hρ]⟩
    · obtain ⟨B1, B2⟩ := corollary_7_6_block6 (m := m) hlam hn hm (hc hk2)
      obtain ⟨⟨u, ⟨hu, huc⟩, -⟩, B4⟩ := B2 c hcr c' hc'
      obtain ⟨hu1, ρ, hρ⟩ := B1 u hu
      have : q = ρ := huniq q ρ (Subtype.ext (by rw [e0, hρ]; change _ = refl u hu1 (c : Sph); rw [refl_coe, huc]))
        (Subtype.ext (by rw [e1, hρ]; change _ = refl u hu1 ((omega (n + m) * c : ℂ) : Sph); rw [refl_coe, B4 u huc]))
      exact Or.inr (Or.inr ⟨hk2, u, hu1, hu, fun t => by rw [this, hρ]⟩)

/-- The number of homeomorphisms: every start `(e, 1)` occurs, and either every start `(e, -1)` occurs or none. -/
theorem all_count {k} (hk : IsKappa lam n m k) (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m)) (h : n ≠ m ∨ k ≠ ((1 / 2 : ℝ) : UnitAddCircle))
    (hc : k = ((1 / 2 : ℝ) : UnitAddCircle) → conj lam ^ (n - 1) = lam ^ (n - 1)) :
    (n = m ∨ k = ((1 / 2 : ℝ) : UnitAddCircle) → Nat.card (Julia lam n m ≃ₜ Julia lam n m) = 2 * (n + m)) ∧
    (¬(n = m ∨ k = ((1 / 2 : ℝ) : UnitAddCircle)) → Nat.card (Julia lam n m ≃ₜ Julia lam n m) = n + m) := by
  have : NeZero (n + m) := ⟨by omega⟩
  have hω0 : omega (n + m) ≠ 0 := by unfold omega; exact exp_ne_zero _
  obtain ⟨τ, c, z, hcz, hz, hω, hcinj, hτ, huniq, hneg⟩ := starts hk hS hlam hn hm hG h
  have hinj : Injective τ := fun q q' h => huniq q q' (by rw [(hτ q).1, (hτ q').1, h]) (by rw [(hτ q).2, (hτ q').2, h])
  have z1 : z 1 = omega (n + m) * z 0 := by rw [← hω, zero_add]
  have zm : ∀ e, (omega (n + m))⁻¹ * z e = z (e - 1) := fun e => by
    have h1 := hω (e - 1); rw [sub_add_cancel] at h1; rw [h1, inv_mul_cancel_left₀ hω0]
  have hz0 : ∀ j, z j ≠ 0 := fun j => (crit_facts hlam hn hm (hz j)).1
  have hpos : ∀ e, ∃ q, τ q = (true, e) := fun e => by
    obtain ⟨u, ⟨hu, huc⟩, -⟩ := ((corollary_7_6_block5 hlam hn hm).2 _ (hz 0) _ (hz e)).1
    obtain ⟨q, hq⟩ := (corollary_7_6_block5 (lam := lam) hlam hn hm).1 u hu
    refine ⟨q, tau_of hn hm hcz hcinj hτ (by rw [hq, hcz, rot_coe, huc]) ?_⟩
    rw [hq, hcz, rot_coe, z1, ((corollary_7_6_block5 hlam hn hm).2 _ (hz 0) _ (hz e)).2 u huc, sg, if_pos rfl, hω]
  refine ⟨fun hcase => (card_of_signs τ hinj hpos).1 fun e => ?_, fun hcase => (card_of_signs τ hinj hpos).2 fun q => ?_⟩
  · rcases hcase with hnm | hk2
    · subst hnm
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq lam (show 0 < n by omega)
      obtain ⟨-, B1, B2⟩ := corollary_7_6_block5_involution hlam hn ha
      obtain ⟨⟨u, ⟨hu, huc⟩, -⟩, B4⟩ := B2 _ (hz 0) _ (hz e)
      obtain ⟨q, hq⟩ := B1 u hu
      refine ⟨q, tau_of hn hm hcz hcinj hτ (by rw [hq, hcz, rcp_coe (hz0 0), rot_coe, rot_coe, ← div_eq_mul_inv, huc]) ?_⟩
      rw [hq, hcz, rcp_coe (hz0 1), rot_coe, rot_coe, ← div_eq_mul_inv, z1, B4 u huc, sg, if_neg (by decide), ← sub_eq_add_neg, zm]
    · obtain ⟨B1, B2⟩ := corollary_7_6_block6 (m := m) hlam hn hm (hc hk2)
      obtain ⟨⟨u, ⟨hu, huc⟩, -⟩, B4⟩ := B2 _ (hz 0) _ (hz e)
      obtain ⟨hu1, q, hq⟩ := B1 u hu
      refine ⟨q, tau_of hn hm hcz hcinj hτ (by rw [hq, hcz, refl_coe, huc]) ?_⟩
      rw [hq, hcz, refl_coe, z1, B4 u huc, sg, if_neg (by decide), ← sub_eq_add_neg, zm]
  · by_contra hs
    exact hcase (hneg q (by simpa using hs))

/-- **All homeomorphisms** (Corollary 7.6), `κ ≠ 1/2`: rotations, and for `n = m` also the maps `z ↦ u H(z)`; their number. -/
theorem all_generic (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hG : HypG lam n m) {k} (hk : IsKappa lam n m k)
    (hk2 : k ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    (∀ q : Julia lam n m ≃ₜ Julia lam n m, (∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u x) ∨
      (n = m ∧ ∀ a : ℂ, a ^ n = lam → ∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u (rot a (rcp x)))) ∧
    Nat.card (Julia lam n m ≃ₜ Julia lam n m) = if n = m then 2 * (n + m) else n + m :=
  ⟨fun q => (all_route hk hS hlam hn hm hG.crit (Or.inr hk2) (fun e => absurd e hk2) q).imp_right (Or.resolve_right · fun e => hk2 e.1),
    by
      have hc := all_count hk hS hlam hn hm hG.crit (Or.inr hk2) (fun e => absurd e hk2)
      split_ifs with hnm
      · exact hc.1 (Or.inl hnm)
      · exact hc.2 (not_or.2 ⟨hnm, hk2⟩)⟩

/-- **All homeomorphisms** (Corollary 7.6), `κ = 1/2` and `n ≠ m`: rotations and reflections; their number. -/
theorem all_half (hT : ThurstonMS) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hB : Boettcher) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hG : HypG lam n m) (hk : IsKappa lam n m ((1 / 2 : ℝ) : UnitAddCircle)) (hnm : n ≠ m) :
    (∀ q : Julia lam n m ≃ₜ Julia lam n m, (∃ u : ℂ, u ^ (n + m) = 1 ∧ ∀ x, (q x : Sph) = rot u x) ∨
      ∃ (u : ℂ) (hu : ‖u‖ = 1), u ^ (n + m) * conj lam = lam ∧ ∀ x, (q x : Sph) = refl u hu x) ∧
    Nat.card (Julia lam n m ≃ₜ Julia lam n m) = 2 * (n + m) :=
  ⟨fun q => (all_route hk hS hlam hn hm hG.crit (Or.inl hnm) (fun _ => (kappa_half hT hS hM hNI hB hlam hn hm hG.crit hk).2) q).imp_right
      fun e => (e.resolve_left fun e => hnm e.1).2,
    (all_count hk hS hlam hn hm hG.crit (Or.inl hnm) fun _ => (kappa_half hT hS hM hNI hB hlam hn hm hG.crit hk).2).1 (Or.inr rfl)⟩

end maps

end Gasket.BlocksHomeo
