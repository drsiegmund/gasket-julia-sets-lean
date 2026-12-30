import Gasket.NGasket
import Gasket.Classification

/-!
# Proposition 8.12 for the maps `R_{λ,n,m}`, and the angles in Proposition 8.5(a)
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

variable {lam : ℂ} {n m : ℕ}

/-- the coordinate can be turned by an angle which is fixed by multiplication by `n` -/
theorem DiscCoord.turn {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) {t : UnitAddCircle} (ht : n • t = t) :
    DiscCoord lam n m (fun z => Φ (ee (-t) * z)) := by
  have hu := ee_norm (-t)
  have hu0 := ee_ne (-t)
  have hun : ee (-t) ^ n = ee (-t) := by rw [← ee_nsmul, smul_neg, ht]
  have key : ∀ r : ℝ, ∀ z : ℂ, ‖z‖ = r ↔ ‖ee (-t) * z‖ = r := fun r z => by rw [norm_mul, hu, one_mul]
  have hinv : ∀ z : ℂ, ee (-t) * ((ee (-t))⁻¹ * z) = z := fun z => mul_inv_cancel_left₀ hu0 z
  have hni : ∀ z : ℂ, ‖(ee (-t))⁻¹ * z‖ = ‖z‖ := fun z => by rw [norm_mul, norm_inv, hu, inv_one, one_mul]
  refine ⟨D.cont.comp (continuous_const.mul continuous_id).continuousOn fun z hz => ?_, fun z hz w hw h => ?_, ?_, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [mem_cb] at hz ⊢; rwa [norm_mul, hu, one_mul]
  · refine mul_left_cancel₀ hu0 (D.inj ?_ ?_ h)
    · rw [mem_b] at hz ⊢; rwa [norm_mul, hu, one_mul]
    · rw [mem_b] at hw ⊢; rwa [norm_mul, hu, one_mul]
  · rw [mul_zero, D.zero]
  · rw [← D.img]; ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, by rw [mem_b] at hz ⊢; rwa [norm_mul, hu, one_mul], rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨(ee (-t))⁻¹ * z, by rw [mem_b] at hz ⊢; rwa [hni], congrArg Φ (hinv z)⟩
  · rw [← D.bdry]; ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, by rw [mem_s] at hz ⊢; rwa [norm_mul, hu, one_mul], rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨(ee (-t))⁻¹ * z, by rw [mem_s] at hz ⊢; rwa [hni], congrArg Φ (hinv z)⟩
  · rw [D.conj _ (by rw [mem_cb] at hz ⊢; rwa [norm_mul, hu, one_mul]), mul_pow, hun]
  · rw [mul_left_comm, D.rot _ (by rw [mem_cb] at hz ⊢; rwa [norm_mul, hu, one_mul])]

theorem gam_turn (Φ : ℂ → Sph) (t θ : UnitAddCircle) : gam (fun z => Φ (ee (-t) * z)) θ = gam Φ (θ + t) := by
  have : ee (-(θ + t)) = ee (-t) * ee (-θ) := by rw [neg_add_rev, ee_add]
  simp only [gam, this]

theorem twist_shift {N : ℕ} (n : ℕ) (α c : ZMod N) (s : ℕ → ZMod N) :
    twist (phiN n α) (c - α) (fun k => s k + α) = twist (phiN n 0) c s := by
  funext k
  induction k generalizing c s with
  | zero => change s 0 + α + (c - α) = s 0 + c; ring
  | succ k ih =>
    change twist (phiN n α) (c - α + phiN n α (s 0 + α)) (fun k => sh s k + α) k = twist (phiN n 0) (c + phiN n 0 (s 0)) (sh s) k
    rw [← ih]; congr 1; simp only [phiN]; ring

/-- If `γ(0) ∈ J_α`, then the critical angle in `(0, 1/N)` belongs to `c_{α+1}`. -/
theorem AngleData.crit_next {J : Type*} {N : ℕ} [NeZero N] (A : AngleData J N n m) (hNr : (0 : ℝ) < N) {α : ZMod N} (hα : A.γ 0 ∈ range (A.g α)) {θ₀ : ℝ}
    (h0 : θ₀ ∈ Ioo (0 : ℝ) (1 / N)) {j : ZMod N} (h1 : (θ₀ : UnitAddCircle) = A.θ₀ + ang N j) : A.c (α + 1) = A.γ (θ₀ : UnitAddCircle) := by
  obtain ⟨s, hs, z, hz⟩ := A.of_mem_piece (x := 0) (by exact_mod_cast hα)
  have h2 : (θ₀ : UnitAddCircle) = ((A.th j : ℝ) : UnitAddCircle) := by rw [A.th_coe]; exact h1
  obtain ⟨z', hz'⟩ := coe_eq_iff.1 h2
  have e1 : A.th j = A.θ₀ + (j.val : ℝ) / (N : ℕ) := rfl
  have e2 : A.th α = A.θ₀ + (α.val : ℝ) / (N : ℕ) := rfl
  have hk : (((j.val : ℤ) - α.val - 1 + (z' - z) * (N : ℕ) : ℤ) : ℝ) = (N : ℕ) * (θ₀ - (1 / (N : ℕ) - s)) := by
    rw [hz', e1]; rw [e2] at hz; push_cast at hz ⊢
    have hNr' : (N : ℝ) ≠ 0 := by exact hNr.ne'
    field_simp at hz ⊢; linear_combination hz
  have b1 : (((j.val : ℤ) - α.val - 1 + (z' - z) * (N : ℕ) : ℤ) : ℝ) < 1 := by
    rw [hk]
    calc _ < ((N : ℕ) : ℝ) * (1 / (N : ℕ)) := by apply mul_lt_mul_of_pos_left _ hNr; linarith [h0.2, hs.2]
      _ = 1 := mul_one_div_cancel hNr.ne'
  have b2 : -1 < (((j.val : ℤ) - α.val - 1 + (z' - z) * (N : ℕ) : ℤ) : ℝ) := by
    rw [hk]
    calc (-1 : ℝ) = ((N : ℕ) : ℝ) * (-(1 / (N : ℕ))) := by rw [mul_neg, mul_one_div_cancel hNr.ne']
      _ < _ := by apply mul_lt_mul_of_pos_left _ hNr; linarith [h0.1, hs.1]
  have b1' : (j.val : ℤ) - α.val - 1 + (z' - z) * (N : ℕ) < 1 := by exact_mod_cast b1
  have b2' : -1 < (j.val : ℤ) - α.val - 1 + (z' - z) * (N : ℕ) := by exact_mod_cast b2
  have b3 : (j.val : ℤ) - α.val - 1 + (z' - z) * (N : ℕ) = 0 := by omega
  have b4 : j = α + 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod N)) b3
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one, Int.cast_zero] at this
    linear_combination this
  rw [← b4]; change A.γ (A.θ₀ + ang N j) = _; rw [h1]

/-- **Proposition 8.12 and Theorem 8.7(b)** for an MS map: let `θ₀ ∈ (0, 1/N)` be a critical angle with `n θ₀ = a/N`. Then `J` is homeomorphic to every
space `Y` with the addresses of an `(m, n-a, a)`-gasket. Here `π₀` codes `J` by sequences, such that `R` is the shift, and `ω^l γ(0)` is mapped to the point with
the constant address `l`. The points with a code beginning with `l` form the piece `J_{l-1}` of the sectors which belong to the critical angles `θ_j = θ₀ + j/N`. -/
theorem vertex_MS [NeZero (n + m)] (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) {θ₀ : ℝ} (h0 : θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ))) (hc : gam Φ θ₀ ∈ Crit lam n m) {a : ℕ}
    (ha : (n : ℝ) * θ₀ = a / (n + m : ℕ)) {Y : Type*} [TopologicalSpace Y] [T2Space Y] {π' : (ℕ → ZMod (n + m)) → Y}
    (h' : Glued (tailA (a : ZMod (n + m))) (tailB ((n : ZMod (n + m)) - a)) π') :
    ∃ (f : Julia lam n m ≃ₜ Y) (π₀ : (ℕ → ZMod (n + m)) → Julia lam n m), Surjective π₀ ∧
      (∀ s, (π₀ (sh s) : Sph) = Rhat lam n m (π₀ s)) ∧ (∀ s, f (π₀ s) = π' (twist (phiN n 0) 0 s)) ∧
      (∀ (l : ZMod (n + m)) (x : Julia lam n m), (x : Sph) = gam Φ (ang (n + m) l) → f x = π' fun _ => l) ∧
      (∀ (l : ZMod (n + m)) (x : Julia lam n m), (x : Sph) = gam Φ (θ₀ + ang (n + m) l) → f x = π' (scons l fun _ => l + a)) ∧
      ∃ I : Input lam n m, I.γ = gam Φ ∧ I.θ₀ = θ₀ ∧ ∀ (l : ZMod (n + m)) (x : Julia lam n m), (∃ s, s 0 = l ∧ π₀ s = x) ↔ (x : Sph) ∈ I.g (l - 1) '' Julia lam n m := by
  have hN : n + m ≠ 0 := by omega
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨b, T⟩ := D.sectors_at hS hlam hn hm h.crit hc
  set I := T.input D hlam hn hm hS h.crit with hI
  have P := T.planeInput D hlam hn hm hS h.crit
  have Z := T.shrink D hlam hn hm hS h.crit hM hNI h.fin
  set A := I.toAngleData hlam hn hm with hA
  have hγ : ∀ θ, ((A.γ θ : Julia lam n m) : Sph) = gam Φ θ := fun θ => rfl
  have H := I.plane hlam hn hm P
  have hs : Shrinks A.toSystem := ⟨H.hg, H.hR, Z⟩
  obtain ⟨α, hα⟩ : ∃ α, A.γ 0 ∈ range (A.g α) := by obtain ⟨j, hj⟩ := A.cover (A.γ 0); exact ⟨j, _, hj⟩
  -- the critical angle in `(0, 1/N)` belongs to `c_{α+1}`
  have hcrit : A.c (α + 1) = A.γ (θ₀ : UnitAddCircle) := by
    obtain ⟨j, hj⟩ := (D.crit_iff hlam hn hm T.crit₀ _).1 hc
    exact A.crit_next hNr hα h0 (j := j) (D.gam_inj hlam hn hm hS hj)
  have hk : A.R (A.c (α + 1)) = A.γ (0 + ang (n + m) (a : ZMod (n + m))) := by
    rw [hcrit, A.R_γ, zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, ha]
    have := ang_intCast (n + m) a
    rw [Int.cast_natCast] at this; rw [this]; rfl
  obtain ⟨f, f1, f2, f3⟩ := A.vertex_values hs (smul_zero n) hα hk h'
  have hα1 : α = -1 := by
    have h1 : A.c (α + 1) = A.c 0 := by
      rw [hcrit]; change _ = A.γ ((θ₀ : UnitAddCircle) + ang (n + m) 0); simp [ang]
    have := A.toSystem.c_inj h1
    linear_combination this
  refine ⟨f, fun s => pi hs (fun k => s k + α), fun x => ?_, fun s => ?_, fun s => ?_, fun l x hx => ?_, fun l x hx => ?_, I, rfl, rfl, fun l x => ?_⟩
  · obtain ⟨s, hs'⟩ := pi_surjective hs x
    exact ⟨fun k => s k - α, by simp only [sub_add_cancel]; exact hs'⟩
  · exact (congrArg Subtype.val (R_pi hs fun k => s k + α)).symm
  · rw [f1, ← twist_shift n α 0 s, zero_sub]
  · have : x = A.γ (0 + ang (n + m) l) := Subtype.ext (by rw [hx, hγ, zero_add])
    rw [this, f2]
  · have hx' : x = A.c (α + l + 1) := by
      apply Subtype.ext
      have e : (A.θ₀ : UnitAddCircle) + ang (n + m) (α + 1) = θ₀ := A.γ_inj hcrit
      have e2 : A.c (α + l + 1) = A.γ (θ₀ + ang (n + m) l) := by
        change A.γ (A.θ₀ + ang (n + m) (α + l + 1)) = _
        rw [← e, add_assoc (A.θ₀ : UnitAddCircle), ← ang_add]; congr 3; ring
      rw [hx, e2, hγ]
    have h5 : A.R x = A.γ (0 + ang (n + m) ((a : ZMod (n + m)) + (n : ZMod (n + m)) * l)) := by
      have e : (A.θ₀ : UnitAddCircle) + ang (n + m) (α + l + 1) = A.θ₀ + ang (n + m) (α + 1) + ang (n + m) l := by
        rw [add_assoc (A.θ₀ : UnitAddCircle), ← ang_add]; congr 2; ring
      have e3 : n • ((A.θ₀ : UnitAddCircle) + ang (n + m) (α + 1)) = 0 + ang (n + m) (a : ZMod (n + m)) := A.γ_inj (by rw [← A.R_γ]; exact hk)
      rw [hx']; change A.R (A.γ (A.θ₀ + ang (n + m) (α + l + 1))) = _
      rw [e, A.R_γ, nsmul_add, AngleData.nsmul_ang, e3, ang_add, add_assoc]
    have h6 : A.toSystem.IsAddr (scons (α + l) fun k => α + (n : ZMod (n + m)) ^ k * ((a : ZMod (n + m)) + (n : ZMod (n + m)) * l)) x := by
      refine isAddr_iff.2 ⟨?_, ?_⟩
      · rw [hx']; exact c_mem_left (S := A.toSystem) (α + l)
      · change A.toSystem.IsAddr _ (A.R x); rw [h5]; exact A.addr_fixed (smul_zero n) hα _
    rw [f3 _ _ h6]; refine congrArg π' ?_
    refine eq_scons.2 ⟨?_, ?_⟩
    · rw [twist_zero]; simp only [scons]; ring
    · rw [sh_twist]; funext k
      change twist _ _ (fun k => α + (n : ZMod (n + m)) ^ k * ((a : ZMod (n + m)) + (n : ZMod (n + m)) * l)) k = _
      rw [twist_geo]; simp only [phiN, scons]; ring
  · constructor
    · rintro ⟨s, rfl, rfl⟩
      change ((pi hs (fun k => s k + α) : Julia lam n m) : Sph) ∈ _
      rw [pi_scons]
      refine ⟨_, (pi hs (sh fun k => s k + α)).2, ?_⟩
      have e : s 0 + α = s 0 - 1 := by rw [hα1]; ring
      change I.g (s 0 - 1) _ = I.g (s 0 + α) _
      rw [e]
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨t, ht⟩ := pi_surjective hs ⟨y, hy⟩
      refine ⟨fun k => scons (l - 1) t k - α, by simp only [scons]; rw [hα1]; ring, Subtype.ext ?_⟩
      simp only [sub_add_cancel]
      change ((pi hs (scons (l - 1) t) : Julia lam n m) : Sph) = x
      rw [pi_scons, ← hyx]
      change I.g (l - 1) ((pi hs t : Julia lam n m) : Sph) = _
      rw [ht]

/-- **Proposition 8.12**: `J(R)` is homeomorphic to the `(m, n-a, a)`-gasket. -/
theorem prop_8_12 [NeZero (n + m)] (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) {θ₀ : ℝ} (h0 : θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ))) (hc : gam Φ θ₀ ∈ Crit lam n m) {a : ℕ}
    (ha : (n : ℝ) * θ₀ = a / (n + m : ℕ)) {F : Type*} [MetricSpace F] [CompactSpace F] {ψ : ZMod (n + m) → F → F} {y : ZMod (n + m) → F}
    (hF : IsNGasket ((n : ZMod (n + m)) - (a : ZMod (n + m))) (a : ZMod (n + m)) ψ y) : (0 < a ∧ a < n) ∧ Nonempty (Julia lam n m ≃ₜ F) := by
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : (a : ℝ) = n * θ₀ * (n + m : ℕ) := by rw [ha]; field_simp
  have h2 : θ₀ * (n + m : ℕ) < 1 := by have := h0.2; rwa [lt_div_iff₀ hNr] at this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (0 : ℝ) < a := by rw [e]; exact mul_pos (mul_pos hn0 h0.1) hNr
    exact_mod_cast this
  · have : (a : ℝ) < n := by rw [e, mul_assoc]; nlinarith
    exact_mod_cast this
  · obtain ⟨π', -, h'⟩ := hF.glued
    obtain ⟨f, -⟩ := vertex_MS hS hM hNI hlam hn hm h D h0 hc ha h'
    exact ⟨f⟩

/-- a critical angle in `(0, 1/N)`, if `γ(0)` is not critical -/
theorem exists_angle [NeZero (n + m)] (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (hG : ∀ c ∈ Crit lam n m, (c : Sph) ∈ frontier (Bas lam n m))
    {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) : ∃ θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ)), gam Φ θ₀ ∈ Crit lam n m := by
  have hN : n + m ≠ 0 := by omega
  have hNr : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨c, hc⟩ : ∃ c, c ∈ Crit lam n m := IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hN)
  obtain ⟨t, ht⟩ : ∃ t, gam Φ t = c := by
    have h1 := hG c hc
    rw [← D.range_gam hlam hn hm] at h1; obtain ⟨t, ht⟩ := h1; exact ⟨t, coe_injective ht⟩
  induction t using QuotientAddGroup.induction_on with
  | H t =>
    have ht : gam Φ (t : UnitAddCircle) = c := ht
    set z := ⌊t * (n + m : ℕ)⌋ with hz
    have h1 : ((t - z / (n + m : ℕ) : ℝ) : UnitAddCircle) = t + ang (n + m) ((-z : ℤ) : ZMod (n + m)) := by
      rw [ang_intCast, ← AddCircle.coe_add]; congr 1; push_cast; ring
    have h2 : gam Φ ((t - z / (n + m : ℕ) : ℝ) : UnitAddCircle) ∈ Crit lam n m := by
      rw [h1]; exact (D.crit_iff hlam hn hm (ht ▸ hc) _).2 ⟨_, rfl⟩
    have h3 : 0 ≤ t - z / (n + m : ℕ) := by rw [sub_nonneg, div_le_iff₀ hNr]; exact Int.floor_le _
    have h4 : t - z / (n + m : ℕ) < 1 / (n + m : ℕ) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hNr]; linarith [Int.lt_floor_add_one (t * (n + m : ℕ))]
    refine ⟨_, ⟨lt_of_le_of_ne h3 fun e => ?_, h4⟩, h2⟩
    rw [← e, AddCircle.coe_zero] at h2
    refine lemma_2_8 hlam (by omega) hm (fun c hc => frontier_Bas_subset hlam hn hm (hG c hc)) h2 h2 (k := 1) le_rfl ?_
    rw [iterate_one, Rhat_coe (D.gam_ne hlam hn hm _), D.R_gam hlam hn hm, smul_zero]

end Gasket
