import Gasket.Unconditional

/-!
# Example 6.6, the flip of one piece

`Gasket/BlocksFlip.lean` contains the blocks of the proof and the last statement of the example (uncountably many homeomorphisms which do not extend).
Here the statement on the flip of a single piece `J_j` is put together: `ι(z) = a/z̄` maps every piece onto itself, `ι` on `J_j` and the identity on the other
pieces is a homeomorphism of `J`, it maps `β` onto a curve which is not the boundary of a Fatou component, and it does not extend to the sphere.
-/

namespace Gasket

open Function Set Topology Filter GasketSystem Complex
open OnePoint hiding some
open scoped ComplexConjugate

/-- **Example 6.6**, the flip of one piece. `J_j` is the range of `g_j`, and `bd none` is `β`; the sets `bd E` are the boundaries of the Fatou components. -/
theorem example_6_6_piece {n : ℕ} {a : ℝ} {lam : ℂ} (hL : lam = lamA a n) (hn : 2 ≤ n) (he : Even n) (ha : 0 < a) (h : IsMS lam n n) [NeZero (n + n)] :
    ∃ (hlam : lam ≠ 0) (I : Input lam n n) (d : Comp (n + n) → Set Sph) (_ : Model hlam hn (by omega) I d) (ι : Julia lam n n → Julia lam n n),
      (∀ x : Julia lam n n, ((ι x : Julia lam n n) : Sph) = inversion a ha x) ∧
      ∀ j, ι '' range ((I.sys hlam hn (by omega)).g j) = range ((I.sys hlam hn (by omega)).g j) ∧
        ∃ f : Julia lam n n ≃ₜ Julia lam n n, (∀ x ∈ range ((I.sys hlam hn (by omega)).g j), f x = ι x) ∧
          (∀ i ≠ j, ∀ x ∈ range ((I.sys hlam hn (by omega)).g i), f x = x) ∧
          (¬ ∃ E, f '' (I.sys hlam hn (by omega)).bd none = (I.sys hlam hn (by omega)).bd E) ∧
          ¬ ∃ H : Sph ≃ₜ Sph, ∀ x : Julia lam n n, H (x : Sph) = f x := by
  have hlam : lam ≠ 0 := hL ▸ lamA_ne ha
  have hn1 : 1 ≤ n := by omega
  obtain ⟨I, d, M, Z, hc⟩ := Full.model_MS hlam hn hn1 h
  have C := M.comps
  obtain ⟨l, l', σ, D, h0, ι, hι, hιι, hβτ, hιg⟩ := BlocksFlip.data hL hlam hn he ha I M.plane.cont Z
  set S := I.sys hlam hn hn1 with hS
  have L := M.lemma_6_4
  have hιc : Continuous ι := by
    rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
    exact ((inversion a ha).continuous.comp continuous_subtype_val).congr fun x => (hι x).symm
  have hιR : ∀ x, S.R (ι x) = σ (S.R x) := fun x => Subtype.ext (by
    rw [h0]
    change Rhat lam n n (ι x : Julia lam n n) = refl (-1) norm_neg_one' (Rhat lam n n x)
    have := Rhat_inversion hn he ha (x : Sph)
    rw [← hL] at this
    rw [hι]; exact this)
  have hιfix : ∀ j, ι (S.c j) = S.c j := by
    intro j
    obtain ⟨z, hz, h⟩ := (I.sys_crit hlam hn hn1 _).1 ⟨j, rfl⟩
    apply Subtype.ext
    rw [hι]
    change invFun a ((S.c j : Julia lam n n) : Sph) = _
    rw [h, invFun_coe _ (crit_ne_zero hlam hn1 hn1 hz)]
    exact congrArg _ (iota_crit hn1 ha (by rw [hL] at hz; exact hz))
  have hcrit : ∀ x, ι x ∈ (range S.c)ᶜ ↔ x ∈ (range S.c)ᶜ := by
    have : ∀ x, x ∈ range S.c → ι x ∈ range S.c := by rintro _ ⟨j, rfl⟩; exact ⟨j, (hιfix j).symm⟩
    exact fun x => not_congr ⟨fun h => by have := this _ h; rwa [hιι] at this, this x⟩
  have hXc : ∀ l, S.X l ⊆ (range S.c)ᶜ := fun l => L.cover ▸ subset_iUnion S.X l
  -- `ι` maps the piece `J_j` without its two critical points into itself
  have hX : ∀ j, ∀ x ∈ S.X j, ι x ∈ S.X j := by
    intro j
    have hginj : Injective (S.g j) := fun x y h => by rw [← S.R_g j x, h, S.R_g]
    obtain ⟨y, hy, hyc⟩ := ((D.hinf j).sdiff (((finite_range S.c).preimage hginj.injOn))).nonempty
    have hp : S.g j y ∈ S.X j := by
      have : S.g j y ∈ range (S.g j) := ⟨y, rfl⟩
      rw [L.piece j] at this
      rcases this with h | h | h
      · exact h
      · exact absurd ⟨_, h.symm⟩ hyc
      · exact absurd ⟨_, h.symm⟩ hyc
    have hq : ι (S.g j y) ∈ S.X j := by
      have h1 : ι (S.g j y) ∈ range (S.g j) := by rw [hιg j y (Or.inr hy)]; exact ⟨_, rfl⟩
      have h2 := (hcrit _).2 (hXc j hp)
      rw [L.piece j] at h1
      rcases h1 with h | h | h
      · exact h
      · exact absurd ⟨_, h.symm⟩ h2
      · exact absurd ⟨_, h.symm⟩ h2
    have hpre : IsPreconnected (ι '' S.X j) := by
      rw [← L.comp j _ hp]; exact isPreconnected_connectedComponentIn.image _ hιc.continuousOn
    have hsub := hpre.subset_connectedComponentIn (F := (range S.c)ᶜ) ⟨_, hp, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact (hcrit x).2 (hXc j hx))
    rw [L.comp j _ hq] at hsub
    exact fun x hx => hsub ⟨x, hx, rfl⟩
  have hpc : ∀ j, ∀ x ∈ range (S.g j), ι x ∈ range (S.g j) := by
    intro j x hx
    rw [L.piece j] at hx ⊢
    rcases hx with h | h | h
    · exact Or.inl (hX j x h)
    · rw [h, hιfix]; exact Or.inr (Or.inl rfl)
    · rw [h, hιfix]; exact Or.inr (Or.inr rfl)
  have hιg' : ∀ j y, ι (S.g j y) = S.g j (σ y) := by
    intro j y
    obtain ⟨w, hw⟩ := hpc j _ ⟨y, rfl⟩
    have : w = σ y := by rw [← S.R_g j w, hw, hιR, S.R_g]
    rw [← hw, this]
  refine ⟨hlam, I, d, M, ι, hι, fun j => ⟨subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hpc j x hx) fun x hx => ⟨ι x, hpc j x hx, hιι x⟩, ?_⟩⟩
  have hinv := S.lift_involutive (l := j) D.hσ
  have hcont := S.lift_continuous D.hg D.hR (l := j) D.hσc D.hσv
  let f : Julia lam n n ≃ₜ Julia lam n n := { toEquiv := hinv.toPerm, continuous_toFun := hcont, continuous_invFun := hcont }
  have hβ : ¬ ∃ E, f '' S.bd none = S.bd E := by
    refine BlocksFlip.example_6_6_block8_beta (by omega) D.hσ D.hσv j (fun y hy => ?_) fun i => ?_
    · rw [← hιg', ← hβτ, hιι]; exact hy
    · refine ((D.hinf i).image (f := σ) D.hσ.injective.injOn).mono ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ofPred_eq, ← hιg', hβτ]; exact hy
  refine ⟨f, ?_, fun i hi x hx => S.lift_of_mem_other hi D.hσv hx, hβ, ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [hιg']; exact S.lift_g j σ y
  · rintro ⟨H, hH⟩
    have hJ : H '' Julia lam n n = Julia lam n n := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; rw [hH ⟨y, hy⟩]; exact Subtype.coe_prop _
      · intro hx
        exact ⟨f.symm ⟨x, hx⟩, Subtype.coe_prop _, by rw [hH, f.apply_symm_apply]⟩
    obtain ⟨E', hE'⟩ := C.mem_FC.1 (image_FC H (image_basin hJ hc hc) (C.mem_FC.2 ⟨none, rfl⟩))
    refine hβ ⟨E', Subtype.val_injective.image_injective ?_⟩
    rw [← C.fr, hE', ← H.image_frontier, C.fr, ← image_comp, ← image_comp]
    exact image_congr fun x _ => (hH x).symm

/-- the hypothesis of `example_6_6_piece` holds for the real MS parameter `λ_*` with `a = |λ_*|^{1/n}` -/
theorem lamstar_eq_lamA {n : ℕ} (hn : 2 ≤ n) (he : Even n) : ∃ a : ℝ, 0 < a ∧ (lamstar n n (by omega) (by omega) : ℂ) = lamA a n ∧
    IsMS (lamstar n n (by omega) (by omega) : ℂ) n n := by
  have hneg := lamstar_neg (n := n) (m := n) hn (by omega)
  refine ⟨(-lamstar n n (by omega) (by omega)) ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos (by linarith) _, ?_, isMS_lamstar hn he (by omega)⟩
  rw [lamA, Real.rpow_inv_natCast_pow (by linarith) (by omega)]
  push_cast; ring

end Gasket
