import Gasket.PolyGlue
import Gasket.RealAngles

set_option linter.unusedSectionVars false

/-!
# Theorem 8.7 (a), (b)

`N ≥ 3` is not divisible by `4`, `k = ⌊N/4⌋ + 1`, `n = 2k`, `m = N - n`. `PN N` is the polygasket.
-/

namespace Gasket

open Complex Function Set Filter Topology
open OnePoint hiding some

section Poly
variable {N : ℕ} [NeZero N]

theorem kN_cast : (kN N : ZMod N) = ((N / 4 + 1 : ℕ) : ZMod N) := by
  rw [kN, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]

/-- the polygasket `𝒫_N`, as the set of the points with addresses; by `PN_attractor` it is the attractor of the `f_i` -/
noncomputable abbrev PN (N : ℕ) [NeZero N] : Set ℂ := range (pgt (rP N) : (ℕ → ZMod N) → ℂ)

/-- **Definition of `𝒫_N`**: the unique non-empty compact set with `K = ⋃ f_i(K)`, `f_i(z) = ω^i + r_N (z - ω^i)` -/
theorem PN_attractor (hN : 3 ≤ N) (K : Set ℂ) : (IsCompact K ∧ K.Nonempty ∧ K = ⋃ i : ZMod N, fN (rP N) i '' K) ↔ K = PN N := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact attractor_unique (r0 hN) (r1 hN) h1 h2 h3
  · rintro rfl; exact attractor_exists (r0 hN) (r1 hN)

theorem pt_tailA (hN : 3 ≤ N) (k j : ZMod N) : pgt (rP N) (tailA k j) = vx (j + k) := pt_const (r0 hN) (r1 hN) _
theorem pt_tailB (hN : 3 ≤ N) (k j : ZMod N) : pgt (rP N) (tailB k j) = vx (j + 1 - k) := pt_const (r0 hN) (r1 hN) _
theorem pt_cons (hN : 3 ≤ N) (l : ZMod N) (s : ℕ → ZMod N) : pgt (rP N) (scons l s) = fN (rP N) l (pgt (rP N) s) := pt_scons (r0 hN) (r1 hN) _

theorem fN_mem (hN : 3 ≤ N) (i : ZMod N) {z : ℂ} (hz : z ∈ PN N) : fN (rP N) i z ∈ PN N := by
  obtain ⟨s, rfl⟩ := hz; exact ⟨scons i s, pt_scons (r0 hN) (r1 hN) _⟩

theorem vx_mem (hN : 3 ≤ N) (l : ZMod N) : vx l ∈ PN N := ⟨fun _ => l, pt_const (r0 hN) (r1 hN) l⟩

theorem rot_mem_PN (l : ZMod N) {z : ℂ} (hz : z ∈ PN N) : vx l * z ∈ PN N := by
  obtain ⟨s, rfl⟩ := hz; exact ⟨fun k => s k + l, pt_shift l s⟩

/-- **Theorem 8.7(a)**: the maps `ω^{(n-1)i} f_i⁻¹` on the pieces fit together to a continuous map. -/
theorem theorem_8_7_a (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) {n : ℕ} (hn : n = 2 * (N / 4 + 1)) :
    ∃ q : PN N → PN N, Continuous q ∧ ∀ (i : ZMod N) (z : PN N), (q ⟨fN (rP N) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod N) - 1) * i) * z := by
  let : TopologicalSpace (ZMod N) := ⊥
  have : DiscreteTopology (ZMod N) := ⟨rfl⟩
  have : CompactSpace (ℕ → ZMod N) := Pi.compactSpace
  have hg := poly_glued hN h4
  have hnk : (n : ZMod N) = 2 * (kN N : ZMod N) := by rw [kN_cast, hn, Nat.cast_mul, Nat.cast_ofNat]
  set π : (ℕ → ZMod N) → PN N := rangeFactorization (pgt (rP N)) with hπ
  have hπv : ∀ s, ((π s : PN N) : ℂ) = pgt (rP N) s := fun s => rfl
  let F : (ℕ → ZMod N) → PN N := fun s => ⟨vx (((n : ZMod N) - 1) * s 0) * π (sh s), rot_mem_PN _ (π (sh s)).2⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk (Continuous.mul ?_ ?_) _
    · exact (continuous_of_discreteTopology (f := fun l : ZMod N => vx (((n : ZMod N) - 1) * l))).comp (continuous_apply 0)
    · exact continuous_subtype_val.comp (hg.cont.comp (continuous_pi fun i => continuous_apply (i + 1)))
  have hker : ∀ s t, π s = π t → F s = F t := by
    intro s t e
    apply Subtype.ext
    change vx _ * ((π (sh s) : PN N) : ℂ) = vx _ * ((π (sh t) : PN N) : ℂ)
    by_cases h0 : s 0 = t 0
    · rw [h0, (hg.step s t h0).1 e]
    · have key : ∀ s t : ℕ → ZMod N, ∀ j, s 0 = j → sh s = tailA (kN N : ZMod N) j → t 0 = j + 1 → sh t = tailB (kN N : ZMod N) j →
          vx (((n : ZMod N) - 1) * s 0) * ((π (sh s) : PN N) : ℂ) = vx (((n : ZMod N) - 1) * t 0) * ((π (sh t) : PN N) : ℂ) := by
        intro s t j e1 e2 e3 e4
        rw [hπv, hπv, e2, e4]
        rw [pt_tailA hN, pt_tailB hN, ← vx_add, ← vx_add, e1, e3, hnk]
        congr 1; ring
      obtain ⟨j, ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩ := (hg.glue s t h0).1 e
      · exact key s t j e1 e2 e3 e4
      · exact (key t s j e1 e2 e3 e4).symm
  let q : PN N → PN N := fun x => F (surjInv hg.surj x)
  have hq : ∀ s, q (π s) = F s := fun s => hker _ _ (surjInv_eq hg.surj _)
  have hQ : IsQuotientMap π := hg.cont.isClosedMap.isQuotientMap hg.cont hg.surj
  refine ⟨q, ?_, fun i z => ?_⟩
  · rw [hQ.continuous_iff, show q ∘ π = F from funext hq]; exact hF
  · obtain ⟨s, rfl⟩ := hg.surj z
    have e : (⟨fN (rP N) i (π s), fN_mem hN i (π s).2⟩ : PN N) = π (scons i s) := Subtype.ext (pt_scons (r0 hN) (r1 hN) (scons i s)).symm
    rw [e, hq]; rfl

/-- the map `q` is determined by (a) -/
theorem q_pt (hN : 3 ≤ N) {n : ℕ} {q : PN N → PN N} (hq : ∀ (i : ZMod N) (z : PN N), (q ⟨fN (rP N) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod N) - 1) * i) * z)
    (s : ℕ → ZMod N) : (q ⟨pgt (rP N) s, s, rfl⟩ : ℂ) = pgt (rP N) fun k => sh s k + ((n : ZMod N) - 1) * s 0 := by
  have := hq (s 0) ⟨pgt (rP N) (sh s), sh s, rfl⟩
  rw [pt_shift, ← this]; congr 2; exact Subtype.ext (pt_scons (r0 hN) (r1 hN) s)

end Poly

/-- the twist turns the shift into the map `q` -/
theorem twist_q {N : ℕ} (n : ℕ) (s : ℕ → ZMod N) :
    (fun k => sh (twist (phiN n 0) 0 s) k + ((n : ZMod N) - 1) * twist (phiN n 0) 0 s 0) = twist (phiN n 0) 0 (sh s) := by
  have key : ∀ k, ∀ (c d : ZMod N) (s : ℕ → ZMod N), tw (phiN n 0) k c s + d = tw (phiN n 0) k (c + d) s := by
    intro k; induction k with
    | zero => intro c d s; simp only [tw]; ring
    | succ k ih => intro c d s; simp only [tw]; rw [ih]; congr 1; ring
  funext k
  rw [sh_twist, twist_zero]
  change tw _ k _ _ + _ = tw _ k _ _
  rw [key]; congr 1; simp only [phiN]; ring

/-- **Theorem 8.7(b)**. Let `N = n + m ≥ 3` be not divisible by `4` and `n = 2(⌊N/4⌋ + 1)`, let `R` be the real MS map with these exponents and `p₊` its fixed point.
There is a homeomorphism `h : J(R) → 𝒫_N` with `h ∘ R = q ∘ h` for the map `q` of (a). It maps `ω^l p₊` to the vertex `ω^l`, the critical point `c` which follows
`ω^l p₊` on `β` to the common point of `f_l(𝒫_N)` and `f_{l+1}(𝒫_N)`, and the piece `J_{l-1}` onto `f_l(𝒫_N)`. The pieces are those of the sectors in `I` (Proposition 4.2) with
`θ_j = (2j+1)/(2N)`; `Φ` is the normalised Böttcher coordinate. -/
theorem theorem_8_7_b (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) {n m : ℕ} [NeZero (n + m)] (hN : 3 ≤ n + m) (h4 : ¬ 4 ∣ n + m)
    (hn : n = 2 * ((n + m) / 4 + 1)) (hn2 : 2 ≤ n) (hm : 1 ≤ m) {q : PN (n + m) → PN (n + m)}
    (hq : ∀ (i : ZMod (n + m)) (z : PN (n + m)), (q ⟨fN (rP (n + m)) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod (n + m)) - 1) * i) * z) :
    let lam : ℂ := lamstar n m (by omega) hm
    ∃ (h : Julia lam n m ≃ₜ PN (n + m)) (Φ : ℂ → Sph) (p : ℝ) (I : Input lam n m),
      HolCoord lam n m Φ ∧ 1 < p ∧ R lam n m p = p ∧ gam Φ 0 = p ∧ I.γ = gam Φ ∧ I.θ₀ = 1 / (2 * (n + m : ℕ)) ∧
      (∀ l : ZMod (n + m), gam Φ (((1 / (2 * (n + m : ℕ)) : ℝ) : UnitAddCircle) + ang (n + m) l) ∈ Crit lam n m) ∧
      (∀ x y : Julia lam n m, (y : Sph) = Rhat lam n m x → h y = q (h x)) ∧
      (∀ (l : ZMod (n + m)) (x : Julia lam n m), (x : Sph) = ((vx l * p : ℂ) : Sph) → (h x : ℂ) = vx l) ∧
      (∀ (l : ZMod (n + m)) (x : Julia lam n m), (x : Sph) = gam Φ (((1 / (2 * (n + m : ℕ)) : ℝ) : UnitAddCircle) + ang (n + m) l) →
        fN (rP (n + m)) l '' PN (n + m) ∩ fN (rP (n + m)) (l + 1) '' PN (n + m) = {(h x : ℂ)}) ∧
      ∀ l : ZMod (n + m), (fun x => (h x : ℂ)) '' {x | (x : Sph) ∈ I.g (l - 1) '' Julia lam n m} = fN (rP (n + m)) l '' PN (n + m) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (n + m) / 4 + 1 := ⟨_, rfl⟩
  rw [← hk] at hn
  have hk1 : 1 ≤ k := by omega
  have hkN : ((k : ℕ) : ZMod (n + m)) = (kN (n + m) : ZMod (n + m)) := by rw [kN_cast, hk]
  subst hn
  intro lam
  have hneg := lamstar_neg hn2 hm
  have hlam : lam ≠ 0 := by simp only [lam]; exact_mod_cast hneg.ne
  obtain ⟨Φ, p, E, hp, hRp, hγ0, hc, -⟩ := real_angles hB hS hM hNI hk1 hm
  have D := E.toDiscCoord
  have hNr : (0 : ℝ) < (2 * k + m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k + m)
  have hg := poly_glued hN h4
  have hglue : Glued (tailA ((k : ℕ) : ZMod (2 * k + m))) (tailB (((2 * k : ℕ) : ZMod (2 * k + m)) - ((k : ℕ) : ZMod (2 * k + m))))
      (rangeFactorization (pgt (rP (2 * k + m)) : (ℕ → ZMod (2 * k + m)) → ℂ)) := by
    have e : ((2 * k : ℕ) : ZMod (2 * k + m)) - ((k : ℕ) : ZMod (2 * k + m)) = (kN (2 * k + m) : ZMod (2 * k + m)) := by rw [← hkN]; push_cast; ring
    rw [e, hkN]; exact hg
  obtain ⟨h, π₀, h1, h2, h3, h5, h6, I, hI1, hI2, hI3⟩ := vertex_MS hS hM hNI hlam hn2 hm (isMS_lamstar hn2 (even_two_mul k) hm) D
    (θ₀ := 1 / (2 * (2 * k + m : ℕ))) ⟨by positivity, by rw [one_div_lt_one_div (by positivity) hNr]; linarith⟩ hc (a := k) (by push_cast; field_simp) hglue
  refine ⟨h, Φ, p, I, E, hp, hRp, hγ0, hI1, hI2, fun l => (D.crit_iff hlam hn2 hm hc _).2 ⟨l, rfl⟩, fun x y hxy => ?_, fun l x hx => ?_, fun l x hx => ?_, fun l => ?_⟩
  · obtain ⟨s, rfl⟩ := h1 x
    have hy : y = π₀ (sh s) := Subtype.ext (hxy.trans (h2 s).symm)
    rw [hy, h3, h3]
    apply Subtype.ext
    have e := q_pt hN hq (twist (phiN (2 * k) 0) 0 s)
    rw [twist_q] at e; exact e.symm
  · have hx' : (x : Sph) = gam Φ (ang (2 * k + m) l) := by
      rw [hx]; congr 1
      have := D.gam_add_ang hlam hn2 hm 0 l
      rw [zero_add, hγ0] at this; exact this.symm
    rw [h5 l x hx']; exact pt_const (r0 hN) (r1 hN) l
  · have e1 := h6 l x hx
    have e2 : (h x : ℂ) = fN (rP (2 * k + m)) l (vx (l + (kN (2 * k + m) : ZMod (2 * k + m)))) := by
      rw [e1, hkN]
      change pgt _ _ = _
      exact (pt_cons hN l (tailA (kN (2 * k + m) : ZMod (2 * k + m)) l)).trans (by rw [pt_tailA hN])
    -- the pieces meet in one point only
    have hone : ∀ s t : ℕ → ZMod (2 * k + m), s 0 = l → t 0 = l + 1 → pgt (rP (2 * k + m)) s = pgt (rP (2 * k + m)) t → pgt (rP (2 * k + m)) s = (h x : ℂ) := by
      intro s t e3 e4 e5
      have hne : s 0 ≠ t 0 := by
        have : Fact (1 < 2 * k + m) := ⟨by omega⟩
        rw [e3, e4]; simp
      rcases (hg.glue s t hne).1 (Subtype.ext e5) with ⟨j, ⟨a1, a2, -, -⟩ | ⟨a1, a2, a3, a4⟩⟩
      · rw [pt_scons (r0 hN) (r1 hN), a2, e3, e2, ← a1, e3]
        rw [pt_tailA hN]
      · exfalso
        rw [e3, ← a1, e4] at a3
        have h2 : ((2 : ℕ) : ZMod (2 * k + m)) = 0 := by push_cast; linear_combination -a3
        rw [ZMod.natCast_eq_zero_iff] at h2
        exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
    apply Subset.antisymm
    · rintro z ⟨⟨_, ⟨s, rfl⟩, e3⟩, ⟨_, ⟨t, rfl⟩, e4⟩⟩
      have b1 := pt_scons (r0 hN) (r1 hN) (scons l s)
      have b2 := pt_scons (r0 hN) (r1 hN) (scons (l + 1) t)
      change _ = fN _ l (pgt _ s) at b1
      change _ = fN _ (l + 1) (pgt _ t) at b2
      rw [mem_singleton_iff, ← e3, ← b1]
      exact hone _ (scons (l + 1) t) rfl rfl (by rw [b1, b2, e3, e4])
    · rintro z rfl
      refine ⟨⟨_, vx_mem hN _, e2.symm⟩, ?_⟩
      have e3 : pgt (rP (2 * k + m)) (scons l (tailA (kN (2 * k + m) : ZMod (2 * k + m)) l)) = pgt (rP (2 * k + m)) (scons (l + 1) (tailB (kN (2 * k + m) : ZMod (2 * k + m)) l)) :=
        congrArg Subtype.val ((hg.glue (scons l (tailA _ l)) (scons (l + 1) (tailB _ l)) (by
          have : Fact (1 < 2 * k + m) := ⟨by omega⟩
          change l ≠ l + 1; simp)).2 ⟨l, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
      have e4 : (h x : ℂ) = pgt (rP (2 * k + m)) (scons l (tailA (kN (2 * k + m) : ZMod (2 * k + m)) l)) := by
        rw [e2, pt_cons hN, pt_tailA hN]
      rw [e4, e3, pt_scons (r0 hN) (r1 hN)]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · have hset : {x : Julia lam (2 * k) m | (x : Sph) ∈ I.g (l - 1) '' Julia lam (2 * k) m} = {x | ∃ s, s 0 = l ∧ π₀ s = x} := by ext x; exact (hI3 l x).symm
    rw [hset]
    ext z; constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      beta_reduce
      rw [h3]
      change pgt _ _ ∈ _
      rw [pt_scons (r0 hN) (r1 hN), twist_zero, hs, add_zero]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := twist_surjective (phiN (2 * k) 0) 0 (scons l t)
      refine ⟨π₀ s, ⟨s, ?_, rfl⟩, ?_⟩
      · have := congrFun hs 0
        rw [twist_zero, add_zero] at this; exact this
      · beta_reduce
        rw [h3, hs]
        change pgt _ _ = _
        rw [pt_scons (r0 hN) (r1 hN)]; rfl

end Gasket
