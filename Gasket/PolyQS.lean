import Gasket.PolyTurning
import Gasket.Final

/-!
# Theorem 8.7(c): the conjugacy is quasisymmetric, under Theorem 3.1 of Eroğlu, Rohde and Solomyak

`ERS` is Theorem 3.1 of K. I. Eroğlu, S. Rohde, B. Solomyak, "Quasisymmetric conjugacy between quadratic dynamics and iterated function systems", Ergodic Theory
Dynam. Systems 30 (2010). `theorem_8_7_c` uses only its case `ERSMS` for MS maps and polygaskets, which is proved in `Gasket/QuasiSymProof.lean`.
-/

namespace Gasket

open Complex ComplexConjugate Function Set Filter Topology Polynomial
open OnePoint hiding some
open scoped NNReal

/-- **Quasisymmetric homeomorphism** between subsets of the plane with the Euclidean metric -/
def QuasiSym {X Y : Set ℂ} (h : X ≃ₜ Y) : Prop :=
  ∃ η : ℝ≥0 ≃ₜ ℝ≥0, ∀ (t : ℝ≥0) (a b x : X), dist x a ≤ t * dist x b → dist (h x) (h a) ≤ η t * dist (h x) (h b)

/-- **Bounded turning**: any two points `z₀`, `z₁` are joined by a curve in `X` of diameter at most `L |z₀ - z₁|`. -/
def BoundedTurning (X : Set ℂ) : Prop :=
  ∃ L : ℝ, ∀ z₀ ∈ X, ∀ z₁ ∈ X, ∃ γ : Path z₀ z₁, (∀ t, γ t ∈ X) ∧ ∀ s t, dist (γ s) (γ t) ≤ L * dist z₀ z₁

/-- **Theorem 3.1 of Eroğlu, Rohde and Solomyak.** Let `A` be the attractor of finitely many (at least two) similarities `f_i` of the plane with the same ratio `ρ < 1`, let the
continuous map `q : A → A` invert every `f_i` on `A`, let the set of the points which lie in two of the sets `f_i(A)` be finite and not empty, and let `A` be connected and of
bounded turning. If a homeomorphism `φ : J → A` conjugates a rational map without parabolic cycles on its Julia set `J` to `q`, then `φ` is quasisymmetric. Stated for rational maps
with a superattracting fixed point at `∞`; for these `J` is the boundary of the basin of `∞` (Milnor, Corollary 4.12), a compact subset of the plane. -/
def ERS : Prop :=
  ∀ (P Q : ℂ[X]) (n : ℕ), 2 ≤ n → P.Monic → Q.Monic → IsCoprime P Q → P.natDegree = Q.natDegree + n →
    (∀ (z : ℂ) (k r : ℕ), 1 ≤ k → 1 ≤ r → (ratMap P Q)^[k] (z : Sph) = (z : Sph) → multiplier (ratMap P Q) k z ^ r ≠ 1) →
    ∀ (ι : Type) [Fintype ι], 2 ≤ Fintype.card ι → ∀ (f : ι → ℂ → ℂ) (ρ : ℝ), 0 < ρ → ρ < 1 →
    (∀ i, ∃ a b : ℂ, ‖a‖ = ρ ∧ ((∀ z, f i z = a * z + b) ∨ ∀ z, f i z = a * conj z + b)) →
    ∀ (A : Set ℂ) (hf : ∀ i, ∀ z ∈ A, f i z ∈ A), IsCompact A → A.Nonempty → A = ⋃ i, f i '' A → IsConnected A → BoundedTurning A →
    {z | ∃ i j, i ≠ j ∧ z ∈ f i '' A ∧ z ∈ f j '' A}.Finite → {z | ∃ i j, i ≠ j ∧ z ∈ f i '' A ∧ z ∈ f j '' A}.Nonempty →
    ∀ q : A → A, Continuous q → (∀ (i : ι) (z : A), q ⟨f i z, hf i z z.2⟩ = z) →
    ∀ φ : {z : ℂ | (z : Sph) ∈ frontier {x | Tendsto (fun k => (ratMap P Q)^[k] x) atTop (𝓝 ∞)}} ≃ₜ A,
      (∀ x y : {z : ℂ | (z : Sph) ∈ frontier {x | Tendsto (fun k => (ratMap P Q)^[k] x) atTop (𝓝 ∞)}},
        ((y : ℂ) : Sph) = ratMap P Q ((x : ℂ) : Sph) → φ y = q (φ x)) → QuasiSym φ

variable {lam : ℂ} {n m : ℕ}

/-- the Julia set as a subset of the plane -/
def JC (lam : ℂ) (n m : ℕ) : Set ℂ := {z | (z : Sph) ∈ Julia lam n m}

theorem infty_notMem_Julia (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : (∞ : Sph) ∉ Julia lam n m := by
  intro h
  rw [Julia, (isOpen_basin hlam hn hm).frontier_eq] at h
  exact h.2 infty_mem_basin

/-- the inclusion of the plane into the sphere identifies `JC` and `Julia` -/
theorem exists_JC_homeo (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) : ∃ e : JC lam n m ≃ₜ Julia lam n m, ∀ x, ((e x : Julia lam n m) : Sph) = ((x : ℂ) : Sph) := by
  let g : JC lam n m → Julia lam n m := fun x => ⟨((x : ℂ) : Sph), x.2⟩
  have hg : IsEmbedding g := by
    have h1 : IsEmbedding (Subtype.val ∘ g) := isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
    exact IsEmbedding.of_comp ((OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val h1
  have hs : Surjective g := by
    rintro ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty => exact absurd hx (infty_notMem_Julia hlam hn hm)
    | coe z => exact ⟨⟨z, hx⟩, rfl⟩
  exact ⟨hg.toHomeomorphOfSurjective hs, fun x => rfl⟩

/-- an MS map has no parabolic cycles -/
theorem no_parabolic (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m) (z : ℂ) (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hper : (Rhat lam n m)^[k] (z : Sph) = (z : Sph)) : multiplier (Rhat lam n m) k z ^ r ≠ 1 := by
  have hn1 : 1 ≤ n := le_trans one_le_two hn
  obtain ⟨hmon, hdeg⟩ := poly_facts (lam := lam) hn1 m
  have h2 := hNI _ _ n hn hmon (monic_X_pow m) (coprime_PQ (n := n) (m := m) hlam) hdeg
  rw [ratMap_eq (lam := lam) hlam hn1 hm] at h2
  have h3 := h2 (fun c hc => ?_) z k hk hper
  · rcases h3 with h3 | h3
    · rw [h3, zero_pow (Nat.one_le_iff_ne_zero.1 hr)]; exact zero_ne_one
    · intro h4
      have h5 := congrArg norm h4
      rw [norm_pow, norm_one] at h5
      exact (one_lt_pow₀ h3 (Nat.one_le_iff_ne_zero.1 hr)).ne' h5
  · rcases critSet_sub (lam := lam) hn1 hm c hc with rfl | ⟨a, rfl, ha | ha⟩
    · have : (range fun k => (Rhat lam n m)^[k] (∞ : Sph)) ⊆ {(∞ : Sph)} := by
        rintro _ ⟨k, rfl⟩; exact Rhat_iter_infty k
      exact (finite_singleton (∞ : Sph)).subset this
    · refine (toFinite {((0 : ℂ) : Sph), ∞}).subset ?_
      rintro _ ⟨k, rfl⟩
      rw [ha]
      cases k with
      | zero => exact Or.inl rfl
      | succ k => right; change (Rhat lam n m)^[k + 1] _ = _; rw [iterate_succ_apply, Rhat_zero, Rhat_iter_infty]
    · exact h.fin a ha

section
variable {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N)
include hN h4

theorem PN_boundedTurning : BoundedTurning (PN N) := by
  obtain ⟨L, -, h⟩ := bounded_turning hN h4; exact ⟨L, h⟩

/-- the points in two pieces are the points `x_i` -/
theorem overlap_eq {z : ℂ} {i j : ZMod N} (hij : i ≠ j) (h1 : z ∈ fN (rP N) i '' PN N) (h2 : z ∈ fN (rP N) j '' PN N) : ∃ l, z = xN N l := by
  obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := h1
  obtain ⟨_, ⟨t, rfl⟩, e⟩ := h2
  rw [← pt_cons hN, ← pt_cons hN] at e
  rw [← pt_cons hN]
  have key : ∀ (l : ZMod N) (s : ℕ → ZMod N), s 0 = l → sh s = tailA (kN N : ZMod N) l → pgt (rP N) s = xN N l := fun l s a b => by
    rw [pt_scons (r0 hN) (r1 hN), a, b, pt_tailA hN]; rfl
  rcases ((poly_glued hN h4).glue (scons i s) (scons j t) hij).1 (Subtype.ext e.symm) with ⟨l, ⟨a1, a2, -, -⟩ | ⟨a1, a2, -, -⟩⟩
  · exact ⟨l, key l _ a1 a2⟩
  · exact ⟨l, e.symm.trans (key l _ a1 a2)⟩

end

/-- `ERSMS` from `ERS` -/
theorem quasiSym_aux (hERS : ERS) (hNI : NoIndifferent) {lam : ℂ} {n m : ℕ} [NeZero (n + m)] (hlam : lam ≠ 0) (hMS : IsMS lam n m) (hN : 3 ≤ n + m) (h4 : ¬ 4 ∣ n + m)
    (hn2 : 2 ≤ n) (hm : 1 ≤ m) {q : PN (n + m) → PN (n + m)} (hqc : Continuous q)
    (hq : ∀ (i : ZMod (n + m)) (z : PN (n + m)), (q ⟨fN (rP (n + m)) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod (n + m)) - 1) * i) * z)
    (h : JC lam n m ≃ₜ PN (n + m))
    (hh : ∀ x y : JC lam n m, ((y : ℂ) : Sph) = Rhat lam n m ((x : ℂ) : Sph) → h y = q (h x)) : QuasiSym h := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hmon, hdeg⟩ := poly_facts (lam := lam) hn1 m
  have h1 := hERS _ _ n hn2 hmon (monic_X_pow m) (coprime_PQ (n := n) (m := m) hlam) hdeg
  rw [ratMap_eq (lam := lam) hlam hn1 hm] at h1
  have hr0 := (rN_facts hN).1
  have hr1 := r1 hN
  -- the maps `f̃_i = f_i ∘ ρ^{-(n-1)i}`
  let u : ZMod (n + m) → ZMod (n + m) := fun i => ((n : ZMod (n + m)) - 1) * i
  let f : ZMod (n + m) → ℂ → ℂ := fun i z => fN (rP (n + m)) i (vx (-(u i)) * z)
  have hrot : ∀ i, (fun z => vx (-(u i)) * z) '' PN (n + m) = PN (n + m) := fun i => by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩; exact rot_mem_PN _ hz
    · intro z hz
      refine ⟨vx (u i) * z, rot_mem_PN _ hz, ?_⟩
      beta_reduce; rw [← mul_assoc, vx_neg_mul, one_mul]
  have himg : ∀ i, f i '' PN (n + m) = fN (rP (n + m)) i '' PN (n + m) := fun i => by
    conv_rhs => rw [← hrot i, image_image]
  have hatt := attractor_exists (N := n + m) (r0 hN) (r1 hN)
  have hf : ∀ i, ∀ z ∈ PN (n + m), f i z ∈ PN (n + m) := fun i z hz => fN_mem hN i (rot_mem_PN _ hz)
  have hconn : IsConnected (PN (n + m)) := by
    have : IsPathConnected (PN (n + m)) := ⟨vx 0, vx_mem hN 0, fun {y} hy => by
      obtain ⟨γ, hγ⟩ := PN_path hN h4 (vx_mem hN 0) hy; exact ⟨γ, hγ⟩⟩
    exact this.isConnected
  have : Fact (1 < n + m) := ⟨by omega⟩
  refine h1 (no_parabolic hNI hlam hn2 hm hMS) (ZMod (n + m)) (by rw [ZMod.card]; omega) f (rP (n + m)) hr0 hr1 (fun i => ?_) (PN (n + m)) hf hatt.1 hatt.2.1 ?_ hconn
    (PN_boundedTurning hN h4) ?_ ?_ q hqc (fun i z => ?_) h hh
  · refine ⟨rP (n + m) * vx (-(u i)), vx i - rP (n + m) * vx i, ?_, Or.inl fun z => ?_⟩
    · rw [norm_mul, norm_vx, mul_one, norm_real, Real.norm_of_nonneg (show 0 ≤ rP (n + m) from hr0.le)]
    · simp only [f, fN]; ring
  · simp_rw [himg]; exact hatt.2.2
  · refine (finite_range (xN (n + m))).subset ?_
    rintro z ⟨i, j, hij, a, b⟩
    rw [himg] at a b
    obtain ⟨l, rfl⟩ := overlap_eq hN h4 hij a b; exact ⟨l, rfl⟩
  · refine ⟨xN (n + m) 0, 0, 0 + 1, by simp, ?_, ?_⟩
    · rw [himg]; exact ⟨_, vx_mem hN _, rfl⟩
    · rw [himg]; exact ⟨_, vx_mem hN _, (xN_eq hN h4 0).symm⟩
  · apply Subtype.ext
    have := hq i ⟨vx (-(u i)) * z, rot_mem_PN _ z.2⟩
    change _ = vx (u i) * (vx (-(u i)) * (z : ℂ)) at this
    rw [← mul_assoc, mul_comm (vx (u i)), vx_neg_mul, one_mul] at this
    exact this

/-- **The theorem of Eroğlu, Rohde and Solomyak for MS maps and polygaskets**, the case which Theorem 8.7(c) needs: a homeomorphism of the Julia set onto the
polygasket which conjugates `R` to `q` is quasisymmetric. -/
def ERSMS : Prop :=
  ∀ {lam : ℂ} {n m : ℕ} [NeZero (n + m)], lam ≠ 0 → IsMS lam n m → ∀ (hN : 3 ≤ n + m), ¬ 4 ∣ n + m → 2 ≤ n → 1 ≤ m →
    ∀ {q : PN (n + m) → PN (n + m)}, Continuous q →
      (∀ (i : ZMod (n + m)) (z : PN (n + m)), (q ⟨fN (rP (n + m)) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod (n + m)) - 1) * i) * z) →
      ∀ h : JC lam n m ≃ₜ PN (n + m), (∀ x y : JC lam n m, ((y : ℂ) : Sph) = Rhat lam n m ((x : ℂ) : Sph) → h y = q (h x)) → QuasiSym h

theorem ersMS_of_ers (hERS : ERS) (hNI : NoIndifferent) : ERSMS := fun hlam hMS hN h4 hn2 hm => quasiSym_aux hERS hNI hlam hMS hN h4 hn2 hm

/-- **Theorem 8.7(c)**: every homeomorphism `h : J(R) → 𝒫_N` with `h ∘ R = q ∘ h`, in particular the one of `theorem_8_7_b`, is quasisymmetric for the Euclidean metrics.
Proved from the case `ERSMS` of the theorem of Eroğlu, Rohde and Solomyak. -/
theorem theorem_8_7_c (hERS : ERSMS) {n m : ℕ} [NeZero (n + m)] (hN : 3 ≤ n + m) (h4 : ¬ 4 ∣ n + m)
    (hn : n = 2 * ((n + m) / 4 + 1)) (hn2 : 2 ≤ n) (hm : 1 ≤ m) {q : PN (n + m) → PN (n + m)} (hqc : Continuous q)
    (hq : ∀ (i : ZMod (n + m)) (z : PN (n + m)), (q ⟨fN (rP (n + m)) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod (n + m)) - 1) * i) * z)
    (h : JC ((lamstar n m (by omega) hm : ℝ) : ℂ) n m ≃ₜ PN (n + m))
    (hh : ∀ x y : JC ((lamstar n m (by omega) hm : ℝ) : ℂ) n m, ((y : ℂ) : Sph) = Rhat (lamstar n m (by omega) hm : ℂ) n m ((x : ℂ) : Sph) → h y = q (h x)) : QuasiSym h := by
  exact hERS (by exact_mod_cast (lamstar_neg hn2 hm).ne) (isMS_lamstar hn2 (by rw [hn]; exact even_two_mul _) hm) hN h4 hn2 hm hqc hq h hh

/-- **Theorem 8.7, summary**: for `N = n + m ≥ 3` not divisible by `4` and `n = 2(⌊N/4⌋ + 1)` the Julia set of the real MS map with the exponents `(n, m)`, as a subset of the plane, is
quasisymmetrically equivalent to the polygasket `𝒫_N`, by a homeomorphism which conjugates `R` to `q`. -/
theorem theorem_8_7 (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hERS : ERSMS) {n m : ℕ} [NeZero (n + m)] (hN : 3 ≤ n + m) (h4 : ¬ 4 ∣ n + m)
    (hn : n = 2 * ((n + m) / 4 + 1)) (hn2 : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ (q : PN (n + m) → PN (n + m)) (h : JC (lamstar n m (by omega) hm : ℂ) n m ≃ₜ PN (n + m)), Continuous q ∧
      (∀ (i : ZMod (n + m)) (z : PN (n + m)), (q ⟨fN (rP (n + m)) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod (n + m)) - 1) * i) * z) ∧
      (∀ x y : JC (lamstar n m (by omega) hm : ℂ) n m, ((y : ℂ) : Sph) = Rhat (lamstar n m (by omega) hm : ℂ) n m ((x : ℂ) : Sph) → h y = q (h x)) ∧ QuasiSym h := by
  obtain ⟨q, hqc, hq⟩ := theorem_8_7_a hN h4 hn
  obtain ⟨h, Φ, p, I, -, -, -, -, -, -, -, hconj, -⟩ := theorem_8_7_b hB hS hM hNI hN h4 hn hn2 hm hq
  have hlam : (lamstar n m (by omega) hm : ℂ) ≠ 0 := by exact_mod_cast (lamstar_neg hn2 hm).ne
  obtain ⟨e, he⟩ := exists_JC_homeo (n := n) (m := m) hlam hn2 hm
  have hh : ∀ x y : JC (lamstar n m (by omega) hm : ℂ) n m, ((y : ℂ) : Sph) = Rhat (lamstar n m (by omega) hm : ℂ) n m ((x : ℂ) : Sph) → (e.trans h) y = q ((e.trans h) x) :=
    fun x y hxy => hconj (e x) (e y) (by rw [he, he]; exact hxy)
  exact ⟨q, e.trans h, hqc, hq, hh, theorem_8_7_c hERS hN h4 hn hn2 hm hqc hq _ hh⟩

end Gasket
