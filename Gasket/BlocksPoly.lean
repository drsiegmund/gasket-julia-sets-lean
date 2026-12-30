import Gasket.PolyQS
import Gasket.RealMap

/-!
# Polygaskets and `N`-gaskets in blocks (Lemmas 8.8, 8.9, 8.10, 8.11, Theorem 8.7, Proposition 8.12)

`lemma_8_8_block2` is Block 2 in the proof of Lemma 8.8, `theorem_8_7_block2` is Block 2 in the proof of Theorem 8.7, and so on. A sequence `s` of letters in `ℤ/N` has the point `pgt r s = (1-r) ∑ r^k ω^{s_k}`; `sh` is the shift, `vx l = ω^l`,
`fN r i` the homothety `f_i`, `PN N` the polygasket, `ht N` the height `H(z) = Im(e^{-iπ/N} z)`, `hmax N` the greatest height `M` of a vertex and `xN N i` the common point `x_i`.
-/

set_option linter.unusedSectionVars false

namespace Gasket.BlocksPoly

open Complex ComplexConjugate Function Set Filter Topology
open GasketSystem hiding X
open OnePoint hiding some

/-- two sequences with the same beginning, which then continue with `j a(j)` and `(j+1) b(j)` -/
def IsPair {N : ℕ} (a b : ZMod N → ℕ → ZMod N) (s t : ℕ → ZMod N) : Prop :=
  ∃ k j, (∀ i < k, s i = t i) ∧ s k = j ∧ (∀ i, s (k + 1 + i) = a j i) ∧ t k = j + 1 ∧ ∀ i, t (k + 1 + i) = b j i

/-- a common first letter may be dropped -/
theorem pair_shift {N : ℕ} {a b : ZMod N → ℕ → ZMod N} {s t : ℕ → ZMod N} (h0 : s 0 = t 0) : IsPair a b s t ↔ IsPair a b (sh s) (sh t) := by
  constructor
  · rintro ⟨k, j, h1, h2, h3, h4, h5⟩
    cases k with
    | zero =>
      -- `j = j + 1` is only possible for `N = 1`; then the shifted sequences agree letter by letter
      have e : j = j + 1 := h2.symm.trans (h0.trans h4)
      have h1' : (1 : ZMod N) = 0 := left_eq_add.1 e
      have all : ∀ x y : ZMod N, x = y := fun x y => by
        have hx : ∀ x : ZMod N, x = 0 := fun x => by rw [← mul_one x, h1', mul_zero]
        rw [hx x, hx y]
      exact ⟨0, j, fun i hi => absurd hi (Nat.not_lt_zero i), all _ _, fun i => all _ _, all _ _, fun i => all _ _⟩
    | succ k =>
      refine ⟨k, j, fun i hi => h1 (i + 1) (by omega), h2, fun i => ?_, h4, fun i => ?_⟩
      · rw [← h3 i]; simp only [sh]; congr 1; omega
      · rw [← h5 i]; simp only [sh]; congr 1; omega
  · rintro ⟨k, j, h1, h2, h3, h4, h5⟩
    refine ⟨k + 1, j, fun i hi => ?_, h2, fun i => ?_, h4, fun i => ?_⟩
    · cases i with
      | zero => exact h0
      | succ i => exact h1 i (by omega)
    · rw [← h3 i]; simp only [sh]; congr 1; omega
    · rw [← h5 i]; simp only [sh]; congr 1; omega

/-- the meaning of `Glued`: two different sequences have the same point exactly if they form a pair -/
theorem glued_pairs {X : Type*} [TopologicalSpace X] {N : ℕ} {a b : ZMod N → ℕ → ZMod N} {π : (ℕ → ZMod N) → X} (h : Glued a b π) (s t : ℕ → ZMod N) :
    π s = π t ↔ s = t ∨ IsPair a b s t ∨ IsPair a b t s := by
  constructor
  · intro e
    by_cases hst : s = t
    · exact Or.inl hst
    right
    obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by by_contra h; push Not at h; exact hst (funext h)
    induction k generalizing s t with
    | zero =>
      obtain ⟨j, ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩ := (h.glue s t hk).1 e
      · exact Or.inl ⟨0, j, fun i hi => absurd hi (Nat.not_lt_zero i), e1, fun i => by rw [← e2]; simp only [sh]; congr 1; omega, e3,
          fun i => by rw [← e4]; simp only [sh]; congr 1; omega⟩
      · exact Or.inr ⟨0, j, fun i hi => absurd hi (Nat.not_lt_zero i), e1, fun i => by rw [← e2]; simp only [sh]; congr 1; omega, e3,
          fun i => by rw [← e4]; simp only [sh]; congr 1; omega⟩
    | succ k ih =>
      by_cases h0 : s 0 = t 0
      · rw [pair_shift h0, pair_shift h0.symm]
        exact ih (sh s) (sh t) ((h.step s t h0).1 e) (fun e => hk (congrFun e k)) hk
      · obtain ⟨j, ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩ := (h.glue s t h0).1 e
        · exact Or.inl ⟨0, j, fun i hi => absurd hi (Nat.not_lt_zero i), e1, fun i => by rw [← e2]; simp only [sh]; congr 1; omega, e3,
            fun i => by rw [← e4]; simp only [sh]; congr 1; omega⟩
        · exact Or.inr ⟨0, j, fun i hi => absurd hi (Nat.not_lt_zero i), e1, fun i => by rw [← e2]; simp only [sh]; congr 1; omega, e3,
            fun i => by rw [← e4]; simp only [sh]; congr 1; omega⟩
  · have key : ∀ k (s t : ℕ → ZMod N) j, (∀ i < k, s i = t i) → s k = j → (∀ i, s (k + 1 + i) = a j i) → t k = j + 1 → (∀ i, t (k + 1 + i) = b j i) → π s = π t := by
      intro k
      induction k with
      | zero =>
        intro s t j _ h2 h3 h4 h5
        have e2 : sh s = a j := funext fun i => by rw [← h3 i]; simp only [sh]; congr 1; omega
        have e4 : sh t = b j := funext fun i => by rw [← h5 i]; simp only [sh]; congr 1; omega
        by_cases h0 : s 0 = t 0
        · have e : j = j + 1 := h2.symm.trans (h0.trans h4)
          have h1' : (1 : ZMod N) = 0 := left_eq_add.1 e
          have hx : ∀ x : ZMod N, x = 0 := fun x => by rw [← mul_one x, h1', mul_zero]
          congr 1; funext i; rw [hx (s i), hx (t i)]
        · exact (h.glue s t h0).2 ⟨j, Or.inl ⟨h2, e2, h4, e4⟩⟩
      | succ k ih =>
        intro s t j h1 h2 h3 h4 h5
        refine (h.step s t (h1 0 (by omega))).2 (ih (sh s) (sh t) j (fun i hi => h1 (i + 1) (by omega)) h2 (fun i => ?_) h4 (fun i => ?_))
        · rw [← h3 i]; simp only [sh]; congr 1; omega
        · rw [← h5 i]; simp only [sh]; congr 1; omega
    rintro (rfl | ⟨k, j, h1, h2, h3, h4, h5⟩ | ⟨k, j, h1, h2, h3, h4, h5⟩)
    · rfl
    · exact key k s t j h1 h2 h3 h4 h5
    · exact (key k t s j h1 h2 h3 h4 h5).symm

/-- conversely, a continuous surjection with exactly these pairs is `Glued` -/
theorem glued_of_pairs {X : Type*} [TopologicalSpace X] {N : ℕ} {a b : ZMod N → ℕ → ZMod N} {π : (ℕ → ZMod N) → X} (h1 : Surjective π)
    (h2 : ∀ [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)], Continuous π) (h : ∀ s t, π s = π t ↔ s = t ∨ IsPair a b s t ∨ IsPair a b t s) : Glued a b π := by
  refine ⟨h1, h2, fun s t h0 => ?_, fun s t h0 => ?_⟩
  · rw [h, h, pair_shift h0, pair_shift h0.symm]
    refine or_congr ⟨fun e => by rw [e], fun e => funext fun k => ?_⟩ Iff.rfl
    cases k with
    | zero => exact h0
    | succ k => exact congrFun e k
  · rw [h]
    have key : ∀ {s t : ℕ → ZMod N}, s 0 ≠ t 0 → (IsPair a b s t ↔ ∃ j, s 0 = j ∧ sh s = a j ∧ t 0 = j + 1 ∧ sh t = b j) := by
      intro s t h0
      constructor
      · rintro ⟨k, j, e1, e2, e3, e4, e5⟩
        obtain rfl : k = 0 := by by_contra hk; exact h0 (e1 0 (by omega))
        exact ⟨j, e2, funext fun i => by rw [← e3 i]; simp only [sh]; congr 1; omega, e4, funext fun i => by rw [← e5 i]; simp only [sh]; congr 1; omega⟩
      · rintro ⟨j, e2, e3, e4, e5⟩
        exact ⟨0, j, fun i hi => absurd hi (Nat.not_lt_zero i), e2, fun i => by rw [← e3]; simp only [sh]; congr 1; omega, e4,
          fun i => by rw [← e5]; simp only [sh]; congr 1; omega⟩
    rw [key h0, key h0.symm, or_iff_right (fun e => h0 (congrFun e 0)), ← exists_or]

section Poly
variable {N : ℕ} [NeZero N]

/-! ### The polygasket written with letters -/

/-- **Lemma 8.8, Block 1** (The map π_𝒫): `𝒫_N` is the set of all `|s| = (1-r) ∑ r^k ω^{s_k}`. Putting the letter `i` in front is `f_i`; the constant sequence `l` is the vertex `ω^l`; adding
`c` to all letters is the rotation by `ω^c`, changing all signs is complex conjugation; `s ↦ |s|` is continuous. -/
theorem lemma_8_8_block1 (hN : 3 ≤ N) : (∀ K : Set ℂ, (IsCompact K ∧ K.Nonempty ∧ K = ⋃ i : ZMod N, fN (rP N) i '' K) ↔ K = range (pgt (rP N) : (ℕ → ZMod N) → ℂ)) ∧
    (∀ (i : ZMod N) s, pgt (rP N) (scons i s) = fN (rP N) i (pgt (rP N) s)) ∧ (∀ l : ZMod N, pgt (rP N) (fun _ => l) = vx l) ∧
    (∀ (c : ZMod N) s, pgt (rP N) (fun k => s k + c) = vx c * pgt (rP N) s) ∧ (∀ s : ℕ → ZMod N, pgt (rP N) (fun k => -s k) = conj (pgt (rP N) s)) ∧
    ∀ [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)], Continuous (pgt (rP N) : (ℕ → ZMod N) → ℂ) :=
  ⟨PN_attractor hN, pt_cons hN, pt_const (r0 hN) (r1 hN), pt_shift, pt_neg, pt_continuous (r0 hN) (r1 hN)⟩

/-- **Lemma 8.8, Block 2** (The largest value of H): `ω^k` is the only highest vertex. `H(f_0(z)) = -r (M - H(z))`; so on the piece `Y_0` the height is `≤ 0`, and `0` only at the point with the
sequence `0 k k k …`. -/
theorem lemma_8_8_block2 (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) : (∀ l : ZMod N, l ≠ (kN N : ZMod N) → ht N (vx l) < ht N (vx (kN N : ZMod N))) ∧
    (∀ z, ht N (fN (rP N) (0 : ZMod N) z) = -(rP N * (ht N (vx (kN N : ZMod N)) - ht N z))) ∧
    ∀ s : ℕ → ZMod N, s 0 = 0 → ht N (pgt (rP N) s) ≤ 0 ∧ (ht N (pgt (rP N) s) = 0 ↔ sh s = fun _ => (kN N : ZMod N)) := by
  refine ⟨fun l hl => by rw [ht_vx_k]; exact ht_vx_lt hN h4 hl, fun z => by rw [ht_vx_k]; exact ht_f0 hN z, fun s hs => ⟨ht_nonpos hN h4 hs, ht_zero hN h4 hs, fun h => ?_⟩⟩
  rw [pt_scons (r0 hN) (r1 hN), hs, h, pt_const (r0 hN) (r1 hN), ht_f0 hN, ht_vx_k, sub_self, mul_zero, neg_zero]

/-- **Lemma 8.8, Block 3** (The common point of Y_0 and Y_1): `|s| = |t|` with first letters `0` and `1` exactly for `s = 0 k k k …` and `t = 1 (1-k)(1-k) …`. -/
theorem lemma_8_8_block3 (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) {s t : ℕ → ZMod N} (hs : s 0 = 0) (ht1 : t 0 = 1) :
    pgt (rP N) s = pgt (rP N) t ↔ sh s = (fun _ => (kN N : ZMod N)) ∧ sh t = fun _ => 1 - (kN N : ZMod N) := glue01 hN h4 hs ht1

/-- **Lemma 8.8, Block 4** (Pieces which are not neighbours): pieces which are not neighbours are disjoint. -/
theorem lemma_8_8_block4 (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) {s t : ℕ → ZMod N} (h : pgt (rP N) s = pgt (rP N) t) (hs : s 0 = 0) (ht0 : t 0 ≠ 0) : t 0 = 1 ∨ t 0 = -1 :=
  neighbours hN h4 h hs ht0

theorem lemma_8_8_block4_pieces (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) {i j : ZMod N} (h1 : j ≠ i) (h2 : j ≠ i + 1) (h3 : i ≠ j + 1) :
    Disjoint (fN (rP N) i '' PN N) (fN (rP N) j '' PN N) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, e⟩
  rw [← pt_cons hN, ← pt_cons hN] at e
  rcases ((poly_glued hN h4).glue (scons j t) (scons i s) h1).1 (Subtype.ext e) with ⟨l, ⟨a1, -, a2, -⟩ | ⟨a1, -, a2, -⟩⟩
  · exact h3 (by rw [← a1] at a2; exact a2)
  · exact h2 (by rw [← a1] at a2; exact a2)

/-- **Lemma 8.8, Block 5** (The code of the polygasket): different sequences have the same point exactly if they are of the form `p i (i+k)^∞`, `p (i+1) (i+1-k)^∞`. -/
theorem lemma_8_8_block5 (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) (s t : ℕ → ZMod N) :
    pgt (rP N) s = pgt (rP N) t ↔ s = t ∨ IsPair (tailA (kN N : ZMod N)) (tailB (kN N : ZMod N)) s t ∨ IsPair (tailA (kN N : ZMod N)) (tailB (kN N : ZMod N)) t s := by
  rw [← glued_pairs (poly_glued hN h4), Subtype.ext_iff]; rfl

/-- **Theorem 8.7, Block 1** (The map q): the maps `ω^{(n-1)i} f_i⁻¹` fit together exactly if `n ≡ 2k mod N`. In letters `q|s| = |t|`, where `t` is the shifted sequence with `(n-1)s_0` added to
all letters. -/
theorem theorem_8_7_block1 (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) {n : ℕ} (hn : n = 2 * (N / 4 + 1)) :
    ∃ q : PN N → PN N, Continuous q ∧ (∀ (i : ZMod N) (z : PN N), (q ⟨fN (rP N) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod N) - 1) * i) * z) ∧
      ∀ s : ℕ → ZMod N, (q ⟨pgt (rP N) s, s, rfl⟩ : ℂ) = pgt (rP N) fun k => sh s k + ((n : ZMod N) - 1) * s 0 := by
  obtain ⟨q, h1, h2⟩ := theorem_8_7_a hN h4 hn
  exact ⟨q, h1, h2, q_pt hN h2⟩

theorem theorem_8_7_block1_iff (n i : ℤ) : omega N ^ ((n - 1) * i) * omega N ^ (i + kN N) = omega N ^ ((n - 1) * (i + 1)) * omega N ^ (i + 1 - kN N) ↔ (N : ℤ) ∣ n - 2 * kN N :=
  pieces_fit (NeZero.ne N) n (kN N) i

/-! ### The Julia set written with letters, and the change of code -/

/-- the sequence `⟨l⟩ = (l, nl, n²l, …)` -/
def geo (n : ℕ) (l : ZMod N) : ℕ → ZMod N := fun k => (n : ZMod N) ^ k * l

/-- **Straightening the code** (Lemma 8.10(a)): `(us)_k = s_k - (n-1)(s_0 + … + s_{k-1})`. This is a bijection, continuous, `u⟨l⟩ = l^∞`,
`u(i⟨ni+a⟩) = i (i+a)^∞` and `u((i+1)⟨ni+a⟩) = (i+1)(i+1-(n-a))^∞`. -/
theorem straight (n : ℕ) : (∀ (s : ℕ → ZMod N) k, twist (phiN n 0) 0 s k = recode (n : ZMod N) s k) ∧ Bijective (recode (n : ZMod N) : (ℕ → ZMod N) → ℕ → ZMod N) ∧
    (∀ [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)], Continuous (recode (n : ZMod N) : (ℕ → ZMod N) → ℕ → ZMod N)) ∧
    (∀ l : ZMod N, recode (n : ZMod N) (geo n l) = fun _ => l) ∧
    (∀ i a : ZMod N, recode (n : ZMod N) (scons i (geo n (n * i + a))) = scons i (tailA a i)) ∧
    (∀ i a : ZMod N, recode (n : ZMod N) (scons (i + 1) (geo n (n * i + a))) = scons (i + 1) (tailB ((n : ZMod N) - a) i)) ∧
    ∀ s : ℕ → ZMod N, sh (recode (n : ZMod N) s) = fun k => recode (n : ZMod N) (sh s) k - ((n : ZMod N) - 1) * s 0 := by
  have h1 : ∀ k (c : ZMod N) (s : ℕ → ZMod N), twist (phiN n 0) c s k = c + recode (n : ZMod N) s k := by
    intro k; induction k with
    | zero => intro c s; simp only [recode, Finset.range_zero, Finset.sum_empty]; rw [twist_zero]; ring
    | succ k ih =>
      intro c s
      change twist (phiN n 0) (c + phiN n 0 (s 0)) (sh s) k = _
      rw [ih]; simp only [recode, phiN, Finset.sum_range_succ', sh]; ring
  have h2 : (recode (n : ZMod N) : (ℕ → ZMod N) → ℕ → ZMod N) = twist (phiN n 0) 0 := by funext s k; rw [h1, zero_add]
  have h3 : ∀ s : ℕ → ZMod N, sh (recode (n : ZMod N) s) = fun k => recode (n : ZMod N) (sh s) k - ((n : ZMod N) - 1) * s 0 := fun s => by
    funext k; simp only [sh, recode, Finset.sum_range_succ']; ring
  have h4 : ∀ l : ZMod N, recode (n : ZMod N) (geo n l) = fun _ => l := fun l => by
    funext k; rw [h2]
    have := twist_geo n (0 : ZMod N) l 0 k
    simp only [zero_add, add_zero] at this; exact this
  refine ⟨fun s k => by rw [h2], h2 ▸ ⟨twist_injective _ _, twist_surjective _ _⟩, h2 ▸ twist_continuous _ _, h4, fun i a => ?_, fun i a => ?_, h3⟩
  · refine eq_scons.2 ⟨by simp [recode, scons], ?_⟩
    rw [h3]; change (fun k => recode (n : ZMod N) (geo n _) k - _) = _
    rw [h4]; funext k; simp only [tailA, scons]; ring
  · refine eq_scons.2 ⟨by simp [recode, scons], ?_⟩
    rw [h3]; change (fun k => recode (n : ZMod N) (geo n _) k - _) = _
    rw [h4]; funext k; simp only [tailB, scons]; ring

/-- **The code of an `N`-gasket** (Lemma 8.11): every `(N₁,N₂,N₃)`-gasket is coded by sequences with the pairs `p i (i+N₃)^∞`, `p (i+1) (i+1-N₂)^∞`. -/
theorem gasketcode {F : Type*} [MetricSpace F] [CompactSpace F] {N₂ N₃ : ZMod N} {ψ : ZMod N → F → F} {y : ZMod N → F} (h : IsNGasket N₂ N₃ ψ y) :
    ∃ π : (ℕ → ZMod N) → F, (∀ i s, π (scons i s) = ψ i (π s)) ∧ Surjective π ∧ (∀ [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)], Continuous π) ∧
      ∀ s t, π s = π t ↔ s = t ∨ IsPair (tailA N₃) (tailB N₂) s t ∨ IsPair (tailA N₃) (tailB N₂) t s := by
  obtain ⟨π, h1, h2⟩ := h.glued
  exact ⟨π, fun i s => h1 _, h2.surj, h2.cont, glued_pairs h2⟩

/-- the triple `(N₁,N₂,N₃)` determines the `N`-gasket up to a homeomorphism, which respects the codes -/
theorem gasketcode_unique {F F' : Type*} [MetricSpace F] [CompactSpace F] [MetricSpace F'] [CompactSpace F'] {N₂ N₃ : ZMod N} {ψ : ZMod N → F → F} {y : ZMod N → F}
    {ψ' : ZMod N → F' → F'} {y' : ZMod N → F'} (h : IsNGasket N₂ N₃ ψ y) (h' : IsNGasket N₂ N₃ ψ' y') : Nonempty (F ≃ₜ F') := by
  obtain ⟨π, -, g⟩ := h.glued
  obtain ⟨π', -, g'⟩ := h'.glued
  have tw0 : ∀ (c : ZMod N) (s : ℕ → ZMod N), twist (fun _ => 0) c s = fun k => s k + c := by
    intro c s; funext k
    induction k generalizing c s with
    | zero => rfl
    | succ k ih => change twist _ (c + 0) (sh s) k = _; rw [ih]; simp [sh]
  obtain ⟨f, -⟩ := g.homeo (fun _ => 0) g' (fun j c => by rw [tw0]; funext k; simp only [tailA]; ring) (fun j c => by rw [tw0]; funext k; simp only [tailB]; ring) 0
  exact ⟨f⟩

/-- the polygasket is an `(N-2k,k,k)`-gasket -/
theorem gasketcode_poly (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) :
    IsNGasket (kN N : ZMod N) (kN N : ZMod N) (fun i (z : PN N) => (⟨fN (rP N) i z, fN_mem hN i z.2⟩ : PN N)) (fun i => ⟨vx i, vx_mem hN i⟩) := by
  have hx := xN_eq hN h4
  have hr : ∀ (i : ZMod N) (z : ℂ) (hz : z ∈ PN N), (⟨z, hz⟩ : PN N) ∈ range (fun w : PN N => (⟨fN (rP N) i w, fN_mem hN i w.2⟩ : PN N)) ↔ z ∈ fN (rP N) i '' PN N := by
    intro i z hz; constructor
    · rintro ⟨w, hw⟩; exact ⟨w, w.2, congrArg Subtype.val hw⟩
    · rintro ⟨w, hw, e⟩; exact ⟨⟨w, hw⟩, Subtype.ext e⟩
  have : Fact (1 < N) := ⟨by omega⟩
  refine ⟨⟨rP N, r0 hN, r1 hN, fun i u v => (fN_dist (r0 hN) i u v).le⟩, fun i u v e => ?_, fun x => ?_, fun i => Subtype.ext (fN_vx _ i), fun i => ?_, fun i => Subtype.ext (hx i),
    fun i j h1 h2 h3 => ?_, fun i j h => ?_⟩
  · have := congrArg (gN (rP N) i) (congrArg Subtype.val e)
    exact Subtype.ext (by simpa only [gN_fN (rP_ne hN h4)] using this)
  · obtain ⟨i, hi⟩ := piece_exists hN h4 x.2
    exact ⟨i, (hr i x x.2).2 hi⟩
  · ext ⟨z, hz⟩
    rw [mem_inter_iff, hr, hr, mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · rintro ⟨⟨_, ⟨s, rfl⟩, e1⟩, ⟨_, ⟨t, rfl⟩, e2⟩⟩
      rw [← pt_cons hN] at e1 e2
      have h := (lemma_8_8_block5 hN h4 (scons i s) (scons (i + 1) t)).1 (e1.trans e2.symm)
      have g := ((poly_glued hN h4).glue (scons i s) (scons (i + 1) t) (by change i ≠ i + 1; simp)).1 (Subtype.ext (e1.trans e2.symm))
      obtain ⟨j, ⟨a1, a2, -, -⟩ | ⟨a1, a2, a3, a4⟩⟩ := g
      · change i = j at a1; subst a1
        change s = _ at a2
        rw [← e1, a2, pt_cons hN, pt_tailA hN]
      · exfalso
        change i + 1 = j at a1; change i = j + 1 at a3
        rw [← a1] at a3
        have h2 : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination -a3
        rw [ZMod.natCast_eq_zero_iff] at h2
        exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
    · intro e
      exact ⟨⟨_, vx_mem hN _, e.symm⟩, ⟨_, vx_mem hN _, by rw [e]; exact (hx i).symm⟩⟩
  · rw [Set.disjoint_left]
    rintro ⟨z, hz⟩ a b
    exact Set.disjoint_left.1 (lemma_8_8_block4_pieces hN h4 h1.symm h2 h3) ((hr i z hz).1 a) ((hr j z hz).1 b)
  · obtain ⟨_, ⟨s, rfl⟩, e⟩ := (hr j _ _).1 h
    by_contra hj
    rw [← pt_cons hN, ← pt_const (r0 hN) (r1 hN) i] at e
    rcases ((poly_glued hN h4).glue (scons j s) (fun _ => i) hj).1 (Subtype.ext e) with ⟨l, ⟨-, -, e1, e2⟩ | ⟨e1, e2, -, -⟩⟩
    · have := congrFun e2 0
      change i = l + 1 - _ at this
      rw [← e1] at this; exact k_ne_zero hN (sub_eq_self.1 this.symm)
    · have := congrFun e2 0
      change i = l + _ at this
      rw [← e1] at this; exact k_ne_zero hN (left_eq_add.1 this)

end Poly

section Julia
variable {lam : ℂ} {n m : ℕ} [NeZero (n + m)]

set_option maxHeartbeats 1000000 in
/-- **The code of the Julia set** (Lemma 8.9): let `R` be an MS map with a critical angle `θ₀ ∈ (0, 1/N)` and `nθ₀ = a/N`. Then `J` is coded by sequences; `R` is the shift; `γ(l/N)` has the
sequence `⟨l⟩`; and the pairs are `p i ⟨ni+a⟩`, `p (i+1) ⟨ni+a⟩`. -/
theorem juliacode (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) {θ₀ : ℝ} (h0 : θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ))) (hc : gam Φ θ₀ ∈ Crit lam n m) {a : ℕ}
    (ha : (n : ℝ) * θ₀ = a / (n + m : ℕ)) :
    ∃ π₀ : (ℕ → ZMod (n + m)) → Julia lam n m, Surjective π₀ ∧ (∀ s, (π₀ (sh s) : Sph) = Rhat lam n m (π₀ s)) ∧
      (∀ l : ZMod (n + m), (π₀ (geo n l) : Sph) = gam Φ (ang (n + m) l)) ∧
      Glued (fun i => geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) (fun i => geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) π₀ ∧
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
  have hcrit : A.c (α + 1) = A.γ (θ₀ : UnitAddCircle) := by
    obtain ⟨j, hj⟩ := (D.crit_iff hlam hn hm T.crit₀ _).1 hc
    exact A.crit_next hNr hα h0 (j := j) (D.gam_inj hlam hn hm hS hj)
  have hα1 : α = -1 := by
    have h1 : A.c (α + 1) = A.c 0 := by
      rw [hcrit]; change _ = A.γ ((θ₀ : UnitAddCircle) + ang (n + m) 0); simp [ang]
    have := A.toSystem.c_inj h1
    linear_combination this
  subst hα1
  have haddr : ∀ l : ZMod (n + m), pi hs (fun k => geo n l k + -1) = A.γ (ang (n + m) l) := fun l => by
    refine (pi_eq_iff hs).2 ?_
    have := A.addr_fixed (smul_zero n) hα l
    rw [zero_add] at this
    have e : (fun k => geo n l k + -1) = fun k => -1 + (n : ZMod (n + m)) ^ k * l := by funext k; simp only [geo]; ring
    rw [e]; exact this
  have hv : ∀ j : ZMod (n + m), A.toSystem.v (j + 1) = A.γ (ang (n + m) (n * (j + 1) + a)) := by
    intro j
    change A.R (A.γ ((θ₀ : UnitAddCircle) + ang (n + m) (j + 1))) = _
    have e1 : n • (θ₀ : UnitAddCircle) = ang (n + m) (a : ZMod (n + m)) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ha]
      have := ang_intCast (n + m) a
      rw [Int.cast_natCast] at this; rw [this]; rfl
    have e2 : n • ((θ₀ : UnitAddCircle) + ang (n + m) (j + 1)) = ang (n + m) (n * (j + 1) + a) := by
      rw [nsmul_add, AngleData.nsmul_ang, e1, ang_add (n + m) _ (a : ZMod (n + m)), add_comm]
    rw [A.R_γ, e2]
  have hg := GasketSystem.glued hs (ξ := fun j i => geo n ((n : ZMod (n + m)) * (j + 1) + (a : ZMod (n + m))) i + -1) fun j => by
    rw [hv, ← haddr]; exact pi_spec hs _
  refine ⟨fun s => pi hs (fun k => s k + -1), fun x => ?_, fun s => ?_, fun l => ?_, ⟨?_, ?_, fun s t e => ?_, fun s t e => ?_⟩, I, rfl, rfl, fun l x => ?_⟩
  · obtain ⟨s, hs'⟩ := pi_surjective hs x
    exact ⟨fun k => s k - -1, by simp only [sub_add_cancel]; exact hs'⟩
  · exact (congrArg Subtype.val (R_pi hs fun k => s k + -1)).symm
  · exact congrArg Subtype.val (haddr l)
  · intro x
    obtain ⟨s, hs'⟩ := pi_surjective hs x
    exact ⟨fun k => s k - -1, by simp only [sub_add_cancel]; exact hs'⟩
  · intro _ _
    exact hg.cont.comp (continuous_pi fun k => (continuous_of_discreteTopology (f := fun x : ZMod (n + m) => x + -1)).comp (continuous_apply k))
  · exact hg.step (fun k => s k + -1) (fun k => t k + -1) (by simp only [e])
  · rw [hg.glue (fun k => s k + -1) (fun k => t k + -1) (fun e' => e (add_right_cancel e'))]
    have key : ∀ (s : ℕ → ZMod (n + m)) (i : ZMod (n + m)), (sh (fun k => s k + -1) = fun k => geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m))) k + -1) ↔ sh s = geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m))) := fun s i =>
      ⟨fun e => funext fun k => add_right_cancel (congrFun e k), fun e => funext fun k => by have := congrFun e k; simp only [sh] at this ⊢; rw [this]⟩
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j + 1, hj.imp ?_ ?_⟩
      all_goals
        rintro ⟨e1, e2, e3, e4⟩
        exact ⟨by linear_combination e1, (key _ _).1 e2, by linear_combination e3, (key _ _).1 e4⟩
    · rintro ⟨j, hj⟩
      refine ⟨j - 1, ?_⟩
      rw [sub_add_cancel]
      refine hj.imp ?_ ?_
      all_goals
        rintro ⟨e1, e2, e3, e4⟩
        exact ⟨by linear_combination e1, (key _ _).2 e2, by linear_combination e3, (key _ _).2 e4⟩
  · constructor
    · rintro ⟨s, rfl, rfl⟩
      beta_reduce
      rw [pi_scons]
      exact ⟨_, (pi hs (sh fun k => s k + -1)).2, by rw [← sub_eq_add_neg]; rfl⟩
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨t, ht⟩ := pi_surjective hs ⟨y, hy⟩
      refine ⟨fun k => scons (l - 1) t k - -1, by simp only [scons]; ring, Subtype.ext ?_⟩
      simp only [sub_add_cancel]
      rw [pi_scons, ← hyx]
      change I.g (l - 1) ((pi hs t : Julia lam n m) : Sph) = _
      rw [ht]

/-- **Two codes of the same space** (Lemma 8.10(b)): in the situation of `juliacode` let `Y` be coded with the pairs `p i (i+a)^∞`, `p (i+1) (i+1-(n-a))^∞`. Then there is a homeomorphism
`h : J → Y` which maps the point with the sequence `s` to the point with the sequence `us`. -/
theorem twocodes {Y : Type*} [TopologicalSpace Y] [T2Space Y] {π' : (ℕ → ZMod (n + m)) → Y} {a : ZMod (n + m)} (h' : Glued (tailA a) (tailB ((n : ZMod (n + m)) - a)) π')
    {J : Type*} [TopologicalSpace J] [T2Space J] [CompactSpace J] {π₀ : (ℕ → ZMod (n + m)) → J}
    (h : Glued (fun i => geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) (fun i => geo n ((n : ZMod (n + m)) * i + (a : ZMod (n + m)))) π₀) : ∃ f : J ≃ₜ Y, ∀ s, f (π₀ s) = π' (recode (n : ZMod (n + m)) s) := by
  have tg : ∀ (c l : ZMod (n + m)), twist (phiN n 0) c (geo n l) = fun _ => l + c := fun c l => by
    funext k
    have := twist_geo n (0 : ZMod (n + m)) l c k
    simp only [zero_add] at this; exact this
  obtain ⟨f, hf⟩ := h.homeo (phiN n 0) h' (fun j c => by rw [tg]; funext k; simp only [phiN, tailA]; ring) (fun j c => by rw [tg]; funext k; simp only [phiN, tailB]; ring) 0
  exact ⟨f, fun s => by rw [hf]; congr 1; funext k; exact (straight n).1 s k⟩

/-- **`N`-gaskets** (Proposition 8.12) -/
theorem julia_gasket (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) (h : IsMS lam n m)
    {Φ : ℂ → Sph} (D : HolCoord lam n m Φ) (hv : ∀ c ∈ Crit lam n m, ∃ l : ℕ, R lam n m c = omega (n + m) ^ l * gam Φ 0) :
    ∃ (θ₀ : ℝ) (a : ℕ), θ₀ ∈ Ioo (0 : ℝ) (1 / (n + m : ℕ)) ∧ gam Φ θ₀ ∈ Crit lam n m ∧ (n : ℝ) * θ₀ = a / (n + m : ℕ) ∧ 0 < a ∧ a < n ∧
      ∀ (F : Type) [MetricSpace F] [CompactSpace F] (ψ : ZMod (n + m) → F → F) (y : ZMod (n + m) → F),
        IsNGasket ((n : ZMod (n + m)) - (a : ZMod (n + m))) (a : ZMod (n + m)) ψ y → Nonempty (Julia lam n m ≃ₜ F) := by
  obtain ⟨θ₀, a, h0, hc, ha, a1, a2, -⟩ := prop_8_12_values hS hM hNI hlam hn hm h D hv
  obtain ⟨π₀, -, -, -, hg, -⟩ := juliacode hS hM hNI hlam hn hm h D.toDiscCoord h0 hc ha
  refine ⟨θ₀, a, h0, hc, ha, a1, a2, fun F _ _ ψ y hF => ?_⟩
  obtain ⟨π', -, h'⟩ := hF.glued
  have : CompactSpace (Julia lam n m) := isCompact_iff_compactSpace.1 (isClosed_frontier.isCompact)
  obtain ⟨f, -⟩ := twocodes h' hg
  exact ⟨f⟩

/-- the last sentence of Proposition 8.12: the real map -/
theorem julia_gasket_real {q m : ℕ} [NeZero (2 * q + m)] (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hq : 1 ≤ q) (hm : 1 ≤ m)
    {F : Type*} [MetricSpace F] [CompactSpace F] {ψ : ZMod (2 * q + m) → F → F} {y : ZMod (2 * q + m) → F}
    (hF : IsNGasket (q : ZMod (2 * q + m)) (q : ZMod (2 * q + m)) ψ y) : Nonempty (Julia (lamstar (2 * q) m (by omega) hm : ℂ) (2 * q) m ≃ₜ F) :=
  prop_8_12_real hB hS hM hNI hq hm hF

theorem julia_gasket_values (hS : Schoenflies) (hlam : lam ≠ 0) (hn : 2 ≤ n) (hm : 1 ≤ m) {Φ : ℂ → Sph} (D : DiscCoord lam n m Φ) {θ₀ : ℝ}
    (h0 : 0 < θ₀) (hc : gam Φ θ₀ ∈ Crit lam n m) :
    (∀ c ∈ Crit lam n m, ∃ l : ℕ, R lam n m c = omega (n + m) ^ l * gam Φ 0) ↔ ∃ a : ℕ, (n : ℝ) * θ₀ = a / (n + m : ℕ) := values_iff hS hlam hn hm D h0 hc

/-- **Theorem 8.7, Block 2** (The conjugacy): the conjugacy between the real MS map and `q`. In letters `h` maps the point `π₀(s)` to `|us|`, where `π₀` is the code of `juliacode`: it is
surjective, `R(π₀(s)) = π₀(Ss)`, and the points `π₀(s)` with `s_0 = l` form the piece `J_{l-1}`. (The proof is the one of `theorem_8_7_b`, the statement keeps the formula.) -/
theorem theorem_8_7_block2 (hB : Boettcher) (hS : Schoenflies) (hM : Mane) (hNI : NoIndifferent) (hN : 3 ≤ n + m) (h4 : ¬ 4 ∣ n + m)
    (hn : n = 2 * ((n + m) / 4 + 1)) (hn2 : 2 ≤ n) (hm : 1 ≤ m) {q : PN (n + m) → PN (n + m)}
    (hq : ∀ (i : ZMod (n + m)) (z : PN (n + m)), (q ⟨fN (rP (n + m)) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod (n + m)) - 1) * i) * z) :
    let lam : ℂ := lamstar n m (by omega) hm
    ∃ (h : Julia lam n m ≃ₜ PN (n + m)) (Φ : ℂ → Sph) (p : ℝ) (I : Input lam n m) (π₀ : (ℕ → ZMod (n + m)) → Julia lam n m),
      HolCoord lam n m Φ ∧ 1 < p ∧ R lam n m p = p ∧ gam Φ 0 = p ∧ I.γ = gam Φ ∧ I.θ₀ = 1 / (2 * (n + m : ℕ)) ∧
      (∀ l : ZMod (n + m), gam Φ (((1 / (2 * (n + m : ℕ)) : ℝ) : UnitAddCircle) + ang (n + m) l) ∈ Crit lam n m) ∧
      (∀ x y : Julia lam n m, (y : Sph) = Rhat lam n m x → h y = q (h x)) ∧
      (∀ (l : ZMod (n + m)) (x : Julia lam n m), (x : Sph) = ((vx l * p : ℂ) : Sph) → (h x : ℂ) = vx l) ∧
      (∀ (l : ZMod (n + m)) (x : Julia lam n m), (x : Sph) = gam Φ (((1 / (2 * (n + m : ℕ)) : ℝ) : UnitAddCircle) + ang (n + m) l) →
        fN (rP (n + m)) l '' PN (n + m) ∩ fN (rP (n + m)) (l + 1) '' PN (n + m) = {(h x : ℂ)}) ∧
      (∀ l : ZMod (n + m), (fun x => (h x : ℂ)) '' {x | (x : Sph) ∈ I.g (l - 1) '' Julia lam n m} = fN (rP (n + m)) l '' PN (n + m)) ∧
      (Surjective π₀ ∧ (∀ s, (π₀ (sh s) : Sph) = Rhat lam n m (π₀ s)) ∧ ∀ (l : ZMod (n + m)) (x : Julia lam n m), (∃ s, s 0 = l ∧ π₀ s = x) ↔ (x : Sph) ∈ I.g (l - 1) '' Julia lam n m) ∧
      ∀ s, (h (π₀ s) : ℂ) = pgt (rP (n + m)) (recode (n : ZMod (n + m)) s) := by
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
  refine ⟨h, Φ, p, I, π₀, E, hp, hRp, hγ0, hI1, hI2, fun l => (D.crit_iff hlam hn2 hm hc _).2 ⟨l, rfl⟩, fun x y hxy => ?_, fun l x hx => ?_, fun l x hx => ?_, fun l => ?_, ⟨h1, h2, hI3⟩, fun s => ?_⟩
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
  · rw [h3]
    change pgt _ _ = _
    congr 1; funext k; exact (straight _).1 s k

/-- in letters: `q|us| = |u(σs)|`, where `σ` is the shift -/
theorem theorem_8_7_block2_letters {N : ℕ} [NeZero N] (hN : 3 ≤ N) (n : ℕ) {q : PN N → PN N}
    (hq : ∀ (i : ZMod N) (z : PN N), (q ⟨fN (rP N) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod N) - 1) * i) * z) (s : ℕ → ZMod N) :
    (q ⟨pgt (rP N) (recode (n : ZMod N) s), _, rfl⟩ : ℂ) = pgt (rP N) (recode (n : ZMod N) (sh s)) := by
  rw [q_pt hN hq]; congr 1; funext k
  have := congrFun ((straight (N := N) n).2.2.2.2.2.2 s) k
  rw [this]; simp [recode]

end Julia

/-! ### Distances -/

section Metric
variable {N : ℕ} [NeZero N]

/-- **Theorem 8.7, Block 3** (Curves to a vertex) -/
theorem theorem_8_7_block3 (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) : ∃ C > (0 : ℝ), ∀ (l : ZMod N), ∀ z ∈ PN N, BT N z (vx l) (C * dist z (vx l)) := turning_vertex hN h4

/-- **Lemma 8.8, Block 6** (Distances in neighbouring pieces) -/
theorem lemma_8_8_block6 (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) : ∃ ε > (0 : ℝ), ∀ s t : ℕ → ZMod N, t 0 = s 0 + 1 →
    ε * (dist (pgt (rP N) s) (xN N (s 0)) + dist (pgt (rP N) t) (xN N (s 0))) ≤ dist (pgt (rP N) s) (pgt (rP N) t) := neighbour_estimate hN h4

/-- **Theorem 8.7, Block 4** (Bounded turning) -/
theorem theorem_8_7_block4 (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) : BoundedTurning (PN N) := PN_boundedTurning hN h4

end Metric

/-- **Theorem 8.7, Block 5** (Quasisymmetry): every conjugacy between the real MS map on its Julia set and `q`, in particular the one of `theorem_8_7_block2`, is quasisymmetric. -/
theorem theorem_8_7_block5 (hERS : ERSMS) {n m : ℕ} [NeZero (n + m)] (hN : 3 ≤ n + m) (h4 : ¬ 4 ∣ n + m)
    (hn : n = 2 * ((n + m) / 4 + 1)) (hn2 : 2 ≤ n) (hm : 1 ≤ m) {q : PN (n + m) → PN (n + m)} (hqc : Continuous q)
    (hq : ∀ (i : ZMod (n + m)) (z : PN (n + m)), (q ⟨fN (rP (n + m)) i z, fN_mem hN i z.2⟩ : ℂ) = vx (((n : ZMod (n + m)) - 1) * i) * z)
    (h : JC ((lamstar n m (by omega) hm : ℝ) : ℂ) n m ≃ₜ PN (n + m))
    (hh : ∀ x y : JC ((lamstar n m (by omega) hm : ℝ) : ℂ) n m, ((y : ℂ) : Sph) = Rhat (lamstar n m (by omega) hm : ℂ) n m ((x : ℂ) : Sph) → h y = q (h x)) : QuasiSym h :=
  theorem_8_7_c hERS hN h4 hn hn2 hm hqc hq h hh

end Gasket.BlocksPoly
