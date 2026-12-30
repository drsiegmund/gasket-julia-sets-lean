/-
Steps of the reasons in Sections 7 and 8 of the article.
The names say which block or paragraph of the article the step belongs to.
-/
import Gasket.BlocksReasons
import Gasket.BlocksHomeo
import Gasket.BlocksReal

open Set Topology Filter Function

namespace Gasket.StepsModel

/-! ### Section 7 -/

/-- "Extension to the sphere": if `R(Z) ⊆ Z`, the sets `Z_k = R^{-k}(Z)` increase; so a point outside `Z_k` has its first `k + 1` iterates outside `Z` -/
theorem letters_out {X : Type*} {R : X → X} {Z : Set X} (h : MapsTo R Z Z) {k : ℕ} {x : X} (hx : R^[k] x ∉ Z) {i : ℕ} (hi : i ≤ k) : R^[i] x ∉ Z :=
  fun hZ => hx (by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm, iterate_add_apply]
    exact (h.iterate t) hZ)

/-- "The conjugacy on `B̄ ∪ T̄`": two continuous maps on the closed sets `A`, `B` which agree on `A ∩ B` define together a continuous map on `A ∪ B`; it is
injective if both are and if the images meet only in the image of `A ∩ B` -/
theorem begin_glue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {f g : X → Y}
    (hf : ContinuousOn f A) (hg : ContinuousOn g B) (h : ∀ x ∈ A ∩ B, f x = g x) (fi : InjOn f A) (gi : InjOn g B)
    (hi : f '' A ∩ g '' B ⊆ f '' (A ∩ B)) :
    ∃ F : X → Y, EqOn F f A ∧ EqOn F g B ∧ ContinuousOn F (A ∪ B) ∧ InjOn F (A ∪ B) := by
  classical
  have e1 : EqOn (A.piecewise f g) f A := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have e2 : EqOn (A.piecewise f g) g B := fun x hx => by
    by_cases hA' : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hA', h x ⟨hA', hx⟩]
    · exact piecewise_eq_of_notMem _ _ _ hA'
  have cross : ∀ x ∈ A, ∀ y ∈ B, f x = g y → x = y := fun x hx y hy hxy => by
    obtain ⟨z, ⟨hzA, hzB⟩, hz⟩ := hi ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy.symm⟩⟩
    have h1 : z = x := fi hzA hx hz
    subst h1
    exact gi hzB hy (by rw [← h z ⟨hzA, hzB⟩, hxy])
  refine ⟨_, e1, e2, (hf.congr e1).union_of_isClosed (hg.congr e2) hA hB, ?_⟩
  rintro x (hx | hx) y (hy | hy) hxy
  · rw [e1 hx, e1 hy] at hxy; exact fi hx hy hxy
  · rw [e1 hx, e2 hy] at hxy; exact cross x hx y hy hxy
  · rw [e2 hx, e1 hy] at hxy; exact (cross y hy x hx hxy.symm).symm
  · rw [e2 hx, e2 hy] at hxy; exact gi hx hy hxy

/-- Paragraph on Gao, Yang and Zeng: `η^N = 1` if `c^N = μ` and `(ηc)^N = μ` -/
theorem gyz_root {N : ℕ} {η c μ : ℂ} (hμ : μ ≠ 0) (h1 : c ^ N = μ) (h2 : (η * c) ^ N = μ) : η ^ N = 1 := by
  rw [mul_pow, h1] at h2
  exact mul_right_cancel₀ hμ (by rw [h2, one_mul])

/-- the same paragraph, the order argument. An increasing map `φ` of the line which fixes `0` and permutes the multiples of `1/M` fixes each of them -/
theorem gyz_fix {M : ℕ} (hM : 0 < M) {φ : ℝ → ℝ} (hφ : StrictMono φ) (h0 : φ 0 = 0) (h1 : ∀ k : ℤ, ∃ l : ℤ, φ (k / M) = l / M)
    (h2 : ∀ l : ℤ, ∃ k : ℤ, φ (k / M) = l / M) (k : ℤ) : φ (k / M) = k / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  choose σ hσ using h1
  have mono : StrictMono σ := fun a b hab => by
    have h3 : φ (a / M) < φ (b / M) := hφ (div_lt_div_of_pos_right (by exact_mod_cast hab) hM')
    rw [hσ, hσ] at h3
    exact_mod_cast (div_lt_div_iff_of_pos_right hM').1 h3
  have surj : Surjective σ := fun l => by
    obtain ⟨k, hk⟩ := h2 l
    refine ⟨k, ?_⟩
    rw [hσ] at hk
    exact_mod_cast (div_left_inj' hM'.ne').1 hk
  have z : σ 0 = 0 := by
    have := hσ 0
    rw [Int.cast_zero, zero_div, h0] at this
    have h4 : (σ 0 : ℝ) = 0 := by
      have h5 := this.symm
      rwa [div_eq_zero_iff, or_iff_left hM'.ne'] at h5
    exact_mod_cast h4
  have succ : ∀ k, σ (k + 1) = σ k + 1 := fun k => by
    obtain ⟨j, hj⟩ := surj (σ k + 1)
    have a : k < j := mono.lt_iff_lt.1 (by omega)
    have b := mono.monotone (show k + 1 ≤ j by omega)
    have c := mono (show k < k + 1 by omega)
    omega
  have : σ k = k := by
    induction k using Int.induction_on with
    | zero => exact z
    | succ i ih => rw [succ, ih]
    | pred i ih => have := succ (-(i : ℤ) - 1); rw [sub_add_cancel, ih] at this; omega
  rw [hσ, this]

/-- the same paragraph: if this holds for all `M = n^k`, then `φ` is the identity, because these points are dense -/
theorem gyz_dense {n : ℕ} (hn : 2 ≤ n) {φ : ℝ → ℝ} (hc : Continuous φ) (h : ∀ (k : ℕ) (l : ℤ), φ (l / (n ^ k : ℕ)) = l / (n ^ k : ℕ)) (x : ℝ) :
    φ x = x := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  let s : ℕ → ℝ := fun k => (⌊x * (n ^ k : ℕ)⌋ : ℤ) / (n ^ k : ℕ)
  have hs : Tendsto s atTop (𝓝 x) := by
    have h1 : Tendsto (fun k : ℕ => x - ((n : ℝ)⁻¹) ^ k) atTop (𝓝 x) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ n)) (inv_lt_one_of_one_lt₀ hn')
      simpa using tendsto_const_nhds.sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_) fun k => ?_
    · have hp : (0 : ℝ) < (n ^ k : ℕ) := by positivity
      have := Int.lt_floor_add_one (x * (n ^ k : ℕ))
      change x - ((n : ℝ)⁻¹) ^ k ≤ _
      rw [inv_pow, show ((n : ℝ) ^ k) = ((n ^ k : ℕ) : ℝ) by push_cast; rfl, le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
      linarith
    · have hp : (0 : ℝ) < (n ^ k : ℕ) := by positivity
      exact (div_le_iff₀ hp).2 (Int.floor_le _)
  exact tendsto_nhds_unique ((hc.tendsto x).comp hs) (hs.congr fun k => (h k _).symm)

/-- the same paragraph and Lemma 7.3 (Symmetries of the parameter plane): a shift by `s` with `(n-1)s = 0` does not change `κ = N(n-1)θ₀` -/
theorem kappa_shift (N n : ℕ) {θ s : UnitAddCircle} (hs : (n - 1) • s = 0) : (N * (n - 1)) • (θ + s) = (N * (n - 1)) • θ := by
  rw [smul_add, mul_smul N (n - 1) s, hs, smul_zero, add_zero]

/-- Example "ushikicode": another choice of `θ₀` shifts all letters by a constant: `θ ∈ (θ_l, θ_{l+1})` with `θ₀ + a/N` in place of `θ₀` -/
theorem shift_letters {N : ℕ} (t θ₀ : ℝ) (a l : ℤ) :
    (θ₀ + a / N + l / N < t ∧ t < θ₀ + a / N + (l + 1) / N) ↔ (θ₀ + ((l + a : ℤ) : ℝ) / N < t ∧ t < θ₀ + (((l + a : ℤ) : ℝ) + 1) / N) := by
  have e1 : θ₀ + a / N + l / N = θ₀ + ((l + a : ℤ) : ℝ) / N := by push_cast; ring
  have e2 : θ₀ + a / N + (l + 1) / N = θ₀ + (((l + a : ℤ) : ℝ) + 1) / N := by push_cast; ring
  rw [e1, e2]

/-- "For `κ = 1/2` the number `n` is even": otherwise `n κ + κ = (n+1)/2` would be an integer -/
theorem half_even {n : ℕ} (h : ¬ ∃ k : ℤ, (n : ℝ) * (1 / 2) + 1 / 2 = k) : Even n := by
  by_contra ho
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 ho
  exact h ⟨k + 1, by push_cast; ring⟩

/-- Lemma 7.3 (Symmetries of the parameter plane), models: `N(n^k-1)θ₀ = E_k κ` with `E_k = 1 + n + ⋯ + n^{k-1}` -/
theorem model_E {N n k : ℕ} (hn : 1 ≤ n) (θ : UnitAddCircle) :
    (N * (n ^ k - 1)) • θ = (∑ i ∈ Finset.range k, n ^ i) • ((N * (n - 1)) • θ) := by
  rw [← mul_smul]
  congr 1
  have h : (∑ i ∈ Finset.range k, n ^ i) * (n - 1) = n ^ k - 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := geom_sum_mul_add a k
    simp only [Nat.add_sub_cancel]; omega
  rw [← h]; ring

/-! ### Section 8 -/

/-- Lemma "A criterion": the product of the multipliers. If `M'^q = M^{q'}`, `M > 1`, `M' ≥ 0`, `q' ≥ 1`, then `M' > 1` -/
theorem pcf_mult {M M' : ℝ} {q q' : ℕ} (hM : 1 < M) (hM' : 0 ≤ M') (hq' : q' ≠ 0) (h : M' ^ q = M ^ q') : 1 < M' := by
  by_contra hc
  have h1 : M' ^ q ≤ 1 := pow_le_one₀ hM' (not_lt.1 hc)
  have h2 := one_lt_pow₀ hM hq'
  linarith

/-- the example after the lemma: the critical points of `z² - (3/16) z⁻²` satisfy `z⁴ = -3/16`; two steps later they are at `-1/2` -/
theorem example_orbit {z : ℂ} (hz : z ^ 4 = -3 / 16) : R (-3 / 16) 2 2 z = 2 * z ^ 2 ∧ R (-3 / 16) 2 2 (2 * z ^ 2) = -1 / 2 ∧
    R (-3 / 16) 2 2 (-1 / 2) = -1 / 2 := by
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  refine ⟨?_, ?_, ?_⟩
  · rw [R]; field_simp; linear_combination -16 * hz
  · rw [R, mul_pow, ← pow_mul, show 2 * 2 = 4 from rfl, hz]; norm_num
  · rw [R]; norm_num

/-- the multiplier of the fixed point `-1/2` is `-4` -/
theorem example_mult : HasDerivAt (R (-3 / 16) 2 2) (-4) (-1 / 2 : ℂ) := by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + -3 / 16 / z ^ 2) (((2 : ℕ) : ℂ) * (-1 / 2) ^ (2 - 1) +
      (0 * (-1 / 2) ^ 2 - -3 / 16 * (((2 : ℕ) : ℂ) * (-1 / 2) ^ (2 - 1))) / ((-1 / 2) ^ 2) ^ 2) (-1 / 2) :=
    (hasDerivAt_pow 2 _).add ((hasDerivAt_const _ _).div (hasDerivAt_pow 2 _) (by norm_num))
  have e : R (-3 / 16) 2 2 = fun z : ℂ => z ^ 2 + -3 / 16 / z ^ 2 := rfl
  rw [e]
  exact h.congr_deriv (by norm_num)

/-- "Critical values and the fixed point `p₊`": the function `f(y) = m y^N - N y^m - n` has the derivative `m N y^{m-1} (y^n - 1)` -/
theorem equation_deriv {n m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (m : ℝ) * y ^ (n + m) - (n + m) * y ^ m - n) (m * (n + m) * y ^ (m - 1) * (y ^ n - 1)) y := by
  have h := (((hasDerivAt_pow (n + m) y).const_mul (m : ℝ)).sub ((hasDerivAt_pow m y).const_mul ((n : ℝ) + m))).sub_const (n : ℝ)
  refine h.congr_deriv ?_
  rw [show n + m - 1 = (m - 1) + n by omega, pow_add]; push_cast; ring

/-- "Critical values and the fixed point `p₊`": the substitution `y = (N/m) b^{n-1}`, `x = y b`, `ℓ = (n/m) b^N`: the fixed point equation `x^{m+1}(x^{n-1}-1) = ℓ` becomes `y^m (m y^n - N) = n` -/
theorem equation_subst {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {b : ℝ} (hb : 0 < b) {y x l : ℝ} (hy : y = (n + m) / m * b ^ (n - 1)) (hx : x = y * b)
    (hl : l = n / m * b ^ (n + m)) : x ^ (m + 1) * (x ^ (n - 1) - 1) = l ↔ y ^ m * (m * y ^ n - (n + m)) = n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < n + m := by positivity
  have hy0 : 0 < y := by rw [hy]; positivity
  have hbn : b ^ (n - 1) = m / (n + m) * y := by rw [hy]; field_simp
  have e1 : x ^ (n - 1) = m / (n + m) * y ^ n := by
    rw [hx, mul_pow, hbn]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + k - 1 = k + 1 by omega, show 2 + k = (k + 1) + 1 by omega, pow_succ y (k + 1)]; ring
  have e2 : l = n / (n + m) * y * b ^ (m + 1) := by
    rw [hl, show n + m = (n - 1) + (m + 1) by omega, pow_add, hbn]; field_simp
  rw [e1, e2, hx, mul_pow]
  have hb' : (0 : ℝ) < b ^ (m + 1) := by positivity
  have hyN : (0 : ℝ) < y / (n + m) := by positivity
  have key : y ^ (m + 1) * b ^ (m + 1) * (m / (n + m) * y ^ n - 1) - n / (n + m) * y * b ^ (m + 1) =
      (y ^ m * (m * y ^ n - (n + m)) - n) * (y / (n + m) * b ^ (m + 1)) := by
    rw [pow_succ y m]; field_simp
  constructor
  · intro h
    have h3 : (y ^ m * (m * y ^ n - (n + m)) - n) * (y / (n + m) * b ^ (m + 1)) = 0 := by rw [← key, h, sub_self]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 (by positivity)
  · intro h
    rw [← sub_eq_zero, key, h, sub_self, zero_mul]

/-- "Closed forms": `u³ - 3u - 2 = (u - 2)(u + 1)²`, and the only positive solution is `2`; `u² = 2u + 1` has the positive solution `1 + √2` -/
theorem closed_roots {u : ℝ} (hu : 0 < u) : (u ^ 3 = 3 * u + 2 ↔ u = 2) ∧ (u ^ 2 = 2 * u + 1 ↔ u = 1 + √2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 := Real.sqrt_nonneg 2
  refine ⟨⟨fun h => ?_, by rintro rfl; norm_num⟩, ⟨fun h => ?_, by rintro rfl; ring_nf; rw [h2]; ring⟩⟩
  · have : (u - 2) * (u + 1) ^ 2 = 0 := by ring_nf; linarith [h]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · have := pow_pos (by linarith : (0 : ℝ) < u + 1) 2; linarith
  · have : (u - 1 - √2) * (u - 1 + √2) = 0 := by ring_nf; rw [h2]; linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith

/-- "Distances in neighbouring pieces": from `ε |w - v| ≤ M - H(w)` on `𝒫` to `ε |z₀ - x₀| ≤ -H(z₀)` with `z₀ = f₀(w)`, `x₀ = f₀(v)`: multiply by `r` -/
theorem angle_scale {r ε M : ℝ} (hr : 0 < r) {f : ℂ → ℂ} {H : ℂ → ℝ} (hf : ∀ w v, ‖f w - f v‖ = r * ‖w - v‖) (hH : ∀ w, H (f w) = -(r * (M - H w)))
    {w v : ℂ} (h : ε * ‖w - v‖ ≤ M - H w) : ε * ‖f w - f v‖ ≤ -H (f w) := by
  rw [hf, hH, neg_neg]
  calc ε * (r * ‖w - v‖) = r * (ε * ‖w - v‖) := by ring
    _ ≤ r * (M - H w) := mul_le_mul_of_nonneg_left h hr.le

/-- "Distances in neighbouring pieces": the two inequalities added -/
theorem angle_add {ε : ℝ} {H : ℂ → ℝ} (hH : ∀ z w, H z - H w ≤ ‖z - w‖) {z₀ z₁ x : ℂ} (h0 : ε * ‖z₀ - x‖ ≤ -H z₀) (h1 : ε * ‖z₁ - x‖ ≤ H z₁) :
    ε * (‖z₀ - x‖ + ‖z₁ - x‖) ≤ ‖z₀ - z₁‖ := by
  have := hH z₁ z₀
  rw [norm_sub_rev z₁ z₀] at this
  linarith [mul_add ε ‖z₀ - x‖ ‖z₁ - x‖]

/-- "Bounded turning": finitely many pairs of disjoint compact pieces have a common positive distance -/
theorem turning_dist {X ι : Type*} [MetricSpace X] [Finite ι] {Y Z : ι → Set X} (hY : ∀ i, IsCompact (Y i)) (hZ : ∀ i, IsClosed (Z i))
    (h : ∀ i, Disjoint (Y i) (Z i)) : ∃ d > 0, ∀ i, ∀ y ∈ Y i, ∀ z ∈ Z i, d ≤ dist y z := by
  have h1 : ∀ i, ∃ d > 0, ∀ y ∈ Y i, ∀ z ∈ Z i, d ≤ dist y z := fun i => by
    obtain ⟨r, hr, h2⟩ := Metric.exists_pos_forall_lt_edist (hY i) (hZ i) (h i)
    refine ⟨r, by exact_mod_cast hr, fun y hy z hz => ?_⟩
    have := h2 y hy z hz
    rw [edist_nndist] at this
    have h3 : r < nndist y z := by exact_mod_cast this
    rw [dist_nndist]; exact_mod_cast h3.le
  choose d hd h2 using h1
  rcases isEmpty_or_nonempty ι with hi | hi
  · exact ⟨1, one_pos, fun i => (hi.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min d
    exact ⟨d i₀, hd i₀, fun i y hy z hz => (hi₀ i).trans (h2 i y hy z hz)⟩

/-- "Curves to a vertex": no constant sequence occurs in a pair, because `0 < k < N`: `i (i+k)^∞` is not constant -/
theorem curves_const {N k : ℕ} (hk : 0 < k) (hkN : k < N) (i : ZMod N) : i ≠ i + (k : ZMod N) ∧ i + 1 ≠ i + 1 - (k : ZMod N) := by
  have h : (k : ZMod N) ≠ 0 := fun h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  exact ⟨fun e => h (by linear_combination -e), fun e => h (by linear_combination e)⟩

/-- "Pieces which are not neighbours": `0 < 2k < N` for `k = ⌊N/4⌋ + 1` and `4 ∤ N`, `N ≥ 3`, and `4k - N ∈ {1, 2, 3}` -/
theorem contacts_k {N : ℕ} (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) : 0 < 2 * (N / 4 + 1) ∧ 2 * (N / 4 + 1) < N ∧ 1 ≤ 4 * (N / 4 + 1) - N ∧
    4 * (N / 4 + 1) - N ≤ 3 := by omega

end Gasket.StepsModel
