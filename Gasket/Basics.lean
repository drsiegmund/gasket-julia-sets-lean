import Gasket.Angles
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Section 2: the family, its symmetry, its critical points, no critical relations
-/

namespace Gasket

open Complex

variable {lam : ℂ} {n m : ℕ}

theorem omega_ne_zero (N : ℕ) : omega N ≠ 0 := exp_ne_zero _

theorem omega_pow_self {N : ℕ} (hN : N ≠ 0) : omega N ^ N = 1 := (omega_prim hN).pow_eq_one

/-- (2.1): `R(uz) = uⁿ R(z)` for every `N`-th root of unity `u`, `N = n + m`; in particular for `u = ω`. -/
theorem R_rot {u : ℂ} (hu0 : u ≠ 0) (hu : u ^ (n + m) = 1) (z : ℂ) :
    R lam n m (u * z) = u ^ n * R lam n m z := by
  have h : u ^ n * u ^ m = 1 := by rw [← pow_add, hu]
  have hum : u ^ m ≠ 0 := pow_ne_zero _ hu0
  have e : lam / (u ^ m * z ^ m) = u ^ n * (lam / z ^ m) := by
    rw [mul_comm (u ^ m), ← div_div, div_eq_iff hum]
    linear_combination (-(lam / z ^ m)) * h
  unfold R
  rw [mul_pow, mul_pow, e]; ring

/-- The set of free critical points, (2.2): the solutions of `c^N = m lam / n`. -/
def Crit (lam : ℂ) (n m : ℕ) : Set ℂ := {c | c ^ (n + m) = m * lam / n}

theorem crit_ne_zero (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc : c ∈ Crit lam n m) : c ≠ 0 := by
  rintro rfl
  have h : (0 : ℂ) ^ (n + m) = m * lam / n := hc
  rw [zero_pow (by omega)] at h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  exact (div_ne_zero (mul_ne_zero hm' hlam) hn') h.symm

theorem hasDerivAt_R {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (R lam n m) (n * z ^ (n - 1) - m * lam * z ^ (-(m : ℤ) - 1)) z := by
  have h1 := hasDerivAt_pow n z
  have h2 := (hasDerivAt_zpow (-(m : ℤ)) z (Or.inl hz)).const_mul lam
  have h := h1.add h2
  have e : (fun w : ℂ => w ^ n + lam * w ^ (-(m : ℤ))) = R lam n m := by
    funext w; unfold R; rw [zpow_neg, zpow_natCast]; rfl
  have h' : HasDerivAt (fun w : ℂ => w ^ n + lam * w ^ (-(m : ℤ)))
    (n * z ^ (n - 1) + lam * (((-(m : ℤ) : ℤ) : ℂ) * z ^ (-(m : ℤ) - 1))) z := h
  rw [e] at h'
  convert h' using 1
  push_cast; ring

/-- (2.2): the critical points of `R` in `ℂ ∖ {0}` are exactly the solutions of `c^N = m lam / n`. -/
theorem deriv_eq_zero_iff (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    deriv (R lam n m) z = 0 ↔ z ∈ Crit lam n m := by
  rw [(hasDerivAt_R hz).deriv]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hz1 : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hz
  have e : z ^ (-(m : ℤ) - 1) = (z ^ (m + 1))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
  have e2 : z ^ (n - 1) * z ^ (m + 1) = z ^ (n + m) := by
    rw [← pow_add]; congr 1; omega
  change _ ↔ z ^ (n + m) = m * lam / n
  rw [e, sub_eq_zero, ← div_eq_mul_inv, eq_div_iff hz1, mul_assoc, e2, eq_div_iff hn', mul_comm]

/-- The free critical points are simple: `R''(c) = n N c^(n-2) ≠ 0`. -/
theorem second_deriv (hn : 2 ≤ n) {c : ℂ} (hc0 : c ≠ 0) (hc : c ∈ Crit lam n m) :
    deriv (deriv (R lam n m)) c = n * (n + m : ℕ) * c ^ (n - 2) ∧ deriv (deriv (R lam n m)) c ≠ 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have key : deriv (deriv (R lam n m)) c = n * (n + m : ℕ) * c ^ (n - 2) := by
    have hev : deriv (R lam n m) =ᶠ[nhds c] fun z => n * z ^ (n - 1) - m * lam * z ^ (-(m : ℤ) - 1) := by
      filter_upwards [isOpen_ne.mem_nhds hc0] with z hz using (hasDerivAt_R hz).deriv
    rw [hev.deriv_eq]
    have h1 := (hasDerivAt_pow (n - 1) c).const_mul (n : ℂ)
    have h2 := (hasDerivAt_zpow (-(m : ℤ) - 1) c (Or.inl hc0)).const_mul (m * lam)
    have h3 := (h1.sub h2).deriv
    have h3' : deriv (fun z : ℂ => n * z ^ (n - 1) - m * lam * z ^ (-(m : ℤ) - 1)) c = _ := h3
    rw [h3']
    have hc' : m * lam = n * c ^ (n + m) := by
      have : c ^ (n + m) = m * lam / n := hc
      rw [this]; field_simp
    have e : c ^ (n + m) * c ^ (-(m : ℤ) - 1 - 1) = c ^ (n - 2) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hc0]; congr 1; omega
    have e3 : n - 1 - 1 = n - 2 := by omega
    rw [e3, hc', Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    linear_combination (n : ℂ) * (m + 1) * e
  refine ⟨key, ?_⟩
  rw [key]
  have : ((n + m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + m ≠ 0)
  exact mul_ne_zero (mul_ne_zero hn' this) (pow_ne_zero _ hc0)

/-- The critical values: `R(c) = (N/m) cⁿ`. -/
theorem crit_value (hn : 1 ≤ n) (hm : 1 ≤ m) {c : ℂ} (hc0 : c ≠ 0) (hc : c ∈ Crit lam n m) :
    R lam n m c = ((n + m : ℕ) : ℂ) / m * c ^ n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hc' : c ^ (n + m) = m * lam / n := hc
  have : lam = n / m * (c ^ n * c ^ m) := by rw [← pow_add, hc']; field_simp
  unfold R
  rw [this]
  have := pow_ne_zero m hc0
  push_cast; field_simp; ring

/-! ### The map on the sphere and Lemma 2.8 -/

open OnePoint

/-- `R` as a self-map of the Riemann sphere `ℂ ∪ {∞}`: `∞ ↦ ∞`, `0 ↦ ∞`. -/
noncomputable def Rhat (lam : ℂ) (n m : ℕ) (x : OnePoint ℂ) : OnePoint ℂ :=
  open Classical in x.elim ∞ fun z => if z = 0 then ∞ else ((R lam n m z : ℂ) : OnePoint ℂ)

@[simp] theorem Rhat_infty : Rhat lam n m ∞ = ∞ := rfl
@[simp] theorem Rhat_zero : Rhat lam n m ((0 : ℂ) : OnePoint ℂ) = ∞ := if_pos rfl
theorem Rhat_coe {z : ℂ} (hz : z ≠ 0) : Rhat lam n m (z : OnePoint ℂ) = ((R lam n m z : ℂ) : OnePoint ℂ) := if_neg hz

/-- The rotation `z ↦ uz` of the sphere. -/
def rot (u : ℂ) (x : OnePoint ℂ) : OnePoint ℂ := x.elim ∞ fun z => ((u * z : ℂ) : OnePoint ℂ)

@[simp] theorem rot_infty (u : ℂ) : rot u ∞ = ∞ := rfl
@[simp] theorem rot_coe (u z : ℂ) : rot u (z : OnePoint ℂ) = ((u * z : ℂ) : OnePoint ℂ) := rfl

theorem Rhat_rot {u : ℂ} (hu0 : u ≠ 0) (hu : u ^ (n + m) = 1) (x : OnePoint ℂ) :
    Rhat lam n m (rot u x) = rot (u ^ n) (Rhat lam n m x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    by_cases hz : z = 0
    · simp [hz]
    · rw [rot_coe, Rhat_coe (mul_ne_zero hu0 hz), Rhat_coe hz, R_rot hu0 hu, rot_coe]

/-- (2.1) for iterates: `R^k ∘ ρ = ρ^(n^k) ∘ R^k`. -/
theorem Rhat_rot_iterate {u : ℂ} (hu0 : u ≠ 0) (hu : u ^ (n + m) = 1) (k : ℕ) (x : OnePoint ℂ) :
    (Rhat lam n m)^[k] (rot u x) = rot (u ^ n ^ k) ((Rhat lam n m)^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Rhat_rot (pow_ne_zero _ hu0) (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]),
      ← pow_mul, ← pow_succ, Function.iterate_succ_apply' (Rhat lam n m) k x]

theorem crit_finite (hN : 0 < n + m) : (Crit lam n m).Finite := by
  classical
  apply Set.Finite.subset (Polynomial.nthRoots (n + m) ((m : ℂ) * lam / n)).toFinset.finite_toSet
  intro c hc
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots hN).mpr hc

/-- **Lemma 2.8** (no critical relations), algebraic core: if an iterate of `R` maps a free critical point to a free
critical point, then some free critical point is periodic. -/
theorem periodic_crit_of_relation (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m) {c c' : ℂ}
    (hc : c ∈ Crit lam n m) (hc' : c' ∈ Crit lam n m) {k : ℕ} (hk : 1 ≤ k)
    (h : (Rhat lam n m)^[k] (c : OnePoint ℂ) = (c' : OnePoint ℂ)) :
    ∃ e ∈ Crit lam n m, ∃ j ≥ 1, (Rhat lam n m)^[j] (e : OnePoint ℂ) = (e : OnePoint ℂ) := by
  have hc0 := crit_ne_zero hlam hn hm hc
  -- `R^k` maps `Crit` into itself
  have step : ∀ e ∈ Crit lam n m, ∃ e' ∈ Crit lam n m,
      (Rhat lam n m)^[k] (e : OnePoint ℂ) = (e' : OnePoint ℂ) := by
    intro e he
    have he0 := crit_ne_zero hlam hn hm he
    have hu0 : e / c ≠ 0 := div_ne_zero he0 hc0
    have hu : (e / c) ^ (n + m) = 1 := by
      have h1 : e ^ (n + m) = m * lam / n := he
      have h2 : c ^ (n + m) = m * lam / n := hc
      rw [div_pow, h1, h2, div_self]; rw [← h2]; exact pow_ne_zero _ hc0
    refine ⟨(e / c) ^ n ^ k * c', ?_, ?_⟩
    · change ((e / c) ^ n ^ k * c') ^ (n + m) = _
      rw [mul_pow, ← pow_mul, mul_comm (n ^ k), pow_mul, hu, one_pow, one_mul]; exact hc'
    · have : (e : OnePoint ℂ) = rot (e / c) (c : OnePoint ℂ) := by
        rw [rot_coe, div_mul_cancel₀ _ hc0]
      rw [this, Rhat_rot_iterate hu0 hu, h, rot_coe]
  choose! F hF1 hF2 using step
  have it : ∀ i, F^[i] c ∈ Crit lam n m := by
    intro i
    induction i with
    | zero => exact hc
    | succ i ih => rw [Function.iterate_succ_apply']; exact hF1 _ ih
  have it2 : ∀ i, ∀ e ∈ Crit lam n m, F^[i] e ∈ Crit lam n m ∧
      (Rhat lam n m)^[k * i] (e : OnePoint ℂ) = ((F^[i] e : ℂ) : OnePoint ℂ) := by
    intro i
    induction i with
    | zero => intro e he; exact ⟨he, rfl⟩
    | succ i ih =>
      intro e he
      obtain ⟨h1, h2⟩ := ih e he
      rw [Function.iterate_succ_apply']
      refine ⟨hF1 _ h1, ?_⟩
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, h2, hF2 _ h1]
  have hninj : ¬ Function.Injective (fun i => F^[i] c) := by
    intro hinj
    exact Set.infinite_of_injective_forall_mem hinj it (crit_finite (by omega))
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨i, j, hij, hne⟩ := hninj
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm (Ne.symm hne) (by omega)
  refine ⟨F^[i] c, it i, k * (j - i), Nat.mul_pos hk (by omega), ?_⟩
  rw [(it2 (j - i) _ (it i)).2, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
  exact congrArg _ hij.symm

/-- **Lemma 2.8**: if no free critical point is periodic (in the article this holds because `Crit ⊆ J` and a periodic
critical point lies in the Fatou set), then `R^k(c) ∉ Crit` for `c ∈ Crit` and `k ≥ 1`. -/
theorem no_critical_relations (hlam : lam ≠ 0) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hper : ∀ e ∈ Crit lam n m, ∀ j ≥ 1, (Rhat lam n m)^[j] (e : OnePoint ℂ) ≠ (e : OnePoint ℂ))
    {c c' : ℂ} (hc : c ∈ Crit lam n m) (hc' : c' ∈ Crit lam n m) {k : ℕ} (hk : 1 ≤ k) :
    (Rhat lam n m)^[k] (c : OnePoint ℂ) ≠ (c' : OnePoint ℂ) := by
  intro h
  obtain ⟨e, he, j, hj, h'⟩ := periodic_crit_of_relation hlam hn hm hc hc' hk h
  exact hper e he j hj h'

end Gasket
