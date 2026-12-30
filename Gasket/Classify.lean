import Gasket.Track
import Gasket.Itinerary
import Gasket.Invariants

/-!
# Theorem 4.3 of Devaney, Moreno Rocha and Siegmund (2007) for the angle data

`Itin N n C x`: the numbers `E_{i+1} C` lie in the intervals `(k, k+1)` with `k ≡ x_i` modulo `N`. Here `C = N (n-1) θ₀`, so that `κ = C` modulo `1`.
-/

namespace Gasket

open GasketSystem Set Function

/-- `x` is the itinerary which belongs to the number `C`. -/
def Itin (N n : ℕ) (C : ℝ) (x : ℕ → ZMod N) : Prop :=
  ∀ i, ∃ k : ℤ, (k : ZMod N) = x i ∧ (k : ℝ) < geo n (i + 1) * C ∧ geo n (i + 1) * C < k + 1

namespace Itin

variable {N n : ℕ} {C C' : ℝ} {x x' : ℕ → ZMod N}

theorem add_int (h : Itin N n C x) (u : ℤ) : Itin N n (C + u) fun i => x i + u * geo n (i + 1) := by
  intro i
  obtain ⟨k, h1, h2, h3⟩ := h i
  refine ⟨k + u * geo n (i + 1), by push_cast; rw [h1], ?_, ?_⟩ <;> push_cast <;> linarith

theorem neg (h : Itin N n C x) : Itin N n (-C) fun i => -x i - 1 := by
  intro i
  obtain ⟨k, h1, h2, h3⟩ := h i
  refine ⟨-k - 1, by push_cast; rw [h1], ?_, ?_⟩ <;> push_cast <;> linarith

theorem geo_step (i : ℕ) (C : ℝ) : (geo n (i + 1 + 1) : ℝ) * C = n * (geo n (i + 1) * C) + C := by
  rw [geo.eq_2 n (i + 1)]; push_cast; ring

/-- The itinerary determines `C` modulo `N`; in particular it determines `κ`. -/
theorem unique (hn : 1 ≤ n) (hnN : n < N) (h : Itin N n C x) (h' : Itin N n C' x) : ∃ z : ℤ, C' = C + N * z := by
  choose k h1 h2 h3 using h
  choose k' h1' h2' h3' using h'
  have hdvd : ∀ i, (N : ℤ) ∣ k' i - k i := fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 ((h1 i).trans (h1' i).symm)
  obtain ⟨z, hz⟩ := hdvd 0
  refine ⟨z, ?_⟩
  -- the integers `k_i` for `C` and for `C' - N z`
  have hk : ∀ i, k' i = k i + N * z * geo n (i + 1) := by
    intro i
    induction i with
    | zero => simp only [geo]; push_cast; linarith
    | succ i ih =>
      obtain ⟨q, hq⟩ := hdvd (i + 1)
      have a1 := h2 (i + 1); have a2 := h3 (i + 1); have a3 := h2' (i + 1); have a4 := h3' (i + 1)
      rw [geo_step] at a1 a2 a3 a4
      have b1 := h2 i; have b2 := h3 i; have b3 := h2' i; have b4 := h3' i
      have c1 := h2 0; have c2 := h3 0; have c3 := h2' 0; have c4 := h3' 0
      have e : geo n (0 + 1) = 1 := by simp [geo]
      rw [e, Nat.cast_one, one_mul] at c1 c2 c3 c4
      have hz' : (k' 0 : ℝ) = k 0 + N * z := by have : k' 0 = k 0 + N * z := by linarith
                                                exact_mod_cast this
      have ih' : (k' i : ℝ) = k i + N * z * geo n (i + 1) := by exact_mod_cast ih
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hnN' : (n : ℝ) + 1 ≤ N := by exact_mod_cast hnN
      have d1 := mul_lt_mul_of_pos_left b1 hn'
      have d2 := mul_lt_mul_of_pos_left b2 hn'
      have d3 := mul_lt_mul_of_pos_left b3 hn'
      have d4 := mul_lt_mul_of_pos_left b4 hn'
      rw [ih'] at d3 d4
      rw [hz'] at c3 c4
      have f1 : (k (i + 1) : ℝ) < n * (k i + 1) + k 0 + 1 := by linarith
      have f2 : (n * k i + k 0 : ℝ) < k (i + 1) + 1 := by linarith
      have f3 : (k' (i + 1) : ℝ) < n * (k i + N * z * geo n (i + 1) + 1) + (k 0 + N * z) + 1 := by linarith
      have f4 : (n * (k i + N * z * geo n (i + 1)) + (k 0 + N * z) : ℝ) < k' (i + 1) + 1 := by linarith
      have f1' : k (i + 1) < n * (k i + 1) + k 0 + 1 := by exact_mod_cast f1
      have f2' : n * k i + k 0 < k (i + 1) + 1 := by exact_mod_cast f2
      have f3' : k' (i + 1) < n * (k i + N * z * geo n (i + 1) + 1) + (k 0 + N * z) + 1 := by exact_mod_cast f3
      have f4' : n * (k i + N * z * geo n (i + 1)) + (k 0 + N * z) < k' (i + 1) + 1 := by exact_mod_cast f4
      have hnN2 : (n : ℤ) + 1 ≤ N := by exact_mod_cast hnN
      set M : ℤ := q - z * (n * geo n (i + 1) + 1) with hM
      have e1 : (N : ℤ) * M = k' (i + 1) - k (i + 1) - (n * (N * z * geo n (i + 1)) + N * z) := by rw [hM, hq]; ring
      have hN' : (0 : ℤ) < N := by omega
      have g1 : (N : ℤ) * M < N * 1 := by rw [e1]; linarith
      have g2 : (N : ℤ) * (-1) < N * M := by rw [e1]; linarith
      have g1' : M < 1 := lt_of_mul_lt_mul_left g1 hN'.le
      have g2' : -1 < M := lt_of_mul_lt_mul_left g2 hN'.le
      have h0 : M = 0 := by omega
      have : k' (i + 1) = k (i + 1) + N * q := by linarith
      rw [this, show q = z * (n * geo n (i + 1) + 1) by linarith, geo.eq_2 n (i + 1)]; push_cast; ring
  by_contra hne
  have hpos : 0 < |C' - (C + N * z)| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / |C' - (C + N * z)|)
  rw [div_lt_iff₀ hpos] at hi
  have b1 := h2 i; have b2 := h3 i; have b3 := h2' i; have b4 := h3' i
  have hk' : (k' i : ℝ) = k i + N * z * geo n (i + 1) := by exact_mod_cast hk i
  rw [hk'] at b3 b4
  have h5 : |(geo n (i + 1) : ℝ) * (C' - (C + N * z))| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [abs_mul, Nat.abs_cast] at h5
  have h6 : (i : ℝ) ≤ geo n (i + 1) := by exact_mod_cast (Nat.le_succ i).trans (le_geo hn (i + 1))
  nlinarith

/-- **The exceptional case**: if `N = 2n`, `n` is even, `x_0 = 0` and `2 x_i = n` for `i ≥ 1`, then `κ = 1/2`. -/
theorem half (hN : N = n + n) (hn : 2 ≤ n) (he : Even n) (h : Itin N n C x) (h0 : x 0 = 0) (hH : ∀ i, 1 ≤ i → 2 * x i = n) :
    ∃ z : ℤ, C = 1 / 2 + z := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- we may assume `0 < C < 1`
  obtain ⟨k0, h1, h2, h3⟩ := h 0
  have e : geo n (0 + 1) = 1 := by simp [geo]
  rw [e, Nat.cast_one, one_mul] at h2 h3
  have h' := h.add_int (-k0)
  suffices hs : C - k0 = 1 / 2 from ⟨k0, by linarith⟩
  have hk0 : ((-k0 : ℤ) : ZMod N) = 0 := by push_cast; rw [h1, h0, neg_zero]
  have h'' : Itin N n (C - k0) x := by
    intro i; obtain ⟨k, a1, a2⟩ := h' i
    refine ⟨k, by rw [a1, hk0]; ring, ?_⟩
    convert a2 using 3 <;> push_cast <;> ring
  have h2' : 0 < C - k0 := by linarith
  have h3' : C - k0 < 1 := by linarith
  generalize C - k0 = D at h'' h2' h3' ⊢
  choose k a1 a2 a3 using h''
  obtain ⟨p, hp⟩ := he
  have hN0 : ((n + n : ℕ) : ZMod N) = 0 := by rw [← hN]; exact ZMod.natCast_self N
  have hN0' : (n : ZMod N) + n = 0 := by exact_mod_cast hN0
  have hnp : (n : ZMod N) = p + p := by exact_mod_cast congrArg (Nat.cast (R := ZMod N)) hp
  -- `k_0 = 0`, and `n` divides `k_i - n/2` for `i ≥ 1`
  have b0 : k 0 = 0 := by
    have c1 := a2 0; have c2 := a3 0
    rw [e, Nat.cast_one, one_mul] at c1 c2
    have d1 : (k 0 : ℝ) < 1 := by linarith
    have d2 : (-1 : ℝ) < k 0 := by linarith
    have d1' : k 0 < 1 := by exact_mod_cast d1
    have d2' : -1 < k 0 := by exact_mod_cast d2
    omega
  have hq : ∀ i, ∃ q : ℤ, k (i + 1) = p + n * q := by
    intro i
    have c1 := hH (i + 1) (by omega)
    rw [← a1] at c1
    have c2 : ((2 * k (i + 1) - n : ℤ) : ZMod N) = 0 := by push_cast; rw [c1, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hN] at c2
    obtain ⟨q, hq⟩ := c2
    exact ⟨q, by push_cast at hq; rw [hp] at hq ⊢; push_cast at hq ⊢; linarith⟩
  -- the fractional parts satisfy a linear recursion
  let y : ℕ → ℝ := fun i => geo n (i + 1) * D - k i
  have hy : ∀ i, 0 < y i ∧ y i < 1 := fun i => ⟨by have := a2 i; change 0 < _ - _; linarith, by have := a3 i; change _ - _ < _; linarith⟩
  have hpn : (n : ℝ) = p + p := by exact_mod_cast hp
  have hrec : ∀ i, y (i + 1) = n * y i + D - p := by
    intro i
    obtain ⟨q, hq1⟩ := hq i
    obtain ⟨r, hr⟩ : ∃ r : ℤ, (n : ℤ) * k i + p - k (i + 1) = n * r := ⟨k i - q, by rw [hq1]; ring⟩
    have hr' : (n * k i + p - k (i + 1) : ℝ) = n * r := by exact_mod_cast hr
    have e1 : y (i + 1) = n * y i + D - p + n * r := by
      change (geo n (i + 1 + 1) : ℝ) * D - k (i + 1) = _
      rw [geo_step, ← hr']; change _ = n * (geo n (i + 1) * D - k i) + D - p + _; ring
    have c1 := hy i; have c2 := hy (i + 1)
    have hn0 : (0 : ℝ) < n := by linarith
    have d1 := mul_lt_mul_of_pos_left c1.2 hn0
    have d2 := mul_pos hn0 c1.1
    have f1 : (n : ℝ) * r < n * 1 := by linarith
    have f2 : (n : ℝ) * (-1) - 1 < n * r := by linarith
    have g1 : (r : ℝ) < 1 := lt_of_mul_lt_mul_left f1 hn0.le
    have g1' : r < 1 := by exact_mod_cast g1
    have f3 : (n : ℝ) * (-1) < n * r := by linarith
    have g2 : (-1 : ℝ) < r := lt_of_mul_lt_mul_left f3 hn0.le
    have g2' : -1 < r := by exact_mod_cast g2
    have : r = 0 := by omega
    rw [e1, this]; simp
  have hdiff : ∀ i, y (i + 1) - y i = n ^ i * (y 1 - y 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [hrec (i + 1), pow_succ, mul_right_comm, ← ih]; nth_rw 2 [hrec i]; ring
  have hy0 : y 0 = D := by change (geo n (0 + 1) : ℝ) * D - k 0 = D; rw [e, b0]; simp
  have hfix : y 1 - y 0 = 0 := by
    by_contra hne
    have hpos : 0 < |y 1 - y 0| := abs_pos.2 hne
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / |y 1 - y 0|) (show (1 : ℝ) < n by linarith)
    rw [div_lt_iff₀ hpos] at hi
    have h5 : |y (i + 1) - y i| < 1 := by
      have := hy i; have := hy (i + 1); rw [abs_lt]; constructor <;> linarith
    rw [hdiff, abs_mul, abs_pow, Nat.abs_cast] at h5
    linarith
  have h6 := hrec 0
  rw [zero_add] at h6
  have h7 : (n : ℝ) * D = n * (1 / 2) := by rw [hy0] at h6 hfix; linarith
  exact mul_left_cancel₀ (by linarith) h7

theorem geo_eq (i : ℕ) : ((n : ℝ) - 1) * geo n i = n ^ i - 1 := by
  induction i with
  | zero => simp [geo]
  | succ i ih => rw [geo]; push_cast; rw [pow_succ]; linear_combination (n : ℝ) * ih

end Itin

/-! ### The connection with the angle data -/

namespace AngleData

variable {J : Type*} {N n m : ℕ} [NeZero N] (A : AngleData J N n m)

/-- a representative of `κ` -/
noncomputable def kap : ℝ := N * (n - 1) * A.θ₀

/-- The pieces of the orbits of the critical values: with `R^i(v_0) ∈ J_{x_i}` we have `R^i(v_j) ∈ J_{x_i + n^{i+1} j}`, and `x` is the itinerary
which belongs to `κ`. -/
theorem exists_itin : ∃ x : ℕ → ZMod N, Itin N n A.kap x ∧ ∀ j i, A.toSystem.R^[i] (A.toSystem.v j) ∈ range (A.toSystem.g (x i + n ^ (i + 1) * j)) := by
  have hNp := N_pos (N := N)
  have hNn : (N : ℝ) ≠ 0 := hNp.ne'
  have hv : ∀ j, A.toSystem.v j = A.γ ((n * A.th j : ℝ) : UnitAddCircle) := fun j => by
    change A.R (A.γ (A.θ₀ + ang N j)) = _
    rw [A.R_γ, ← A.th_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have hit : ∀ j i, A.toSystem.R^[i] (A.toSystem.v j) = A.γ (((n : ℝ) ^ (i + 1) * A.th j : ℝ) : UnitAddCircle) := fun j i => by
    rw [hv]; refine (A.R_iter_γ i _).trans ?_; congr 2; ring
  obtain ⟨s, hs⟩ := exists_addr (S := A.toSystem) (A.toSystem.v 0)
  have h0 : A.th 0 = A.θ₀ := by simp [th]
  have h1 := A.itinerary (θ := n * A.th 0) (s := s) (by rw [← hv]; exact hs) (by
    intro k; rw [← hv]; exact v_orbit (S := A.toSystem) 0 k)
  refine ⟨s, fun i => ?_, fun j i => ?_⟩
  · obtain ⟨z, h2, h3⟩ := h1 i
    refine ⟨(s i).val + z * N, by push_cast; simp, ?_, ?_⟩
    all_goals
      have e : (geo n (i + 1) : ℝ) * A.kap = N * (n ^ i * (n * A.th 0) - A.θ₀) := by
        rw [kap, h0]; linear_combination (N : ℝ) * A.θ₀ * Itin.geo_eq (n := n) (i + 1)
      rw [e]; push_cast
    · have : (N : ℝ) * (A.θ₀ + (s i).val / N) < N * (n ^ i * (n * A.th 0) - z) := mul_lt_mul_of_pos_left h2 hNp
      rw [mul_add, mul_div_cancel₀ _ hNn] at this; linarith
    · have : N * (n ^ i * (n * A.th 0) - z) < (N : ℝ) * (A.θ₀ + (s i).val / N + 1 / N) := mul_lt_mul_of_pos_left h3 hNp
      rw [mul_add, mul_add, mul_div_cancel₀ _ hNn, mul_one_div_cancel hNn] at this; linarith
  · obtain ⟨z, h2, h3⟩ := h1 i
    have h4 : A.toSystem.R^[i] (A.toSystem.v j) ∈ range (A.g (s i + n ^ (i + 1) * j)) ∩ range A.γ := by
      rw [A.arc_β, hit]
      refine ⟨n ^ i * (n * A.th 0) - z - A.th (s i), ⟨by linarith, by linarith⟩, ?_⟩
      have e : ang N (n ^ (i + 1) * j) = ((n ^ (i + 1) * (j.val / N) : ℝ) : UnitAddCircle) := by
        have := ang_intCast N (n ^ (i + 1) * j.val)
        push_cast at this; rw [ZMod.natCast_zmod_val] at this; rw [this]; congr 1; ring
      change A.γ _ = A.γ _
      rw [ang_add, ← add_assoc, ← A.th_coe, e, ← AddCircle.coe_add, ← AddCircle.coe_add, A.γ_eq_iff]
      refine ⟨-z, ?_⟩
      rw [th, h0, th]; push_cast; ring
    exact h4.1

end AngleData

section Homeo

variable {J J' : Type*} [TopologicalSpace J] [CompactSpace J] [T2Space J] [PreconnectedSpace J]
  [TopologicalSpace J'] [CompactSpace J'] [T2Space J'] [PreconnectedSpace J']

/-- The homeomorphisms `h_w` satisfy the constraints of `Track`. -/
theorem exists_track {N n m n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'} (H : S.Plane) (H' : S'.Plane)
    {x x' : ℕ → ZMod N} (hx : ∀ j i, S.R^[i] (S.v j) ∈ range (S.g (x i + n ^ (i + 1) * j)))
    (hx' : ∀ j i, S'.R^[i] (S'.v j) ∈ range (S'.g (x' i + n ^ (i + 1) * j))) :
    ∃ (σ : (J ≃ₜ J') → Aut N) (ch : (J ≃ₜ J') → ZMod N → (J ≃ₜ J')), Track n σ ch x x' := by
  choose σ hσ using pieces_canonical H H'
  choose ch h1 h2 h3 using fun h => restrict_homeo H.hg H.hR H'.hg H'.hR h (hσ h)
  -- comparison of the pieces
  have piece : ∀ (h : J ≃ₜ J') {y : J} {y' : J'} {p p'}, y ∈ range (S.g p) → y' ∈ S'.PC → y' ∈ range (S'.g p') → h y = y' → p' = act (σ h) p := by
    intro h y y' p p' hy hy' hp' e
    have a1 : y' ∈ range (S'.g (act (σ h) p)) := by rw [← hσ, ← e]; exact mem_image_of_mem _ hy
    exact mem_X_unique ((PC_mem_X hy').2 hp') ((PC_mem_X hy').2 a1)
  have orb : ∀ q l j j', ch q l (S.v j) = S'.v j' → ∀ i, path n ch x (ch q l) j i (S.R^[i] (S.v j)) = S'.R^[i] (S'.v j') := by
    intro q l j j' h i
    induction i with
    | zero => exact h
    | succ i ih => rw [path, h1, iterate_succ_apply', g_R (hx j i), ih, iterate_succ_apply']
  refine ⟨σ, ch, ⟨fun q l i => ?_, fun q l => ?_⟩⟩
  · exact piece _ (hx l i) ⟨i, _, rfl⟩ (hx' _ i) (orb q l l _ (h2 q l) i)
  · have := piece _ (hx (l + 1) 0) ⟨0, _, rfl⟩ (hx' _ 0) (orb q l (l + 1) _ (h3 q l) 0)
    simpa [path] using this

/-- **Theorem F(a), equal exponents, first proof**, for the angle data: if the Julia sets are homeomorphic, then `κ' = ±κ`. -/
theorem kappa_eq {N n m : ℕ} [NeZero N] (A : AngleData J N n m) (A' : AngleData J' N n m) (H : A.toSystem.Plane) (H' : A'.toSystem.Plane)
    (h : J ≃ₜ J') : (∃ z : ℤ, A'.kap = A.kap + z) ∨ ∃ z : ℤ, A'.kap = -A.kap + z := by
  obtain ⟨x, hx, h1⟩ := A.exists_itin
  obtain ⟨x', hx', h1'⟩ := A'.exists_itin
  obtain ⟨σ, ch, T⟩ := exists_track H H' h1 h1'
  have hn := A.hn; have hm := A.hm; have hN := A.hN
  rcases T.main hN hn hm h with ⟨u, hu | hu⟩ | ⟨hNn, he, h2, h2'⟩
  · left
    have h3 := hx.add_int u.val
    have e : (fun i => x i + ((u.val : ℤ) : ZMod N) * geo n (i + 1)) = x' := by funext i; rw [hu]; simp
    rw [e] at h3
    obtain ⟨z, hz⟩ := h3.unique (by omega) (by omega) hx'
    exact ⟨u.val + N * z, by rw [hz]; push_cast; ring⟩
  · right
    have h3 := hx.neg.add_int u.val
    have e : (fun i => -x i - 1 + ((u.val : ℤ) : ZMod N) * geo n (i + 1)) = x' := by funext i; rw [hu]; simp
    rw [e] at h3
    obtain ⟨z, hz⟩ := h3.unique (by omega) (by omega) hx'
    exact ⟨u.val + N * z, by rw [hz]; push_cast; ring⟩
  · left
    have key : ∀ {C : ℝ} {y : ℕ → ZMod N}, Itin N n C y → (∀ i, 1 ≤ i → 2 * (y i - y 0 * geo n (i + 1)) = n) → ∃ z : ℤ, C = 1 / 2 + z := by
      intro C y hy hy2
      have h3 := hy.add_int (-(y 0).val)
      have e : ((-(y 0).val : ℤ) : ZMod N) = -y 0 := by push_cast; simp
      obtain ⟨z, hz⟩ := h3.half hNn hn he (by rw [e]; simp [geo]) fun i hi => by rw [e, ← hy2 i hi]; ring
      exact ⟨z + (y 0).val, by push_cast at hz ⊢; linarith⟩
    obtain ⟨z, hz⟩ := key hx h2
    obtain ⟨z', hz'⟩ := key hx' h2'
    exact ⟨z' - z, by rw [hz, hz']; push_cast; ring⟩

end Homeo

end Gasket
