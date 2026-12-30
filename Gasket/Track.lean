import Gasket.Coding

/-!
# Theorem 4.3 of Devaney, Moreno Rocha and Siegmund (2007), combinatorial part

A homeomorphism `h` between two Julia sets gives on every level an automorphism `σ` of the cyclic graph on `ℤ/N`. The states `q : Q` are
the homeomorphisms `h_w`, `ch q l` is the homeomorphism `h_{wl}`, and `x`, `x'` are the itineraries of the critical values `v_0`, `v'_0`.
The hypotheses `Track.left`, `Track.right` say that `h_{wl}` maps the orbits of the critical values `v_l`, `v_{l+1}` to orbits of critical values.
The result is `Track.main`: the itineraries agree up to a shift of the numbering, or up to a reflection, or `n = m` is even and both belong to the
exceptional parameter.
-/

namespace Gasket

open GasketSystem

/-- `1 + n + ⋯ + n^{i-1}` -/
def geo (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => n * geo n i + 1

theorem geo_add (n d i : ℕ) : geo n (d + i) = geo n i + n ^ i * geo n d := by
  induction i with
  | zero => simp [geo]
  | succ i ih => rw [← add_assoc, geo, ih, geo, pow_succ]; ring

theorem le_geo {n : ℕ} (hn : 1 ≤ n) (i : ℕ) : i ≤ geo n i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [geo]; nlinarith

/-- the states along the orbit of the critical value `v_j` -/
def path {Q : Type*} {N : ℕ} (n : ℕ) (ch : Q → ZMod N → Q) (x : ℕ → ZMod N) (q : Q) (j : ZMod N) : ℕ → Q
  | 0 => q
  | i + 1 => ch (path n ch x q j i) (x i + n ^ (i + 1) * j)

/-- The constraints on the automorphisms `σ q`. -/
structure Track {Q : Type*} {N : ℕ} (n : ℕ) (σ : Q → Aut N) (ch : Q → ZMod N → Q) (x x' : ℕ → ZMod N) : Prop where
  left : ∀ q l i, x' i + n ^ (i + 1) * cor (σ q) l = act (σ (path n ch x (ch q l) l i)) (x i + n ^ (i + 1) * l)
  right : ∀ q l, x' 0 + n * cor (σ q) (l + 1) = act (σ (ch q l)) (x 0 + n * (l + 1))

namespace Track

variable {Q : Type*} {N n : ℕ} {σ : Q → Aut N} {ch : Q → ZMod N → Q} {x x' : ℕ → ZMod N} (T : Track n σ ch x x')
include T

/-! ### `n ≠ m` -/

theorem sign_const (h2 : (2 : ZMod N) * n ≠ 0) (q l) : (σ (ch q l)).1 = (σ q).1 := by
  have h1 := T.left q l 0
  have h3 := T.right q l
  simp only [path, zero_add, pow_one] at h1
  rcases hq : σ q with ⟨_ | _, r⟩ <;> rcases hc : σ (ch q l) with ⟨_ | _, r'⟩ <;> rw [hq, hc] at h1 h3 <;>
    simp only [cor, act, if_true, if_false, Bool.false_eq_true] at h1 h3 ⊢
  · refine absurd ?_ h2; linear_combination h1 - h3
  · refine absurd ?_ h2; linear_combination h3 - h1

theorem main_ne (h2 : (2 : ZMod N) * n ≠ 0) (q₀ : Q) :
    ∃ u : ZMod N, (∀ i, x' i = x i + u * geo n (i + 1)) ∨ ∀ i, x' i = -x i - 1 + u * geo n (i + 1) := by
  have hs : ∀ i, (σ (path n ch x (ch q₀ 0) 0 i)).1 = (σ q₀).1 := by
    intro i
    induction i with
    | zero => exact T.sign_const h2 q₀ 0
    | succ i ih => rw [path, T.sign_const h2, ih]
  rcases hq : σ q₀ with ⟨_ | _, r⟩
  · refine ⟨x 0 + x' 0 + 1, Or.inr fun i => ?_⟩
    have h3 : ∀ i, (σ (path n ch x (ch q₀ 0) 0 i)).2 + 1 = n ^ (i + 1) * (r + 1) + (x 0 + x' 0 + 1) * geo n (i + 1) := by
      intro i
      induction i with
      | zero =>
        have h1 := T.left q₀ 0 0
        have h4 := hs 0
        rw [hq] at h1 h4
        rcases hc : σ (path n ch x (ch q₀ 0) 0 0) with ⟨b, r'⟩
        rw [hc] at h1 h4; subst h4
        simp only [cor, act, if_false, Bool.false_eq_true] at h1
        simp only [geo]; push_cast; linear_combination -h1
      | succ i ih =>
        have h1 := T.left (path n ch x (ch q₀ 0) 0 i) (x i + n ^ (i + 1) * 0) 0
        have h4 := hs i
        have h5 := hs (i + 1)
        rw [hq] at h4 h5
        rw [path] at h5 ⊢
        change _ = act (σ (ch (path n ch x (ch q₀ 0) 0 i) _)) _ at h1
        rcases hc : σ (path n ch x (ch q₀ 0) 0 i) with ⟨b, r₁⟩
        rcases hd : σ (ch (path n ch x (ch q₀ 0) 0 i) (x i + n ^ (i + 1) * 0)) with ⟨b', r₂⟩
        rw [hc] at h1 h4 ih; rw [hd] at h1 h5; subst h4 h5
        simp only [cor, act, if_false, Bool.false_eq_true] at h1 ih ⊢
        rw [geo]; push_cast; linear_combination -h1 + n * ih
    have h1 := T.left q₀ 0 i
    have h4 := hs i
    have h5 := h3 i
    rcases hc : σ (path n ch x (ch q₀ 0) 0 i) with ⟨b, r'⟩
    rw [hq] at h1 h4; rw [hc] at h1 h4 h5; subst h4
    simp only [cor, act, if_false, Bool.false_eq_true] at h1 h5
    linear_combination h1 + h5
  · refine ⟨x' 0 - x 0, Or.inl fun i => ?_⟩
    have h3 : ∀ i, (σ (path n ch x (ch q₀ 0) 0 i)).2 = n ^ (i + 1) * r + (x' 0 - x 0) * geo n (i + 1) := by
      intro i
      induction i with
      | zero =>
        have h1 := T.left q₀ 0 0
        have h4 := hs 0
        rw [hq] at h1 h4
        rcases hc : σ (path n ch x (ch q₀ 0) 0 0) with ⟨b, r'⟩
        rw [hc] at h1 h4; subst h4
        simp only [cor, act, if_true] at h1
        simp only [geo]; push_cast; linear_combination -h1
      | succ i ih =>
        have h1 := T.left (path n ch x (ch q₀ 0) 0 i) (x i + n ^ (i + 1) * 0) 0
        have h4 := hs i
        have h5 := hs (i + 1)
        rw [hq] at h4 h5
        rw [path] at h5 ⊢
        change _ = act (σ (ch (path n ch x (ch q₀ 0) 0 i) _)) _ at h1
        rcases hc : σ (path n ch x (ch q₀ 0) 0 i) with ⟨b, r₁⟩
        rcases hd : σ (ch (path n ch x (ch q₀ 0) 0 i) (x i + n ^ (i + 1) * 0)) with ⟨b', r₂⟩
        rw [hc] at h1 h4 ih; rw [hd] at h1 h5; subst h4 h5
        simp only [cor, act, if_true] at h1 ih ⊢
        rw [geo]; push_cast; linear_combination -h1 + n * ih
    have h1 := T.left q₀ 0 i
    have h4 := hs i
    have h5 := h3 i
    rcases hc : σ (path n ch x (ch q₀ 0) 0 i) with ⟨b, r'⟩
    rw [hq] at h1 h4; rw [hc] at h1 h4 h5; subst h4
    simp only [cor, act, if_true] at h1 h5
    linear_combination h1 + h5

/-! ### Normalisation -/

/-- Renumbering of the pieces, on the level `d` by a shift by `x_0 E_d`, makes `x_0 = x'_0 = 0`. -/
theorem normalise : Track n (fun p : Q × ℕ => ((σ p.1).1, act (σ p.1) (x 0 * (geo n p.2 : ZMod N)) - x' 0 * (geo n p.2 : ZMod N)))
    (fun p l => (ch p.1 (l + x 0 * (geo n p.2 : ZMod N)), p.2 + 1)) (fun i => x i - x 0 * (geo n (i + 1) : ZMod N)) (fun i => x' i - x' 0 * (geo n (i + 1) : ZMod N)) := by
  have hact : ∀ (s : Aut N) (a b l : ZMod N), act (s.1, act s a - b) l = act s (l + a) - b := by
    rintro ⟨_ | _, r⟩ a b l <;> simp only [act, if_true, if_false, Bool.false_eq_true] <;> ring
  have hcor : ∀ (s : Aut N) (a b l : ZMod N), cor (s.1, act s a - b) l = cor s (l + a) - b := by
    rintro ⟨_ | _, r⟩ a b l <;> simp only [act, cor, if_true, if_false, Bool.false_eq_true] <;> ring
  have hg : ∀ d i : ℕ, (geo n (d + 1 + i) : ZMod N) = geo n (i + 1) + n ^ (i + 1) * geo n d := by
    intro d i; rw [add_assoc, add_comm 1 i, geo_add]; push_cast; ring
  refine ⟨?_, ?_⟩
  · rintro ⟨q, d⟩ l i
    have hp : ∀ i, path n (fun (p : Q × ℕ) l => (ch p.1 (l + x 0 * (geo n p.2 : ZMod N)), p.2 + 1)) (fun i => x i - x 0 * (geo n (i + 1) : ZMod N))
        (ch q (l + x 0 * geo n d), d + 1) l i = (path n ch x (ch q (l + x 0 * geo n d)) (l + x 0 * geo n d) i, d + 1 + i) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [path, ih, path]
        refine Prod.ext ?_ rfl
        change ch _ _ = ch _ _
        congr 1; rw [hg]; ring
    have h1 := T.left q (l + x 0 * geo n d) i
    rw [hp]
    dsimp only
    rw [hact, hcor, show x i - x 0 * geo n (i + 1) + n ^ (i + 1) * l + x 0 * geo n (d + 1 + i) =
      x i + n ^ (i + 1) * (l + x 0 * geo n d) by rw [hg]; ring, ← h1, hg]
    ring
  · rintro ⟨q, d⟩ l
    have h1 := T.right q (l + x 0 * geo n d)
    dsimp only
    rw [hact, hcor, show x 0 - x 0 * geo n (0 + 1) + n * (l + 1) + x 0 * geo n (d + 1) = x 0 + n * (l + x 0 * geo n d + 1) by
      simp only [geo]; push_cast; ring, ← h1, show l + 1 + x 0 * (geo n d : ZMod N) = l + x 0 * geo n d + 1 by ring]
    simp only [geo]; push_cast; ring

/-! ### `n = m` -/

omit T in
theorem _root_.Gasket.act_eq (s : Aut N) (y : ZMod N) : act s y = (if s.1 then y else -y) + s.2 := by
  rcases s with ⟨_ | _, r⟩ <;> simp [act]

/-- the summand which a reflection contributes -/
def _root_.Gasket.refl01 (n : ℕ) (N : ℕ) (b : Bool) : ZMod N := if b then 0 else n

theorem main_eq (hN : N = n + n) (hn : 2 ≤ n) (h0 : x 0 = 0) (h0' : x' 0 = 0) (q₀ : Q) :
    (∀ i, x' i = x i) ∨ (∀ i, x' i = -x i - 1 + geo n (i + 1)) ∨
      (Even n ∧ (∀ i, 1 ≤ i → 2 * x i = n) ∧ ∀ i, 1 ≤ i → 2 * x' i = n) := by
  have hnn : (n : ZMod N) + n = 0 := by have := ZMod.natCast_self N; rw [← this, hN]; push_cast; rfl
  have hn0 : (n : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by omega) h; omega
  -- the translation part of a child
  have hr : ∀ q l, (σ (ch q l)).2 = n * cor (σ q) l - n * l := by
    intro q l
    have h1 := T.left q l 0
    simp only [path, zero_add, pow_one, h0, h0'] at h1
    rcases hc : σ (ch q l) with ⟨_ | _, r⟩ <;> rw [hc] at h1 <;> simp only [act, if_true, if_false, Bool.false_eq_true] at h1 ⊢
    · linear_combination -h1 + l * hnn
    · linear_combination -h1
  have hrr : ∀ q l, (σ (ch q l)).2 = n * (σ q).2 + refl01 n N (σ q).1 := by
    intro q l; rw [hr]
    rcases σ q with ⟨_ | _, r⟩ <;> simp only [cor, act, refl01, if_true, if_false, Bool.false_eq_true]
    · linear_combination -l * hnn
    · ring
  -- the constraints along the orbit of `v_l`
  have key : ∀ q l, ∃ (b : ℕ → Bool) (z : ℕ → ZMod N), b 0 = (σ (ch q l)).1 ∧ z 0 = 0 ∧ (∀ i, z (i + 1) = n * z i + refl01 n N (b i)) ∧
      (∀ i, x' i = (if b i then x i else -x i) + z i) ∧ ∀ i, ∃ q' l', b i = (σ (ch q' l')).1 := by
    intro q l
    refine ⟨fun i => (σ (path n ch x (ch q l) l i)).1, fun i => (σ (path n ch x (ch q l) l i)).2 - n ^ i * (σ (ch q l)).2, rfl, ?_, ?_, ?_, ?_⟩
    · simp [path]
    · intro i; change (σ (ch _ _)).2 - _ = _
      rw [hrr, pow_succ]; ring
    · intro i
      have h1 := T.left q l i
      rw [hr q l]
      rw [act_eq] at h1
      cases hb : (σ (path n ch x (ch q l) l i)).1 <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at h1 ⊢
      · linear_combination h1 - n ^ i * l * hnn
      · linear_combination h1
    · intro i
      cases i with
      | zero => exact ⟨q, l, rfl⟩
      | succ i => exact ⟨_, _, rfl⟩
  have hd : ∀ b, refl01 n N b = 0 ∨ refl01 n N b = n := by rintro (_ | _) <;> simp [refl01]
  have hd' : ∀ {b b'}, refl01 n N b = refl01 n N b' → b = b' := by
    rintro (_ | _) (_ | _) h <;> simp [refl01, hn0, Ne.symm hn0] at h ⊢
  -- from constancy to the conclusion
  have concl : (∃ s, ∀ q l, (σ (ch q l)).1 = s) → (∀ i, x' i = x i) ∨ (∀ i, x' i = -x i - 1 + geo n (i + 1)) := by
    rintro ⟨s, hs⟩
    obtain ⟨b, z, -, hz0, hz, hx, hb⟩ := key q₀ 0
    have hb' : ∀ i, b i = s := fun i => by obtain ⟨q', l', h⟩ := hb i; rw [h, hs]
    cases s
    · right; intro i
      have h1 : ∀ i, z i = geo n (i + 1) - 1 := by
        intro i
        induction i with
        | zero => rw [hz0]; simp [geo]
        | succ i ih => rw [hz, ih, hb', geo.eq_2 n (i + 1)]; simp only [refl01, if_false, Bool.false_eq_true]; push_cast; ring
      rw [hx, hb', h1]; simp only [if_false, Bool.false_eq_true]; ring
    · left; intro i
      have h1 : ∀ i, z i = 0 := by
        intro i
        induction i with
        | zero => exact hz0
        | succ i ih => rw [hz, ih, hb']; simp [refl01]
      rw [hx, hb', h1]; simp
  -- one step: the sign before is determined, if `2 x ≠ n`
  have step : ∀ {y y' : ZMod N} {b b' c c' : Bool}, y' = (if b then y else -y) + refl01 n N c → y' = (if b' then y else -y) + refl01 n N c' →
      (2 * y ≠ n ∨ b = b') → c = c' := by
    intro y y' b b' c c' h1 h2 h3
    cases b <;> cases b' <;> cases c <;> cases c' <;> simp only [refl01, if_true, if_false, Bool.false_eq_true] at h1 h2 h3 ⊢ <;>
      first
      | exact absurd (show (n : ZMod N) = 0 by linear_combination h2 - h1) hn0
      | exact absurd (show (n : ZMod N) = 0 by linear_combination h1 - h2) hn0
      | exact absurd (show (n : ZMod N) = 0 by linear_combination h2 - h1 + hnn) hn0
      | exact absurd (show (n : ZMod N) = 0 by linear_combination h1 - h2 + hnn) hn0
      | exact absurd (show 2 * y = n by linear_combination h1 - h2) (h3.resolve_right (by simp))
      | exact absurd (show 2 * y = n by linear_combination h2 - h1) (h3.resolve_right (by simp))
      | exact absurd (show 2 * y = n by linear_combination h1 - h2 - hnn) (h3.resolve_right (by simp))
      | exact absurd (show 2 * y = n by linear_combination h2 - h1 - hnn) (h3.resolve_right (by simp))
  rcases Nat.even_or_odd n with he | ho
  · have hnsq : (n : ZMod N) * n = 0 := by
      obtain ⟨k, hk⟩ := he
      have : (n : ZMod N) = k + k := by rw [← Nat.cast_add, ← hk]
      linear_combination n * this + k * hnn
    have hz2 : ∀ {b : ℕ → Bool} {z : ℕ → ZMod N}, z 0 = 0 → (∀ i, z (i + 1) = n * z i + refl01 n N (b i)) → ∀ i, z (i + 1) = refl01 n N (b i) := by
      intro b z h1 h2 i
      cases i with
      | zero => rw [h2, h1]; ring
      | succ i =>
        rw [h2 (i + 1), h2 i]
        rcases hd (b i) with h | h <;> rw [h]
        · linear_combination z i * hnsq
        · linear_combination (z i + 1) * hnsq
    by_cases hH : ∀ i, 1 ≤ i → 2 * x i = n
    · right; right
      refine ⟨he, hH, fun i hi => ?_⟩
      obtain ⟨b, z, -, hz0, hz, hx, -⟩ := key q₀ 0
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hx, hz2 hz0 hz]
      have h1 := hH (j + 1) hi
      rcases hd (b j) with h | h <;> rw [h] <;> cases b (j + 1) <;> simp only [if_true, if_false, Bool.false_eq_true]
      · linear_combination -h1 - hnn
      · linear_combination h1
      · linear_combination -h1
      · linear_combination h1 + hnn
    · push Not at hH
      obtain ⟨k, hk, hkH⟩ := hH
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine (concl ⟨(σ (ch q₀ 0)).1, fun q l => ?_⟩).imp_right Or.inl
      obtain ⟨b, z, hb0, hz0, hz, hx, -⟩ := key q l
      obtain ⟨b', z', hb0', hz0', hz', hx', -⟩ := key q₀ 0
      rw [← hb0, ← hb0']
      have hbb : ∀ i ≤ k, b (k - i) = b' (k - i) := by
        intro i
        induction i with
        | zero =>
          intro _
          exact step (hz2 hz0 hz k ▸ hx (k + 1)) (hz2 hz0' hz' k ▸ hx' (k + 1)) (Or.inl hkH)
        | succ i ih =>
          intro hi
          have h1 := ih (by omega)
          rw [show k - i = k - (i + 1) + 1 by omega] at h1
          exact step (hz2 hz0 hz _ ▸ hx _) (hz2 hz0' hz' _ ▸ hx' _) (Or.inr h1)
      simpa using hbb k le_rfl
  · refine (concl ⟨(σ (ch q₀ 0)).1, fun q l => ?_⟩).imp_right Or.inl
    obtain ⟨b, z, hb0, hz0, hz, hx, -⟩ := key q l
    obtain ⟨b', z', hb0', hz0', hz', hx', -⟩ := key q₀ 0
    rw [← hb0, ← hb0']
    have e1 : z 1 = refl01 n N (b 0) := by rw [hz, hz0]; ring
    have e2 : z' 1 = refl01 n N (b' 0) := by rw [hz', hz0']; ring
    refine step (e1 ▸ hx 1) (e2 ▸ hx' 1) (Or.inl fun h => ?_)
    -- `2x = n` is impossible modulo `2n` for odd `n`
    have h2 : (n : ZMod N) * n = 0 := by linear_combination -(n : ZMod N) * h + x 1 * hnn
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hN] at h2
    have h3 : 2 ∣ n * n := (Dvd.intro n (by ring)).trans h2
    exact (Nat.not_even_iff_odd.2 (ho.mul ho)) (even_iff_two_dvd.2 h3)

/-- **The combinatorial result.** -/
theorem main {m : ℕ} (hN : N = n + m) (hn : 2 ≤ n) (hm : 1 ≤ m) (q₀ : Q) :
    (∃ u : ZMod N, (∀ i, x' i = x i + u * geo n (i + 1)) ∨ ∀ i, x' i = -x i - 1 + u * geo n (i + 1)) ∨
      (N = n + n ∧ Even n ∧ (∀ i, 1 ≤ i → 2 * (x i - x 0 * geo n (i + 1)) = n) ∧ ∀ i, 1 ≤ i → 2 * (x' i - x' 0 * geo n (i + 1)) = n) := by
  by_cases h : n = m
  · subst h
    rcases T.normalise.main_eq hN hn (by simp [geo]) (by simp [geo]) (q₀, 0) with h1 | h1 | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨x' 0 - x 0, Or.inl fun i => by linear_combination h1 i⟩
    · exact Or.inl ⟨x' 0 + x 0 + 1, Or.inr fun i => by linear_combination h1 i⟩
    · exact Or.inr ⟨hN, h1, h2, h3⟩
  · refine Or.inl (T.main_ne (fun h0 => h ?_) q₀)
    have h1 : ((2 * n : ℕ) : ZMod N) = 0 := by push_cast; exact h0
    rw [ZMod.natCast_eq_zero_iff, hN] at h1
    obtain ⟨k, hk⟩ := h1
    have : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · exfalso; nlinarith
    subst this; omega

end Track

end Gasket
