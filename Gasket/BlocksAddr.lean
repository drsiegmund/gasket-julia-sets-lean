import Gasket.Algorithm
import Gasket.Itinerary

/-!
# Lemma 7.1 and Theorem E in blocks

`lemma_7_1_block3` is Block 3 in the proof of Lemma 7.1, `theoremE_block3` is Block 3 in the proof of Theorem E(a), and so on. A consistent family with a choice of automorphisms is read as a machine:
its states are the constraint sets, in the state `F` it reads a letter `l`, writes `σ_F(l)` and goes over to the child `F^{σ_F,l}`.
-/

namespace Gasket
namespace BlocksAddr

open Function Set Topology
open GasketSystem hiding X

variable {J J' : Type*} {N n m n' m' : ℕ} {S : GasketSystem J N n m} {S' : GasketSystem J' N n' m'}

/-! ### Addresses -/

/-- **Lemma 7.1, Block 1** (Addresses of x and R(x)) -/
theorem lemma_7_1_block1 {l : ZMod N} {s : ℕ → ZMod N} {x : J} : S.IsAddr (scons l s) x ↔ x ∈ range (S.g l) ∧ S.IsAddr s (S.R x) := isAddr_iff

/-- **Lemma 7.1, Block 2** (Every sequence is an address): `π` is a continuous surjection, `π(ls) = g_l(π(s))`, `R(π(ls)) = π(s)` -/
theorem lemma_7_1_block2 [TopologicalSpace J] [T2Space J] [CompactSpace J] [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)] (hS : Shrinks S) :
    ∃ π : (ℕ → ZMod N) → J, (∀ s x, π s = x ↔ S.IsAddr s x) ∧ Continuous π ∧ Surjective π ∧ ∀ l s, π (scons l s) = S.g l (π s) ∧ S.R (π (scons l s)) = π s :=
  ⟨pi hS, fun _ _ => pi_eq_iff hS, pi_continuous hS, pi_surjective hS, fun _ _ => ⟨pi_scons hS _, R_pi hS _⟩⟩

/-- **Lemma 7.1, Block 3** (Two addresses with different first letters) -/
theorem lemma_7_1_block3 {s t : ℕ → ZMod N} {x : J} (hs : S.IsAddr s x) (ht : S.IsAddr t x) (h : s 0 ≠ t 0) :
    ∃ j, ((s 0 = j ∧ t 0 = j + 1) ∨ (t 0 = j ∧ s 0 = j + 1)) ∧ x = S.c (j + 1) ∧ sh s = sh t ∧ S.IsAddr (sh s) (S.v (j + 1)) := by
  have h1 := isAddr_iff.1 hs
  have h2 := isAddr_iff.1 ht
  have key : ∀ i, x = S.c i → sh s = sh t ∧ S.IsAddr (sh s) (S.v i) := by
    rintro i rfl
    exact ⟨addr_unique (fun k => v_orbit _ k) h1.2 h2.2, h1.2⟩
  rcases common_point h h1.1 h2.1 with ⟨e, hx⟩ | ⟨e, hx⟩
  · exact ⟨s 0, Or.inl ⟨rfl, e⟩, by rw [← e]; exact hx, by rw [← e]; exact key _ hx⟩
  · exact ⟨t 0, Or.inr ⟨rfl, e⟩, by rw [← e]; exact hx, by rw [← e]; exact key _ hx⟩

/-- **Lemma 7.1, Block 4** (Points with two addresses), first part: which sequences are addresses of the same point -/
theorem lemma_7_1_block4 [TopologicalSpace J] [T2Space J] [CompactSpace J] [NeZero N] (hS : Shrinks S) {ξ : ZMod N → ℕ → ZMod N} (hξ : ∀ j, S.IsAddr (ξ j) (S.v j))
    (s t : ℕ → ZMod N) : pi hS s = pi hS t ↔ s = t ∨ ∃ (p : List (ZMod N)) (j : ZMod N),
      (s = app p (scons j (ξ (j + 1))) ∧ t = app p (scons (j + 1) (ξ (j + 1)))) ∨ (t = app p (scons j (ξ (j + 1))) ∧ s = app p (scons (j + 1) (ξ (j + 1)))) :=
  pi_eq_pi_iff hS hξ s t

/-- **Lemma 7.1, Block 4** (Points with two addresses), second part: the point of a pair is `G_p(c_{j+1})`, and it has no other address -/
theorem lemma_7_1_block4_point (p : List (ZMod N)) (j : ZMod N) {ξ : ℕ → ZMod N} (hξ : S.IsAddr ξ (S.v (j + 1))) :
    (∀ u, S.IsAddr u (S.G p (S.c (j + 1))) ↔ u = app p (scons j ξ) ∨ u = app p (scons (j + 1) ξ)) ∧ app p (scons j ξ) ≠ app p (scons (j + 1) ξ) :=
  ⟨addr_two p j hξ, app_ne p j ξ S⟩

/-- **Lemma 7.1, Block 4** (Points with two addresses), third part: all other points have one address -/
theorem lemma_7_1_block4_unique {x : J} (hx : ∀ k, S.R^[k] x ∉ range S.c) : ∃! s, S.IsAddr s x :=
  let ⟨s, hs⟩ := exists_addr (S := S) x
  ⟨s, hs, fun _ ht => addr_unique hx ht hs⟩

/-- **Lemma 7.1, Block 5** (The address is the itinerary) -/
theorem lemma_7_1_block5 [NeZero N] (A : AngleData J N n m) {θ : ℝ} {s : ℕ → ZMod N} (hs : A.toSystem.IsAddr s (A.γ (θ : UnitAddCircle)))
    (hc : ∀ k, A.R^[k] (A.γ (θ : UnitAddCircle)) ∉ range A.c) (k : ℕ) : ∃ z : ℤ, (n : ℝ) ^ k * θ - z ∈ Ioo (A.th (s k)) (A.th (s k) + 1 / N) := A.itinerary hs hc k

/-! ### From a homeomorphism to a consistent family -/

/-- **Theorem E, Block 1** (h_l satisfies the child F^{σ,l}): if `h` satisfies `F` and maps `J_l` onto `J'_{σ(l)}`, then `σ` is compatible with `F` and `h_l = R' ∘ h ∘ g_l` is a
homeomorphism which satisfies the child `F^{σ,l}` -/
theorem theoremE_block1 [TopologicalSpace J] [TopologicalSpace J'] (hg : ∀ j, Continuous (S.g j)) (hR : Continuous S.R) (hg' : ∀ j, Continuous (S'.g j)) (hR' : Continuous S'.R)
    {F : Set (J × J')} (hFP : F ⊆ S.PC ×ˢ S'.PC) (h : J ≃ₜ J') (hF : ∀ p ∈ F, h p.1 = p.2) {σ : Aut N} (hσ : ∀ l, h '' range (S.g l) = range (S'.g (act σ l))) :
    Compatible S S' F σ ∧ ∀ l, child S S' F σ l ⊆ S.PC ×ˢ S'.PC ∧ ∃ hl : J ≃ₜ J', (∀ x, hl x = S'.R (h (S.g l x))) ∧ ∀ p ∈ child S S' F σ l, hl p.1 = p.2 := by
  refine ⟨?_, fun l => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y⟩ hxy l hx
    refine (PC_mem_X (hFP hxy).2).2 ?_
    change y ∈ _
    rw [← show h x = y from hF _ hxy, ← hσ]; exact ⟨x, hx.1, rfl⟩
  · rintro q (⟨p, hp, _, rfl⟩ | hq)
    · exact ⟨PC_R (hFP hp).1, PC_R (hFP hp).2⟩
    · split_ifs at hq <;> rcases hq with rfl | rfl <;> exact ⟨v_mem_PC _, v_mem_PC _⟩
  · obtain ⟨hl, h0, h1, h2⟩ := restrict_homeo hg hR hg' hR' h hσ l
    refine ⟨hl, h0, ?_⟩
    rintro q (⟨p, hp, hX, rfl⟩ | hq)
    · change hl (S.R p.1) = S'.R p.2
      rw [h0, g_R hX.1, hF p hp]
    · rcases σ with ⟨_ | _, r⟩
      · rw [show cor (false, r) (l + 1) = act (false, r) l by simp [cor, act]; ring] at h2
        rcases hq with rfl | rfl
        · exact h1
        · exact h2
      · rw [show cor (true, r) (l + 1) = act (true, r) l + 1 by simp [cor, act]; ring] at h2
        rcases hq with rfl | rfl
        · exact h1
        · exact h2

/-- **Theorem E, Block 2** (The satisfiable constraint sets form a consistent family) -/
theorem theoremE_block2 [TopologicalSpace J] [T2Space J] [CompactSpace J] [PreconnectedSpace J] [TopologicalSpace J'] [T2Space J'] [CompactSpace J'] [PreconnectedSpace J']
    (H : S.Plane) (H' : S'.Plane) : Consistent S S' {F | F ⊆ S.PC ×ˢ S'.PC ∧ ∃ h : J ≃ₜ J', ∀ p ∈ F, h p.1 = p.2} := by
  refine ⟨fun F hF => hF.1, ?_⟩
  rintro F ⟨hFP, h, hF⟩
  obtain ⟨σ, hσ⟩ := pieces_canonical H H' h
  obtain ⟨h1, h2⟩ := theoremE_block1 H.hg H.hR H'.hg H'.hR hFP h hF hσ
  exact ⟨σ, h1, fun l => ⟨(h2 l).1, let ⟨hl, _, h3⟩ := (h2 l).2; ⟨hl, h3⟩⟩⟩

/-! ### From a consistent family to a homeomorphism -/

/-- a consistent family `𝒢` with a choice `F ↦ σ_F` of compatible automorphisms whose children lie in `𝒢` -/
def Machine (S : GasketSystem J N n m) (S' : GasketSystem J' N n' m') (𝒢 : Set (Set (J × J'))) (ch : Set (J × J') → Aut N) : Prop :=
  (∀ F ∈ 𝒢, F ⊆ S.PC ×ˢ S'.PC) ∧ ∀ F ∈ 𝒢, Compatible S S' F (ch F) ∧ ∀ l, child S S' F (ch F) l ∈ 𝒢

theorem exists_machine {𝒢 : Set (Set (J × J'))} (h : Consistent S S' 𝒢) : ∃ ch, Machine S S' 𝒢 ch := by
  classical
  have hc : ∀ F : Set (J × J'), ∃ σ : Aut N, F ∈ 𝒢 → Compatible S S' F σ ∧ ∀ l, child S S' F σ l ∈ 𝒢 := by
    intro F
    by_cases hF : F ∈ 𝒢
    · obtain ⟨σ, h'⟩ := h.2 F hF; exact ⟨σ, fun _ => h'⟩
    · exact ⟨(true, 0), fun h' => absurd h' hF⟩
  choose ch hch using hc
  exact ⟨ch, h.1, hch⟩

/-- **Theorem E, Block 3** (The map Φ_F on sequences): there is exactly one family of maps `Φ_F` of the sequences with `Φ_F(l s) = σ_F(l) Φ_{F'}(s)`, `F' = F^{σ_F,l}`; these maps are homeomorphisms -/
theorem theoremE_block3 [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)] (ch : Set (J × J') → Aut N) :
    ∃! Φ : Set (J × J') → (ℕ → ZMod N) → ℕ → ZMod N, ∀ F l s, Φ F (scons l s) = scons (act (ch F) l) (Φ (child S S' F (ch F) l) s) := by
  refine ⟨Phi S S' ch, fun F l s => eq_scons.2 ⟨rfl, sh_Phi F (scons l s)⟩, fun Ψ hΨ => ?_⟩
  have key : ∀ k F s, Ψ F s k = Phi S S' ch F s k := by
    intro k
    induction k with
    | zero =>
      intro F s
      conv_lhs => rw [(eq_scons (l := s 0) (s := sh s) (t := s)).2 ⟨rfl, rfl⟩, hΨ]
      rfl
    | succ k ih =>
      intro F s
      conv_lhs => rw [(eq_scons (l := s 0) (s := sh s) (t := s)).2 ⟨rfl, rfl⟩, hΨ]
      exact (ih _ _).trans (congrFun (sh_Phi F s) k).symm
  exact funext fun F => funext fun s => funext fun k => key k F s

theorem theoremE_block3_homeo [TopologicalSpace (ZMod N)] [DiscreteTopology (ZMod N)] (ch : Set (J × J') → Aut N) (F : Set (J × J')) :
    Continuous (Phi S S' ch F) ∧ Bijective (Phi S S' ch F) := ⟨Phi_continuous F, Phi_injective F, Phi_surjective F⟩

theorem Phi_scons (ch : Set (J × J') → Aut N) (F) (l : ZMod N) (s : ℕ → ZMod N) :
    Phi S S' ch F (scons l s) = scons (act (ch F) l) (Phi S S' ch (child S S' F (ch F) l) s) := eq_scons.2 ⟨rfl, sh_Phi F (scons l s)⟩

variable {𝒢 : Set (Set (J × J'))} {ch : Set (J × J') → Aut N} (M : Machine S S' 𝒢 ch)
include M

/-- **Theorem E, Block 4** (Φ_F respects the constraints): for `(x,y) ∈ F` the address of `x` becomes the address of `y` -/
theorem theoremE_block4 {F} (hF : F ∈ 𝒢) {x : J} {y : J'} (hxy : (x, y) ∈ F) {s} (hs : S.IsAddr s x) : S'.IsAddr (Phi S S' ch F s) y := Phi_respects M.1 M.2 hF hxy hs

/-- **Theorem E, Block 5** (The addresses of the critical points): let `b` be the index with `{σ(j), σ(j+1)} = {b-1, b}`; the two addresses of `c_{j+1}` become the two addresses of `c'_b` -/
theorem theoremE_block5 {F} (hF : F ∈ 𝒢) {ξ : ZMod N → ℕ → ZMod N} (hξ : ∀ j, S.IsAddr (ξ j) (S.v j)) {ξ' : ZMod N → ℕ → ZMod N} (hξ' : ∀ j, S'.IsAddr (ξ' j) (S'.v j)) (j : ZMod N) :
    ∃ b, ((act (ch F) j = b - 1 ∧ act (ch F) (j + 1) = b) ∨ (act (ch F) j = b ∧ act (ch F) (j + 1) = b - 1)) ∧
      Phi S S' ch F (scons j (ξ (j + 1))) = scons (act (ch F) j) (ξ' b) ∧ Phi S S' ch F (scons (j + 1) (ξ (j + 1))) = scons (act (ch F) (j + 1)) (ξ' b) := by
  refine ⟨cor (ch F) (j + 1), ?_, ?_, ?_⟩
  · generalize ch F = σ
    rcases σ with ⟨_ | _, r⟩
    · right; constructor <;> simp [cor, act]
      ring
    · left; constructor <;> simp [cor, act]
      ring
  · rw [Phi_scons]
    exact congrArg _ (addr_unique (fun k => v_orbit _ k) (theoremE_block4 M ((M.2 F hF).2 j) (child_right F (ch F) j) (hξ _)) (hξ' _))
  · rw [Phi_scons]
    exact congrArg _ (addr_unique (fun k => v_orbit _ k) (theoremE_block4 M ((M.2 F hF).2 (j + 1)) (child_left F (ch F) (j + 1)) (hξ _)) (hξ' _))

/-- **Theorem E, Block 6** (Φ_F preserves pairs of addresses): `s`, `t` are addresses of one point if and only if `Φ_F(s)`, `Φ_F(t)` are -/
theorem theoremE_block6 [TopologicalSpace J] [T2Space J] [CompactSpace J] [TopologicalSpace J'] [T2Space J'] [CompactSpace J'] (hS : Shrinks S) (hS' : Shrinks S')
    {F} (hF : F ∈ 𝒢) (s t : ℕ → ZMod N) : pi hS s = pi hS t ↔ pi hS' (Phi S S' ch F s) = pi hS' (Phi S S' ch F t) := by
  by_cases hst : s = t
  · subst hst; simp
  constructor
  · intro h
    obtain ⟨y, ⟨h1, h2⟩ | h'⟩ := Phi_pairs_forward M.1 M.2 hF ((pi_eq_iff hS).1 h) (pi_spec hS t)
    · rw [(pi_eq_iff hS').2 h1, (pi_eq_iff hS').2 h2]
    · exact absurd h' hst
  · intro h
    obtain ⟨x, h1, h2⟩ := Phi_pairs_backward M.1 M.2 hF ((pi_eq_iff hS').1 h) (pi_spec hS' _) hst
    rw [(pi_eq_iff hS).2 h1, (pi_eq_iff hS).2 h2]

/-- **Theorem E, Block 7** (The homeomorphism defined by Φ_F): `h(π(s)) = π'(Φ_F(s))` defines a homeomorphism which satisfies `F` -/
theorem theoremE_block7 [TopologicalSpace J] [T2Space J] [CompactSpace J] [TopologicalSpace J'] [T2Space J'] [CompactSpace J'] (hS : Shrinks S) (hS' : Shrinks S')
    {F} (hF : F ∈ 𝒢) : ∃ h : J ≃ₜ J', (∀ s, h (pi hS s) = pi hS' (Phi S S' ch F s)) ∧ ∀ p ∈ F, h p.1 = p.2 := by
  let : TopologicalSpace (ZMod N) := ⊥
  have : DiscreteTopology (ZMod N) := ⟨rfl⟩
  have := S.neZero
  have : CompactSpace (ℕ → ZMod N) := Pi.compactSpace
  have hiff := theoremE_block6 M hS hS' hF
  let f : J → J' := fun x => pi hS' (Phi S S' ch F (surjInv (pi_surjective hS) x))
  have hf : ∀ s, f (pi hS s) = pi hS' (Phi S S' ch F s) := fun s => (hiff _ _).1 (surjInv_eq (pi_surjective hS) _)
  have hfc : Continuous f := by
    rw [((pi_continuous hS).isClosedMap.isQuotientMap (pi_continuous hS) (pi_surjective hS)).continuous_iff, show f ∘ pi hS = pi hS' ∘ Phi S S' ch F from funext hf]
    exact (pi_continuous hS').comp (Phi_continuous F)
  have hfb : Bijective f := by
    constructor
    · intro x y h
      obtain ⟨s, rfl⟩ := pi_surjective hS x
      obtain ⟨t, rfl⟩ := pi_surjective hS y
      rw [hf, hf] at h; exact (hiff s t).2 h
    · intro y
      obtain ⟨t, rfl⟩ := pi_surjective hS' y
      obtain ⟨s, rfl⟩ := Phi_surjective (S := S) (S' := S') (ch := ch) F t
      exact ⟨pi hS s, hf s⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc, hf, ?_⟩
  rintro ⟨x, y⟩ hxy
  obtain ⟨s, rfl⟩ := pi_surjective hS x
  exact (hf s).trans ((pi_eq_iff hS').2 (theoremE_block4 M hF hxy (pi_spec hS s)))

omit M

/-- **Theorem E**, from the blocks -/
theorem theoremE_blocks [TopologicalSpace J] [T2Space J] [CompactSpace J] [PreconnectedSpace J] [TopologicalSpace J'] [T2Space J'] [CompactSpace J'] [PreconnectedSpace J']
    (H : S.Plane) (H' : S'.Plane) (hS : Shrinks S) (hS' : Shrinks S') {F : Set (J × J')} (hFP : F ⊆ S.PC ×ˢ S'.PC) :
    (∃ h : J ≃ₜ J', ∀ p ∈ F, h p.1 = p.2) ↔ ∃ 𝒢, Consistent S S' 𝒢 ∧ F ∈ 𝒢 := by
  constructor
  · intro h; exact ⟨_, theoremE_block2 H H', hFP, h⟩
  · rintro ⟨𝒢, h, hF⟩
    obtain ⟨ch, M⟩ := exists_machine h
    obtain ⟨f, -, hf⟩ := theoremE_block7 M hS hS' hF
    exact ⟨f, hf⟩

/-- **The computation stops** (Theorem E(b)): `𝒢_0 ⊇ 𝒢_1 ⊇ …` becomes stationary after at most `2^{#P·#P'}` steps, and as soon as two consecutive families agree, this is the
largest consistent family -/
theorem stops (hP : S.PC.Finite) (hP' : S'.PC.Finite) :
    Antitone (gfam S S') ∧ IsGreatest {𝒢 | Consistent S S' 𝒢} (gmax S S') ∧ (∃ i ≤ 2 ^ (S.PC.ncard * S'.PC.ncard), gfam S S' (i + 1) = gfam S S' i) ∧
      ∀ i, gfam S S' (i + 1) = gfam S S' i → gfam S S' i = gmax S S' :=
  ⟨gfam_antitone, gmax_greatest, let ⟨_, i, hi, h, _⟩ := gfam_stops hP hP'; ⟨i, hi, h⟩, fun _ h => (gfam_stationary h).1⟩

end BlocksAddr
end Gasket
