import Gasket.Sphere
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.OrderOfElement

/-!
# The two definitions of a generalized Sierpiński gasket (Section 5.2)

`IsDRSGasket` is Definition 5.2 (constructive, after Devaney, Rocha and Siegmund 2007), `IsHXYGasket` is Definition 5.3 (axiomatic, He, Xiao and
Yang 2025). Both speak about arbitrary subsets of the sphere; the maps `R_{λ,n,m}` do not occur in this file.
-/

namespace Gasket

open Set Function Topology

/-- `D` is a closed topological disc; the curve which bounds the model disc is mapped onto the boundary of `D` in the sphere. -/
def IsDisc (D : Set Sph) : Prop :=
  ∃ e : ℂ → Sph, ContinuousOn e (Metric.closedBall 0 1) ∧ InjOn e (Metric.closedBall 0 1) ∧ e '' Metric.closedBall 0 1 = D ∧
    e '' Metric.sphere 0 1 = frontier D

/-- `U` is an open Jordan domain: open, connected, bounded by a Jordan curve. -/
def IsJordanDomain (U : Set Sph) : Prop :=
  IsOpen U ∧ IsConnected U ∧ ∃ e : UnitAddCircle → Sph, Continuous e ∧ Injective e ∧ range e = frontier U

/-- The corners of the domain `P w` which is removed from the disc `D w`. -/
def corner {N : ℕ} (D P : List (ZMod N) → Set Sph) (w : List (ZMod N)) : Set Sph := closure (P w) ∩ frontier (D w)

/-- The recursive construction of Definition 5.2, starting with the disc `D []`. The discs of stage `k` are the `D w` with `|w| = k`; from each of
them the Jordan domain `P w` is removed, and the `N` discs `D (w ++ [l])` remain. The conditions (1) and (2) of the definition are stated in the
strongest reading: the rotation `ρ` of order `N` permutes the discs of each stage and the removed domains of each stage; and exactly `m` corners of
`P (w ++ [l])` lie on the boundary of `P w`, all in one edge, that is in one connected part of `∂P w` without the corners of `P w`. -/
structure Construction (N m : ℕ) (D P : List (ZMod N) → Set Sph) (ρ : Sph ≃ₜ Sph) : Prop where
  disc : ∀ w, IsDisc (D w)
  jordan : ∀ w, IsJordanDomain (P w)
  sub : ∀ w, closure (P w) ⊆ D w
  corners : ∀ w, (corner D P w).ncard = N
  split : ∀ w, D w \ P w = ⋃ l, D (w ++ [l])
  /-- two of the remaining discs meet at most in corners of the removed domain -/
  meet : ∀ w i j, i ≠ j → D (w ++ [i]) ∩ D (w ++ [j]) ⊆ corner D P w
  order : orderOf ρ = N
  symm : ∀ w, ∃ w', w'.length = w.length ∧ ρ '' D w = D w' ∧ ρ '' P w = P w'
  parent : ∀ w l, (corner D P (w ++ [l]) ∩ frontier (P w)).ncard = m
  edge : ∀ w l, ∃ A, IsPreconnected A ∧ A ⊆ frontier (P w) \ corner D P w ∧ corner D P (w ++ [l]) ∩ frontier (P w) ⊆ A

/-- **Definition 5.2**: `X` consists of the points of a closed disc which are never removed. -/
def IsDRSGasket (N m : ℕ) (X : Set Sph) : Prop :=
  3 ≤ N ∧ 1 ≤ m ∧ m < N ∧ ∃ D P ρ, Construction N m D P ρ ∧ X = D [] \ ⋃ w, P w

/-- The complementary components of `K`. -/
def Comps (K : Set Sph) : Set (Set Sph) := {U | ∃ x ∈ Kᶜ, U = connectedComponentIn Kᶜ x}

/-- The contact graph: the vertices are the complementary components, and two of them are joined if they touch. -/
def contactGraph (K : Set Sph) : SimpleGraph (Comps K) where
  Adj U V := U ≠ V ∧ (frontier (U : Set Sph) ∩ frontier (V : Set Sph)).Nonempty
  symm := ⟨fun U V h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The conditions (1) to (4) of Definition 5.3. -/
structure HXYProps (K : Set Sph) : Prop where
  jordan : ∀ U ∈ Comps K, IsJordanDomain U
  bound : ∃ M : ℕ, 1 ≤ M ∧ ∀ U ∈ Comps K, ∀ V ∈ Comps K, U ≠ V → (frontier U ∩ frontier V).encard ≤ M
  no_three : ∀ U ∈ Comps K, ∀ V ∈ Comps K, ∀ W ∈ Comps K, U ≠ V → U ≠ W → V ≠ W → frontier U ∩ frontier V ∩ frontier W = ∅
  graph : (contactGraph K).Connected

/-- **Definition 5.3**: a locally connected continuum with empty interior and the properties (1) to (4). -/
structure IsHXYGasket (K : Set Sph) : Prop extends HXYProps K where
  compact : IsCompact K
  connected : IsConnected K
  locally_connected : LocallyConnectedSpace K
  interior_empty : interior K = ∅

end Gasket
