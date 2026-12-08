import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

open scoped BigOperators

open Classical in
/-- Vertex weight is the incoming label sum minus the outgoing label sum. -/
noncomputable def SixNodeThreeCycles.weight {V : Type} [Fintype V]
    (D : Digraph V) (f : V → ℤ) (x : V) : ℤ :=
  (∑ y, if y ∈ {y | D.Adj y x} then f y else 0) -
    (∑ y, if y ∈ {y | D.Adj x y} then f y else 0)

/-- A consecutive bijection with one common weight. That weight is zero on an
oriented graph, as recorded after Definition 1.2. -/
def SixNodeThreeCycles.IsDDMLabeling {V : Type} [Fintype V]
    (D : Digraph V) (f : V → ℤ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℕ, ∀ v, weight D f v = (k : ℤ)

/-- The first coordinate identifies one of the three cycles. -/
abbrev SixNodeThreeCycles.Positions (L : ℕ) := Fin 3 × Fin L

/-- Each arc points to the cyclic successor within the same component. -/
def SixNodeThreeCycles.cycles (L : ℕ) [NeZero L] : Digraph (Positions L) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

/-- Definition 1.4 at shift zero. Positive ornament weights send arcs to
the corresponding base vertex and negative weights receive arcs from it. -/
noncomputable def SixNodeThreeCycles.weightedJoin {V W : Type} [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => weight H h x = -g v
    | .inr x, .inl v => weight H h x = g v

open Classical in
/-- Definition 1.5 with exactly six distinct base vertices incident to
cross arcs. The combined labeling preserves both given label functions. -/
def SixNodeThreeCycles.Attaches {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
    (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
  (∀ x, weight H h x = 0 ∨ ∃ v, |weight H h x| = g v) ∧
  let joined := weightedJoin G g H h
  Std.Asymm joined.Adj ∧
  IsDDMLabeling joined (Sum.elim g h) ∧
  (Finset.univ.filter fun v => ∃ x,
    joined.Adj (.inl v) (.inr x) ∨ joined.Adj (.inr x) (.inl v)).card = 6

/-- Feasibility quantifies over all finite oriented bases with a given DDM
labeling, and requires one joint labeling of the three cycles. -/
def SixNodeThreeCycles.feasibleLengths : Set ℕ :=
  {L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        ∃ h, Attaches G g (cycles L) h}

def wishpool_target_prop : Prop :=
  IsLeast SixNodeThreeCycles.feasibleLengths 7
