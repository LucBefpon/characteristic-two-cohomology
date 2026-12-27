import PhaseTwo.NormalOrbitChange

/-! # Split models of a single height with multiplicity one -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

structure Split (d : F.Data) (W : G.Representation N) (m : ℤ) where
  support : Finset d.Λ
  height : ∀ i ∈ support, d.height i.val = m
  cells : Rows W (↥support) (fun i => ↥(induced d i.val.val)) (fun _ => 1)
  test : ∀ i : support, (cells.act i).TestMap G.leftRegular.rep (induced d i.val.val).subtype

namespace Split
variable (s : Split d W m)

def read (i : s.support) : N →ₗ[E] induced d i.val.val := s.cells.read i 0

theorem read_zero (i : s.support) (x : N) :
    s.cells.columns.p i x = 0 ↔ s.read i x = 0 := by
  change s.cells.row i x = 0 ↔ _
  rw [s.cells.row_eq_zero]
  exact ⟨fun h => h 0,fun h k => by rw [Subsingleton.elim k 0]; exact h⟩

theorem read_action (u : G.Dual) (x : N) (i : s.support) :
    s.read i (W.action u x) = (s.cells.act i).action u (s.read i x) :=
  s.cells.read_action _ _ _ _

theorem read_ext {x y : N} (h : ∀ i, s.read i x = s.read i y) : x = y :=
  s.cells.ext fun i k => by rw [Subsingleton.elim k 0]; exact h i

theorem read_onto (z : (i : s.support) → induced d i.val.val) :
    ∃ x : N, ∀ i, s.read i x = z i := by
  obtain ⟨x,hx⟩ := s.cells.e.surjective (fun i _ => z i)
  exact ⟨x,fun i => congrFun (congrFun hx i) 0⟩

theorem finite [Algebra.FiniteType E C] [CharP L 2] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
    (s : Split d W m) : Module.Finite E N := by
  let : ∀ i : s.support, Module.Finite E (induced d i.val.val) :=
    fun i => (section_rank hs red d i.val.val).1
  exact Module.Finite.equiv s.cells.e.symm

end Split

variable [CharP E 2] [Algebra.FiniteType E C] [CharP L 2] {red : G.Reductive}
    {R D : Type} [CommRing R] [Algebra E R] [CommRing D] [Algebra L D]
    {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction D}
    {σ : (splitTorus E F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
    {f : R →+* D} {hb : Scalar.Extends E L f}

def split (q : Level red X Y d m hb) (v : LayerPair red X m) : Split d v.layer m where
  support := q.labels
  height := q.ht
  cells := rows hs q v
  test := cell_test q

end PhaseTwo.NormalOrbit
