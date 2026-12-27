import PhaseTwo.NormalFieldIntermediate
import PhaseTwo.SquarePairDomains
import PhaseTwo.DExtension

/-! # A good equivariant intermediate algebra forces the absolute criterion -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.Geometric
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K A B C : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} (d : F.Data)
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

def GoodAt (Y : G.AlgebraAction C) : Prop :=
  Nonempty (d.GoodFiltration (HeightField.action L Y))

def GoodIntermediateAt (X : G.AlgebraAction B) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : G.AlgebraAction R) (i : B →ₐ[K] R),
    Rep.Intermediate X Y i ∧ GoodAt d Y

def GoodSubalgebraAt (Y : G.AlgebraAction C) (i : B →ₐ[K] C) : Prop :=
  ∃ S : Subalgebra K C, i.range ≤ S ∧ ∃ Z : G.AlgebraAction S,
    Z.Equivariant Y S.val ∧ GoodAt d Z

theorem geometric_criterion :
    Rep.GoodIntermediate d ((G.extendField L).coneAction (red.extendField L).smooth) ↔
      DerivedCover.Absolute red :=
  (Rep.cone_intermediate_iff _ d).trans
    ((CharTwo.PhaseTwo.AC.independent_iff_typeACEtaleCover _).trans (absolute_closed_iff L red))

theorem absolute_of_intermediate
    (h : GoodIntermediateAt d (G.coneAction red.smooth)) : DerivedCover.Absolute red := by
  obtain ⟨C,_,_,Y,i,hi,hg⟩ := h
  let := (SquarePair.tensor_domains red L).1
  let := (SquarePair.domains (red.extendField L)).1
  have hb := G.scalarCone_extends L red.smooth
  have hc := Scalar.Extends.original K L C
  have hx := hb.coaction_of_point (G.coneAction red.smooth)
    ((G.extendField L).coneAction (red.extendField L).smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth)
  exact (geometric_criterion red d).mp ⟨L ⊗[K] C,inferInstance,inferInstance,HeightField.action L Y,
    induced hb hc i,scalar_intermediate hb hc hx (HeightField.action_scalar L Y)
      (induced_apply hb hc i) hi,hg⟩

end PhaseTwo.NormalField
