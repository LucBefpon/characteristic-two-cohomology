import PhaseTwo.HeightIsogenyField
import CharTwo.CentralImages
import CharTwo.BarFunctorScalar

/-! # Strict injections of the three cohomological algebras over the given field -/
namespace PhaseTwo.HeightIsogeny
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra.FiniteType K A] [Algebra.FiniteType K B] {H : AffineGroup K A} {G : AffineGroup K B}
  {π : H.Hom G}
variable (redH : H.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)

include redH redG hπ

theorem injective_Ext : Function.Injective π.pullExt := by
  let L := AlgebraicClosure K
  let p := Clauses.centralIsogeny_scalarExtension L hπ
  intro x y he
  apply (G.scalarExt_extends L).injective
  apply p.pullExt_injective (redH.extendField L) (redG.extendField L)
  rw [π.scalarExt_natural L,π.scalarExt_natural L,he]

theorem reflect_Ext (m : ℤ) (x : G.FirstExt) :
    π.pullExt x ∈ (height redH H.extAction).space m ↔
      x ∈ (height redG G.extAction).space m :=
  reflect redH redG hπ π.ext_over (injective_Ext redH redG hπ) m x

theorem injective_T : Function.Injective π.pullT := by
  let L := AlgebraicClosure K
  let p := Clauses.centralIsogeny_scalarExtension L hπ
  intro x y he
  apply (G.scalarT_extends L).injective
  apply p.pullT_injective (redH.extendField L) (redG.extendField L)
  rw [BarFunctor.pullT_scalar π L,BarFunctor.pullT_scalar π L,he]

theorem reflect_T (m : ℤ) (x : G.T) :
    π.pullT x ∈ (height redH H.tateAction).space m ↔
      x ∈ (height redG G.tateAction).space m :=
  reflect redH redG hπ π.tate_over (injective_T redH redG hπ) m x

theorem injective_H : Function.Injective π.pullH := by
  let L := AlgebraicClosure K
  let p := Clauses.centralIsogeny_scalarExtension L hπ
  intro x y he
  apply (G.scalarBarH_extends L).injective
  apply p.pullH_injective (redH.extendField L) (redG.extendField L)
  rw [π.scalarBarH_natural L,π.scalarBarH_natural L,he]

theorem reflect_H (m : ℤ) (x : G.H) :
    π.pullH x ∈ (height redH H.cupAction).space m ↔
      x ∈ (height redG G.cupAction).space m :=
  reflect redH redG hπ π.cup_over (injective_H redH redG hπ) m x

end
end PhaseTwo.HeightIsogeny
