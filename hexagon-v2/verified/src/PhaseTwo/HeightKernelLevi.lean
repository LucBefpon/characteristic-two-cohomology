import PhaseTwo.HeightKernelSystem
import PhaseTwo.HeightKernelAscent
import PhaseTwo.HeightKernelGeometric

/-! # Good filtrations of every height stage and every layer in the two geometric kernels -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.AstraSprint.Levi
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redL : L.Reductive) (ι : L.Hom G)
    {E : Type} [Field E] [Algebra K E] [CharP E 2]
open LeviCheck
variable [IsAlgClosed E] {P : (L.extendField E).Flag}
    (red : G.Reductive) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))


include hι

theorem ext_good (b : P.Data) (m : ℤ) :
    GoodAt (redL.extendField E) b
      (((G.extendField E).extUntwist (red.extendField E).smooth).alongHom
        (ι.scalarExtension E)).rep
      (Untwist.sub (extendSpace (G.scalarExt_extends E) (extStage redL ι (m-1))))
      (Untwist.sub (extendSpace (G.scalarExt_extends E) (extStage redL ι m))) m := by
  have h := (theoremB_levi_rational (redL.extendField E) (red.extendField E)
    (ι.scalarExtension E) (levi_geometric redL red hι E) b).1
  exact at_restriction (redL.extendField E) h m
    (ext_geometric redL ι red b (m-1)) (ext_geometric redL ι red b m)

theorem tate_good (b : P.Data) (m : ℤ) :
    GoodAt (redL.extendField E) b
      (((G.extendField E).tateUntwist (red.extendField E).smooth).alongHom
        (ι.scalarExtension E)).rep
      (Untwist.sub (extendSpace (G.scalarT_extends E) (tateStage redL ι (m-1))))
      (Untwist.sub (extendSpace (G.scalarT_extends E) (tateStage redL ι m))) m := by
  have h := (theoremB_levi_rational (redL.extendField E) (red.extendField E)
    (ι.scalarExtension E) (levi_geometric redL red hι E) b).2
  exact at_restriction (redL.extendField E) h m
    (tate_geometric redL ι red b (m-1)) (tate_geometric redL ι red b m)


end
end PhaseTwo.HeightKernel
