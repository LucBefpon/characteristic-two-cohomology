import PhaseTwo.HeightKernelRings

/-! # The actual untwisted restriction kernel after arbitrary geometric extension -/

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


variable [IsAlgClosed E] {P : (L.extendField E).Flag}

theorem ext_geometric (red : G.Reductive) (b : P.Data) (m : ℤ) :
    Untwist.sub (extendSpace (G.scalarExt_extends E) (extStage redL ι m)) =
      LinearMap.ker (Untwist.extend (ι.scalarExtension E).pullExt).toLinearMap ⊓
        b.W (((G.extendField E).extUntwist (red.extendField E).smooth).alongHom
          (ι.scalarExtension E)).rep m := by
  rw [ext_scalar]
  let s : (G.extendField E).Smooth := (red.extendField E).smooth
  exact untwist_stage (redL.extendField E) (U := (G.extendField E).extAction.alongHom
    (ι.scalarExtension E)) _ b m
    (height_along (redL.extendField E) s _
      (((G.extendField E).extAction.frobenius_factor_iff s).mpr ((G.extendField E).extAction_frobenius s)) b m)

theorem tate_geometric (red : G.Reductive) (b : P.Data) (m : ℤ) :
    Untwist.sub (extendSpace (G.scalarT_extends E) (tateStage redL ι m)) =
      LinearMap.ker (Untwist.extend (ι.scalarExtension E).pullT).toLinearMap ⊓
        b.W (((G.extendField E).tateUntwist (red.extendField E).smooth).alongHom
          (ι.scalarExtension E)).rep m := by
  rw [tate_scalar]
  exact untwist_stage (redL.extendField E) (U := (G.extendField E).tateAction.alongHom
    (ι.scalarExtension E)) _ b m
    (height_along (redL.extendField E) (red.extendField E).smooth _
      ((G.extendField E).tate_factors (red.extendField E).smooth) b m)


end
end PhaseTwo.HeightKernel
