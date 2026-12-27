import PhaseTwo.HeightKernelBigraded
import CharTwo.BarScalarRational

/-! # Extension of the degree and height intersections and of their literal kernels -/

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
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open _root_.PhaseTwo.CohomologyHeight _root_.PhaseTwo.ABReview
variable (red : G.Reductive) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))

theorem extend_tatePiece (E : Type) [Field E] [Algebra K E] [CharP E 2] (q : ℕ) :
    extendSpace (G.scalarT_extends E) (tatePiece red q) =
      tatePiece (red.extendField E) q := by
  have h : extendSpace (G.scalarExt_extends E) (G.FirstExtq q) =
      (G.extendField E).FirstExtq q := G.extendExt_degree E q
  rw [tatePiece,tatePiece]
  exact (extend_image (p := (splitting red).toAlgHom)
    (q := (splitting (red.extendField E)).toAlgHom) (G.scalarExt_extends E)
    (G.scalarT_extends E) (splitting_scalar red E) (G.FirstExtq q)).trans
    (congrArg (Submodule.map (splitting (red.extendField E)).toLinearMap) h)

variable (E)

abbrev extJoint (q : ℕ) (m : ℤ) := LinearMap.ker ι.pullExt.toLinearMap ⊓ extPart redL ι q m

theorem extPart_scalar (q : ℕ) (m : ℤ) :
    extendSpace (G.scalarExt_extends E) (extPart redL ι q m) =
      extPart (redL.extendField E) (ι.scalarExtension E) q m := by
  rw [extPart,extPart,extend_inter,half_space,half_space,
    height_scalar (G.scalarExt_extends E)
      (along_scalar (G.scalarExt_extends E) (G.scalarExt_coaction E) ι) redL]
  exact congrArg (fun R => R ⊓ _) (G.extendExt_degree E q)

theorem extJoint_scalar (q : ℕ) (m : ℤ) :
    extendSpace (G.scalarExt_extends E) (extJoint redL ι q m) =
      extJoint (redL.extendField E) (ι.scalarExtension E) q m := by
  rw [extJoint,extJoint,extend_inter,extPart_scalar,extend_kernel
    (G.scalarExt_extends E) (L.scalarExt_extends E) (ι.scalarExt_natural E)]

def extJoint_equiv (q : ℕ) (m : ℤ) :
    E ⊗[K] (extJoint redL ι q m) ≃ₗ[E]
      extJoint (redL.extendField E) (ι.scalarExtension E) q m :=
  restrictSpace _ _ _ (extJoint_scalar redL ι E q m)

abbrev barJoint (q : ℕ) (m : ℤ) := LinearMap.ker ι.pullH.toLinearMap ⊓ barPart redL ι q m

theorem barPart_scalar (q : ℕ) (m : ℤ) :
    extendSpace (G.scalarBarH_extends E) (barPart redL ι q m) =
      barPart (redL.extendField E) (ι.scalarExtension E) q m := by
  rw [barPart,barPart,extend_inter,half_space,half_space,
    height_scalar (G.scalarBarH_extends E)
      (along_scalar (G.scalarBarH_extends E) (G.scalarBarH_coaction E) ι) redL]
  exact congrArg (fun R => R ⊓ _) (G.extendBarH_degree E q)

theorem barJoint_scalar (q : ℕ) (m : ℤ) :
    extendSpace (G.scalarBarH_extends E) (barJoint redL ι q m) =
      barJoint (redL.extendField E) (ι.scalarExtension E) q m := by
  rw [barJoint,barJoint,extend_inter,barPart_scalar,extend_kernel
    (G.scalarBarH_extends E) (L.scalarBarH_extends E) (ι.scalarBarH_natural E)]

def barJoint_equiv (q : ℕ) (m : ℤ) :
    E ⊗[K] (barJoint redL ι q m) ≃ₗ[E]
      barJoint (redL.extendField E) (ι.scalarExtension E) q m :=
  restrictSpace _ _ _ (barJoint_scalar redL ι E q m)

abbrev tateJoint (q : ℕ) (m : ℤ) := LinearMap.ker ι.pullT.toLinearMap ⊓ tatePart redL ι red q m

theorem tatePart_scalar (q : ℕ) (m : ℤ) :
    extendSpace (G.scalarT_extends E) (tatePart redL ι red q m) =
      tatePart (redL.extendField E) (ι.scalarExtension E) (red.extendField E) q m := by
  rw [tatePart,tatePart,extend_inter,half_space,half_space,
    height_scalar (G.scalarT_extends E)
      (along_scalar (G.scalarT_extends E) (G.scalarT_coaction E) ι) redL]
  exact congrArg (fun R => R ⊓ _) (extend_tatePiece red E q)

theorem tateJoint_scalar (q : ℕ) (m : ℤ) :
    extendSpace (G.scalarT_extends E) (tateJoint redL ι red q m) =
      tateJoint (redL.extendField E) (ι.scalarExtension E) (red.extendField E) q m := by
  rw [tateJoint,tateJoint,extend_inter,tatePart_scalar,extend_kernel
    (G.scalarT_extends E) (L.scalarT_extends E) (BarFunctor.pullT_scalar ι E)]

def tateJoint_equiv (q : ℕ) (m : ℤ) :
    E ⊗[K] (tateJoint redL ι red q m) ≃ₗ[E]
      tateJoint (redL.extendField E) (ι.scalarExtension E) (red.extendField E) q m :=
  restrictSpace _ _ _ (tateJoint_scalar redL ι E red q m)



end
end PhaseTwo.HeightKernel
