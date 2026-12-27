import PhaseTwo.OrbitFieldMarkedPairNatural

/-! The finite quotient by geometric conjugacy of the rational points on either side. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)

/-- Quotient of rational points by geometric conjugacy. -/
def coneRelation : Setoid (Null G) := Setoid.ker (coneIdealAt red)

def groupRelation : Setoid (Invol G) := Setoid.ker (groupIdealAt red)

abbrev ConeClasses := Quotient (coneRelation red)

abbrev GroupClasses := Quotient (groupRelation red)

def coneClass (u : Null G) : ConeClasses red := Quotient.mk _ u

def groupClass (v : Invol G) : GroupClasses red := Quotient.mk _ v

theorem coneClass_eq (D : Type) [Field D] [Algebra K D] [CharP D 2] [IsAlgClosed D]
    (p q : Null G) : coneClass red p = coneClass red q ↔
      ∃ g, extendNull red D q = tr (extendNull red D p) g :=
  Quotient.eq.trans (cone_conjugate_iff red D p q)

theorem groupClass_eq (D : Type) [Field D] [Algebra K D] [CharP D 2] [IsAlgClosed D]
    (p q : Invol G) : groupClass red p = groupClass red q ↔
      IsConj (extendPoint D p.val) (extendPoint D q.val) :=
  Quotient.eq.trans (group_conjugate_iff red D p q)

def coneLabel : ConeClasses red ↪ coneClosures red where
  toFun := Quotient.lift (fun p => ⟨coneIdealAt red p,cone_point red _⟩)
    (fun _ _ h => Subtype.ext h)
  inj' := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q => exact fun h => Quotient.sound (congrArg Subtype.val h)

def groupLabel : GroupClasses red ↪ involutionClosures red where
  toFun := Quotient.lift (fun p => ⟨groupIdealAt red p,group_point red _⟩)
    (fun _ _ h => Subtype.ext h)
  inj' := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q => exact fun h => Quotient.sound (congrArg Subtype.val h)

theorem finite_cone_classes : Finite (ConeClasses red) := by
  let := finite_cone red
  exact Finite.of_injective _ (coneLabel red).injective

theorem finite_group_classes : Finite (GroupClasses red) := by
  let := finite_group red
  exact Finite.of_injective _ (groupLabel red).injective

end
end PhaseTwo.OrbitFieldMarkedPair
