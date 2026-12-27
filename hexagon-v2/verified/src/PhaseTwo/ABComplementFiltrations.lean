import PhaseTwo.ABComplementGeometric
import PhaseTwo.ABDegreeTate

/-! # Theorem B for any scheme complement and any independent flags -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}
variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees


open PhaseTwo.ABDegree

variable [IsAlgClosed K]

theorem theoremB (redG : G.Reductive) {F : G.Flag} (d : F.Data)
    (redL : L.Reductive) (h : SchemeComplement ρ ι) {FL : L.Flag} (dL : FL.Data) :
    Rev59.Release.WeightsPackage redG d ∧
    LeviCheck.RationalRestriction dL (L.separating_of_smooth redL.smooth)
      ((G.extUntwist redG.smooth).alongHom ι) (L.extUntwist redL.smooth)
      (Untwist.extend ι.pullExt) ∧
    LeviCheck.RationalRestriction dL (L.separating_of_smooth redL.smooth)
      ((G.tateUntwist redG.smooth).alongHom ι) (L.tateUntwist redL.smooth)
      (Untwist.extend ι.pullT) := by
  obtain ⟨hp,hr⟩ := PhaseTwo.theoremB redG d
  exact ⟨hp,hr redL ι (SchemeComplement.levi h redL) dL⟩

theorem theoremB_degree (redL : L.Reductive) (redG : G.Reductive)
    (h : SchemeComplement ρ ι) {FL : L.Flag} (dL : FL.Data) (q : ℕ) :
    FiniteRestriction dL (L.separating_of_smooth redL.smooth)
      ((G.extUntwist redG.smooth).alongHom ι).rep (L.extUntwist redL.smooth).rep
      (restriction ι q) ∧
    FiniteRestriction dL (L.separating_of_smooth redL.smooth)
      ((G.tateUntwist redG.smooth).alongHom ι).rep (L.tateUntwist redL.smooth).rep
      (tateRestriction redL redG ι (SchemeComplement.levi h redL) q) :=
  ⟨ABDegree.theoremB_degree redL redG ι (SchemeComplement.levi h redL) dL q,
    ABDegree.theoremB_tateDegree redL redG ι (SchemeComplement.levi h redL) dL q⟩

end
end PhaseTwo.ABComplement
