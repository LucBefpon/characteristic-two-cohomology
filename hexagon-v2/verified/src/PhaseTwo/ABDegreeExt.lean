import PhaseTwo.ABDegreeCohomology
import CharTwo.DirectB

/-! # The good filtration of the actual cohomological restriction kernel -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Extension.ConstantRees
open CharTwo.Extension.TangentAndRees
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B}


variable [IsAlgClosed K]

theorem finite_piece (red : G.Reductive) (q : ℕ) : Module.Finite K (piece G q) := by
  obtain ⟨⟨F⟩,hF⟩ := (Direct.theoremB K).at_group G red
  obtain ⟨⟨d⟩,hd⟩ := hF F
  exact (hd d).finite_degree q

/-- For every Levi and every q, the restriction between the two
untwisted q-th cohomology modules is a rational surjection with finite
good filtrations of source, target and kernel. These statements use the
actual homogeneous Ext groups. -/
theorem theoremB_degree (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) {F : L.Flag} (d : F.Data) (q : ℕ) :
    FiniteRestriction d (L.separating_of_smooth redL.smooth)
      ((G.extUntwist redG.smooth).alongHom ι).rep (L.extUntwist redL.smooth).rep
      (restriction ι q) := by
  let := finite_piece redL q
  let := finite_piece redG q
  have h := (theoremB_levi_rational redL redG ι hι d).1
  obtain ⟨J,_⟩ := (Direct.at_flag d redL).ext_good
  exact compatible redL h J (retract_along (retract_ext redG q) ι)
    (retract_ext redL q) (pull_projector ι q) (fun _ => rfl)


end
end PhaseTwo.ABDegree
