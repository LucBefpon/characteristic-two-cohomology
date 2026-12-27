import PhaseTwo.GroundFiltrationKnown

/-! # The finite geometric good filtration of the restricted source -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open HeightField HeightKernel UpperField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
open LeviCheck ABDegree
variable [IsAlgClosed K]
variable {F : H.Flag} (d : F.Data) (hι : IsLevi ι)
include redH hι


theorem ext_restricted (q : ℕ) :
    Known redH d ((G.extUntwist red.smooth).alongHom ι).rep (piece G q)
      (sourceCount ι red d q) := by
  let := finite_piece red q
  obtain ⟨J,_⟩ := (theoremB_levi_rational redH red ι hι d).1.source
  exact ⟨(retract_along (retract_ext red q) ι).finiteGood redH (algebra_sub J).some,
    fun _ => rfl⟩

theorem tate_restricted (q : ℕ) :
    Known redH d ((G.tateUntwist red.smooth).alongHom ι).rep (ABDegree.tatePiece red q)
      (sourceCount ι red d q) := by
  let := finite_tatePiece red q
  obtain ⟨J,_⟩ := (theoremB_levi_rational redH red ι hι d).2.source
  exact ⟨(retract_along (retract_tate red q) ι).finiteGood redH (algebra_sub J).some,
    tate_source ι red d q⟩

theorem bar_restricted (q : ℕ) :
    Known redH d ((G.cupUntwist red.smooth).alongHom ι).rep (Untwist.sub (G.Hq q))
      (sourceCount ι red d q) := by
  rw [← bar_preimage]
  exact (ext_restricted redH ι red d hι q).preimage (Untwist.equiv G.barExt).toLinearEquiv
    (bar_action ι red)

end
end PhaseTwo.GroundFiltration
