import PhaseTwo.ABDegreeExt
import PhaseTwo.ABDegreeConjugate

/-! # Good filtrations in the canonical homogeneous Tate pieces -/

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


abbrev move (red : G.Reductive) := (Untwist.equiv (splitting red)).toLinearEquiv

abbrev tatePiece (red : G.Reductive) (q : ℕ) : Submodule K (Untwist K G.T) :=
  (piece G q).map (move red).toLinearMap

def tateProjector (red : G.Reductive) (q : ℕ) : Module.End K (Untwist K G.T) :=
  conjugate (move red) (projector G q)

variable [IsAlgClosed K]

theorem retract_tate (red : G.Reductive) (q : ℕ) :
    Retracts (G.tateUntwist red.smooth).rep (tateProjector red q) (tatePiece red q) ⊤ := by
  refine (retract_ext red q).conjugate_top (move red) ?_
  intro g x
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep]
  exact ((splitting_spec red).equivariant.untwist red.smooth
    ((G.extAction.frobenius_factor_iff red.smooth).mpr (G.extAction_frobenius red.smooth))
    (G.tate_factors red.smooth)).act g x

theorem finite_tatePiece (red : G.Reductive) (q : ℕ) : Module.Finite K (tatePiece red q) := by
  let := finite_piece red q
  exact finite_image (move red).toLinearMap (piece G q)

variable (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι)

include hι in
theorem pull_move (x : Untwist K G.FirstExt) :
    Untwist.extend ι.pullT (move redG x) = move redL (Untwist.extend ι.pullExt x) :=
  congrArg (Untwist.of K _) (CharTwo.AstraSprint.Levi.splitting_levi redL redG ι hι
    (splitting_spec redL) (splitting_spec redG) x.val)

include hι in
theorem pull_tateProjector (q : ℕ) (x : Untwist K G.T) :
    Untwist.extend ι.pullT (tateProjector redG q x) =
      tateProjector redL q (Untwist.extend ι.pullT x) := by
  obtain ⟨y,rfl⟩ := (move redG).surjective x
  unfold tateProjector
  rw [conjugate_apply,pull_move redL redG ι hι,pull_move redL redG ι hι,
    conjugate_apply,pull_projector]

include hι in
theorem pull_tatePiece (q : ℕ) (x : tatePiece redG q) :
    Untwist.extend ι.pullT x.val ∈ tatePiece redL q := by
  obtain ⟨y,hy,e⟩ := x.property
  refine ⟨_,(restriction ι q ⟨y,hy⟩).property,?_⟩
  rw [← e]
  exact (pull_move redL redG ι hι y).symm

def tateRestriction (hι : IsLevi ι) (q : ℕ) :
    tatePiece redG q →ₗ[K] tatePiece redL q :=
  ((Untwist.extend ι.pullT).toLinearMap.domRestrict _).codRestrict _
    (pull_tatePiece redL redG ι hι q)

/-- The same strengthened statement for the homogeneous Tate pieces
determined by the unique equivariant splitting. -/
theorem theoremB_tateDegree {F : L.Flag} (d : F.Data) (q : ℕ) :
    FiniteRestriction d (L.separating_of_smooth redL.smooth)
      ((G.tateUntwist redG.smooth).alongHom ι).rep (L.tateUntwist redL.smooth).rep
      (tateRestriction redL redG ι hι q) := by
  let := finite_tatePiece redL q
  let := finite_tatePiece redG q
  have h := (theoremB_levi_rational redL redG ι hι d).2
  obtain ⟨J,_⟩ := (Direct.at_flag d redL).tate_good
  exact compatible redL h J (retract_along (retract_tate redG q) ι)
    (retract_tate redL q) (pull_tateProjector redL redG ι hι q) (fun _ => rfl)


end
end PhaseTwo.ABDegree
