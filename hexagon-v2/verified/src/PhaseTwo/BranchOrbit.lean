import PhaseTwo.Branch
import PhaseTwo.BranchDiagonal
import PhaseTwo.OrbitFace

/-!
# The local chart criterion on the actual paired closures
-/
namespace PhaseTwo.Branch
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines PhaseTwo.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing R] [Algebra K R]

omit [IsAlgClosed K] [CharP K 2] [Algebra K R] in
theorem Detects.of_strong (h : StronglyFRegular R) : Detects R := by
  let := h.domain
  let := h.char
  exact detects_of_strong (RingHom.id R) Function.injective_id (fun r => ⟨r^2,rfl⟩) h

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem detects_of_invariant [IsDomain R] (Y : G.AlgebraAction R)
    (h : StronglyFRegular Y.firstInvariants) : Detects R := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  exact detects_of_strong Y.firstInvariants.val.toRingHom Subtype.val_injective
    (fun r => ⟨⟨_,Y.squares_le (sq_mem K r)⟩,rfl⟩) h

theorem lie_detects (red : G.Reductive) (x : Null G) : Detects (Coord x.property) := by
  let := coord_domain red x
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨_,⟨_,hl,_⟩,_⟩ := paired_face.{0} red d x
  exact detects_of_invariant (lieAct red x) hl.ring.strong

theorem group_detects (red : G.Reductive) (x : Null G) : Detects (GroupCoord red x) := by
  let := group_domain red x
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨_,⟨_,_,hg⟩,_⟩ := paired_face.{0} red d x
  exact detects_of_invariant (groupAction red x) hg.ring.strong

theorem lie_ring_detects (red : G.Reductive) (x : Null G) : Detects (lieRing red x) := by
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨_,⟨_,hl,_⟩,_⟩ := paired_face.{0} red d x
  exact Detects.of_strong hl.ring.strong

theorem group_ring_detects (red : G.Reductive) (x : Null G) : Detects (groupRing red x) := by
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨_,⟨_,_,hg⟩,_⟩ := paired_face.{0} red d x
  exact Detects.of_strong hg.ring.strong

end
end PhaseTwo.Branch

