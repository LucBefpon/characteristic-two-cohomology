import ProjBridgeQuotient
import QuotAtlasLocalApplications

/-! The two marked families in the projective clause of Theorem 8.6.
No local orbit certificate, operator, divisor or section-ring result
is a premise of either application. -/
noncomputable section
namespace ProjBridge
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding QuotAtlas
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 165000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag}

/-- The actual first-untwist homogeneous space at a specified point. -/
def AtMark (red : G.Reductive) (Y : G.AlgebraAction B) (y : B →ₐ[K] K) : Prop :=
  ProjectiveEmbeddings red (firstUntwist Y red.smooth) (firstRoot red Y y)

theorem of_local [Algebra.FiniteType K B] {red : G.Reductive} {d : F.Data}
    {Y : G.AlgebraAction B} {y : B →ₐ[K] K} {n : ℕ}
    (h : LocalConclusion red d Y y n) : AtMark red Y y := by
  obtain ⟨_,_,_,_,_,he⟩ := h
  exact of_embeddings he

theorem theorem8_6_projective (red : G.Reductive) (d : F.Data) (x : Null G) :
    AtMark red (lieAct red x) (atRep x.property) ∧
      AtMark red (groupAction red x) (groupPoint red x) := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,hl,hg⟩ := theorem8_6_local red d x
  exact ⟨of_local hl,of_local hg⟩

theorem theorem8_6_group_projective (red : G.Reductive) (d : F.Data)
    (t : {t : G.Point K // t^2 = 1}) :
    let x := psiPoint red t
    AtMark red (groupAction red x) (groupPoint red x) := by
  let := PhaseTwo.Multiplicity.group_finite red (psiPoint red t)
  obtain ⟨_,_,_,h⟩ := theorem8_6_group_local red d t
  exact of_local h

end ProjBridge
end
