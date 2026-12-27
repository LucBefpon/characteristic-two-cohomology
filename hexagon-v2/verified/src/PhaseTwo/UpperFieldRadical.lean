import PhaseTwo.UpperFieldIntrinsic
import PhaseTwo.UpperFieldBorel
import CharTwo.VertexUpperRadical

/-!
# The intrinsic criterion for an arbitrary geometric Borel radical

Only the group and the subgroup are required over K. On extending
scalars they may be presented via any geometric Borel and its scheme
unipotent radical. All test algebras detect the same subgroup.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField
variable (red : G.Reductive) {v : H.Hom G.frobeniusTwist}
    (P : (G.frobeniusTwist.extendField L).Flag)

theorem intrinsic_base (d : P.Data) (hv : v.ClosedImmersion)
    (h : Upper v (ordinaryFlag red P)) (S : Type) [CommRing S] [Algebra L S] :
    ((v.scalarExtension L).point (R := S)).range =
      (d.upperInclusion.point (R := S)).range := by
  have hv' := ABReview.closed_scalar L hv
  have he : ((v.scalarExtension L).point (R := L)).range = d.upperGroup := by
    apply SetLike.coe_injective
    exact ((upper_iff red P).mp h).2.trans
      (d.radicals ((twist_red red).extendField L)).1
  rw [hv'.image_hull h.sep,he]

variable {C : Type} [CommRing C] [Algebra L C] [IsReduced C] {D : AffineGroup L C}
    {f : D.Hom (G.frobeniusTwist.extendField L)} {u : (H.extendField L).Hom D}
    (hf : f.ClosedImmersion) (hu : u.UnipotentRadical) (he : v.scalarExtension L = f.comp u)

include hf hu he

theorem intrinsic_radical (hp : (f.point (R := L)).range = P.plus) :
    Upper v (ordinaryFlag red P) := by
  have red' := (twist_red red).extendField L
  let := hf.finite_type
  let := hu.closed.finite_type
  obtain ⟨d⟩ := P.data_exists red'
  apply (upper_iff red P).mpr
  refine ⟨separating_of_smooth _ hu.smooth,?_⟩
  rw [he,d.radical_range red' hf hp hu,d.upperPoints red']

include red in
theorem arbitrary_radical
    (hp : (G.frobeniusTwist.extendField L).Borel (f.point (R := L)).range) :
    ∃ F : (G.extendField L).Flag, Upper v F := by
  obtain ⟨Q,hQ⟩ := borel_flag ((twist_red red).extendField L) hp
  exact ⟨_,intrinsic_radical red Q hf hu he hQ.symm⟩

end PhaseTwo.UpperField
