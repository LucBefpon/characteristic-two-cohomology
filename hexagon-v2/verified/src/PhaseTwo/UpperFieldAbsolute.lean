import PhaseTwo.UpperFieldGreatest
import PhaseTwo.UpperFieldComplete

/-!
# The highest-vector theorem at any geometrically maximal unipotent

This version of the input does not name a Borel, a flag or a torus.
The output also identifies the subgroup constructed from a split
torus as a genuine geometric maximal unipotent on all test algebras.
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
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)
variable {v : H.Hom G.frobeniusTwist}

theorem Upper.range (h : Upper v F) :
    (((v.scalarExtension L).point (R := L)).range :
      Set ((G.frobeniusTwist.extendField L).Point L)) = ((frobTransport red L).flag F).U := by
  let p := frobTransport red L
  apply Set.ext
  intro z
  obtain ⟨x,rfl⟩ := p.points.surjective z
  refine (h.image _).trans (Iff.trans ?_ (p.flag_upper F x).symm)
  constructor
  · rintro ⟨y,hy,he⟩
    exact (show y = x from p.points.injective he) ▸ hy
  exact fun hx => ⟨x,hx,rfl⟩

include red

theorem Upper.maximal (h : Upper v F) (hv : v.ClosedImmersion) :
    MaximalUnipotent (v.scalarExtension L) :=
  maximal_of_upper ((twist_red red).extendField L) (ABReview.closed_scalar L hv)
    h.sep (h.range red)

theorem geometric_maximal :
    MaximalUnipotent (v.scalarExtension L) ↔
      v.ClosedImmersion ∧ ∃ F : (G.extendField L).Flag, Upper v F := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := h.upper ((twist_red red).extendField L)
    exact ⟨closed_descent h.closed,ordinaryFlag red P,(upper_iff red P).mpr ⟨h.sep,hP⟩⟩
  rintro ⟨hv,F,h⟩
  exact h.maximal red hv

theorem highest_maximal (hv : MaximalUnipotent (v.scalarExtension L)) :
    ∃ (F : (G.extendField L).Flag) (d : F.Data), Upper v F ∧ Nonempty (Triple red v d) := by
  obtain ⟨_,F,h⟩ := (geometric_maximal red).mp hv
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  exact ⟨F,d,h,highest red h d⟩

theorem Matches.maximal_upper :
    MaximalUnipotent ((hs.subgroup red d).incl.scalarExtension L) :=
  (hs.subgroup_upper red d).maximal red (hs.subgroup red d).immersion

end PhaseTwo.UpperField
