import PhaseTwo.UpperFieldBorels
import CharTwo.SymbolSchemeFlags

/-! # Scheme Borels after geometric base change and opposition over K -/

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

omit [CharP K 2] in
theorem borel_over (v : H.Hom G) (h : v.ClosedImmersion) (s : H.Smooth)
    {P : Subgroup ((G.extendField L).Point L)} (hp : (G.extendField L).Borel P)
    (he : ((v.scalarExtension L).point (R := L)).range = ((Hull.incl P).point (R := L)).range) :
    (v.scalarExtension L).SchemeBorel := by
  let := h.finite_type
  have hs : (H.extendField L).Smooth := Smooth.extendField (G := H) L s
  exact (Hom.schemeBorel_iff _).mpr ⟨ABReview.closed_scalar L h,hs.reduced,by
    rw [he,Hull.rational P hp.1.1]; exact hp⟩

include hs red

theorem Matches.plus_borel : ((hs.plus red d).incl.scalarExtension L).SchemeBorel :=
  borel_over _ (hs.plus red d).immersion (hs.plus_smooth red d)
    ((frobTransport red L).flag F).positive ((hs.upper_pair red d).base L)

theorem Matches.minus_borel : ((hs.minus red d).incl.scalarExtension L).SchemeBorel :=
  borel_over _ (hs.minus red d).immersion (hs.minus_smooth red d)
    ((frobTransport red L).flag F).negative ((hs.lower_pair red d).base L)

theorem Matches.opposite_base (S : Type) [CommRing S] [Algebra L S] :
    (((hs.plus red d).incl.scalarExtension L).point (R := S)).range ⊓
      (((hs.minus red d).incl.scalarExtension L).point (R := S)).range =
      ((σ.scalarExtension L).point (R := S)).range := by
  rw [(hs.upper_pair red d).base,(hs.lower_pair red d).base,hs.torus_base red,
    plus_eq red d,minus_eq red d,Torus.half_intersection_scheme]

theorem Matches.opposite : (asSplit σ).Opposite (hs.plus red d) (hs.minus red d) := by
  intro S _ _
  have he : ((asSplit σ).hom S).range = (σ.point (R := S)).range := by
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,rfl⟩
    rintro ⟨z,rfl⟩
    exact ⟨_,congrArg σ.point (((torusCoordinates K F.rank).points S).symm_apply_apply z)⟩
  rw [← (hs.plus red d).range,← (hs.minus red d).range,he]
  apply Subgroup.ext
  intro x
  rw [Subgroup.mem_inf,← extend_mem L (hs.plus red d).immersion,
    ← extend_mem L (hs.minus red d).immersion,← extend_mem L (hs.maximal red).1,
    ← Subgroup.mem_inf,hs.opposite_base red d]

end PhaseTwo.UpperField
