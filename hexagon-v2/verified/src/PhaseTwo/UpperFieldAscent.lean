import PhaseTwo.UpperFieldConnected
import CharTwo.VertexMatrixConeLinear

/-! # Base extension and reflection of unipotent subgroup schemes -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
variable {L : Type} [Field L] [Algebra K L] [Algebra.FiniteType K A]

theorem scheme_unipotent (h : H.FixedVectors) (v : H.Hom G) : v.SchemeUnipotent := by
  obtain ⟨M,hm,V,hv,_⟩ := G.closed_linear_realization
  let := hm
  exact ⟨M,inferInstance,inferInstance,V,hm,hv,fun S _ _ x => ⟨_,h.unipotent_matrices v V S x⟩⟩

variable [CharP K 2] [CharP L 2] [IsAlgClosed L]

omit [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L] in
theorem unipotent_scalar (hu : v.SchemeUnipotent) :
    (G.extendField L).Unipotent ((v.scalarExtension L).point (R := L)).range := by
  obtain ⟨M,_,_,V,_,hv,h⟩ := hu
  rintro _ ⟨g,rfl⟩
  obtain ⟨n,hn⟩ := (hv.test_nilpotent_iff _).mp (h L (H.restrictPoint L L g))
  exact ⟨n,(G.restrictPoint L L).injective
    (by rw [map_pow,v.scalarExtension_point L,map_one,hn])⟩

theorem SmoothUnipotent.ascend (h : SmoothUnipotent v) (s : (G.extendField L).separating) :
    SmoothUnipotent (v.scalarExtension L) := by
  let := h.closed.finite_type
  have hs : (H.extendField L).Smooth := Smooth.extendField (G := H) L h.smooth
  have hc := ABReview.closed_scalar L h.closed
  exact ⟨hc,hs,connected_scalar h.connected,
    (hc.fixed_iff_ground s ((H.extendField L).separating_of_smooth hs)).mpr
      (unipotent_scalar (scheme_unipotent h.fixed v))⟩

theorem smooth_unipotent_iff (s : (G.extendField L).separating) :
    SmoothUnipotent (v.scalarExtension L) ↔ SmoothUnipotent v :=
  ⟨fun h => h.descend s,fun h => h.ascend s⟩

end PhaseTwo.UpperField
