import PhaseTwo.ManuscriptEarlyFormsDense
import CharTwo.SymbolParametricSpace

/-! # Meeting every translate by velocity spanning -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {S : Set (G.Point K)} {U : Submodule K G.lie} [Algebra.FiniteType K A]

theorem subgroup (B : Subgroup (G.Point K)) : ParametricSpace (B : Set (G.Point K)) (velocities B) := by
  let := finiteLie G
  let b := Module.finBasis K (velocities B)
  obtain ⟨s,hs,hm,hv⟩ := ParametricVelocity.sum (B := B) (v := fun i => (b i).val) Finset.univ
    (fun i _ => (b i).property)
  refine ⟨_,hs,hm,fun v h => ?_⟩
  have he := congrArg (velocities B).subtype (b.sum_repr ⟨v,h⟩)
  rw [map_sum] at he
  simp only [map_smul,Submodule.subtype_apply] at he
  rw [← he]
  exact hv _

theorem translate [IsAlgClosed K] [IsDomain A] (h : ParametricSpace S U) (hu : ∀ v, v ∈ U)
    (g : G.Point K) : ∃ x ∈ S, ∃ y ∈ S, x = g*y := by
  obtain ⟨s,hs,hm,hv⟩ := h
  obtain ⟨C,rC,aC,fC,z,hz⟩ := hs
  have hi : Function.Injective z.eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply dense (S := s) (fun v => hv _ (hu v))
    intro x hx
    obtain ⟨f,rfl⟩ := (hz x).mp hx
    rw [Point.extend_eval,ha,map_zero]
  obtain ⟨p,q,he⟩ := Vertex.common_translate hi g
  exact ⟨_,hm ((hz _).mpr ⟨p,rfl⟩),_,hm ((hz _).mpr ⟨q,rfl⟩),he⟩

end
end PhaseTwo.Manuscript.Forms
