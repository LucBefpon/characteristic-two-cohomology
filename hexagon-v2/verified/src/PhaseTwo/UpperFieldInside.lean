import PhaseTwo.UpperFieldAscent
import PhaseTwo.FrobeniusActionTower

/-! # Maximality of a geometric unipotent after descent -/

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
variable {L : Type} [Field L] [Algebra K L]

theorem Inside.ascend (h : Inside v f) (hf : f.ClosedImmersion) :
    Inside (v.scalarExtension L) (f.scalarExtension L) := by
  obtain ⟨u,hu,_⟩ := hf.factor v (h B ⟨H.generic,rfl⟩)
  rw [← hu,FrobeniusAction.scalar_comp L]
  intro S _ _ x
  rintro ⟨y,rfl⟩
  exact ⟨(u.scalarExtension L).point y,rfl⟩

theorem Inside.descend (h : Inside (v.scalarExtension L) (f.scalarExtension L))
    (hf : f.ClosedImmersion) : Inside v f := by
  intro S _ _ x
  rintro ⟨y,rfl⟩
  let y' := Commutator.extendPoint L y
  have hi := h (L ⊗[K] S) (show (v.scalarExtension L).point y' ∈
    ((v.scalarExtension L).point (R := L ⊗[K] S)).range from ⟨y',rfl⟩)
  apply (hf.points _).mpr
  intro a ha
  have ha' : (1:L) ⊗ₜ[K] a ∈ RingHom.ker (f.scalarExtension L).pull.toRingHom := by
    change (f.scalarExtension L).pull _ = 0
    rw [f.scalarExtension_pull,show f.pull a = 0 from ha,TensorProduct.tmul_zero]
  have he : ((v.scalarExtension L).point y').eval ((1:L) ⊗ₜ[K] a) = 0 :=
    ((ABReview.closed_scalar L hf).points _).mp hi ha'
  rw [Hom.point_eval,v.scalarExtension_pull] at he
  change (Commutator.extendPoint L y).eval (Scalar.incl K L B (v.pull a)) = 0 at he
  rw [Commutator.extend_eval] at he
  exact (Scalar.Extends.original K L S).injective (he.trans (map_zero _).symm)

theorem MaximalUnipotent.descend [Algebra.FiniteType K A] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    (h : MaximalUnipotent (v.scalarExtension L)) (s : (G.extendField L).separating) :
    MaximalUnipotent v := by
  have hu := h.toSmoothUnipotent.descend s
  refine ⟨hu,?_⟩
  intro C _ _ D f hf hi
  exact (h.maximal _ _ (hf.ascend s) (hi.ascend hf.closed)).descend hu.closed

end PhaseTwo.UpperField
