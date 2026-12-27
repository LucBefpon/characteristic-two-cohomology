import PhaseTwo.OrbitGroundFacePresentation

/-! # The actual scheme action on the face algebra is regular translation -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 150000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
open WeightBlock GroundSection
variable [CharP K 2] {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data} {P : Finset F.P}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.frobeniusTwist.AlgebraAction R} {Y : G.frobeniusTwist.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
    {D : ℕ → Submodule K R} {Q : ℕ → Submodule K S} {f : R →ₐ[K] S}
    (v : SectionChart d P Y V Q)


section
variable {W I : Type} [AddCommGroup W] [Module K W]
    (U : G.frobeniusTwist.Representation W)
    (e : S ≃ₐ[K] B) (l : I → (B →ₗ[K] W))

structure Translation (Y : G.frobeniusTwist.AlgebraAction S)
    (U : G.frobeniusTwist.Representation W)
    (e : S ≃ₐ[K] B) (l : I → (B →ₗ[K] W)) where
  action : G.frobeniusTwist.AlgebraAction B
  rational : RationalIso Y action e
  intertwines : ∀ i, action.rep.Intertwines U (l i)
  unique : ∀ Z : G.frobeniusTwist.AlgebraAction B, (∀ i, Z.rep.Intertwines U (l i)) → Z = action

def translated
    (h : ∀ i, Y.rep.Intertwines U ((l i).comp e.toLinearMap))
    (hs : ∀ x y, (∀ i, l i x = l i y) → x = y) :
    Translation Y U e l := by
  let Z := Y.alongEquiv e.symm
  have he : RationalIso Y Z e := along_rational (G := G) (Y := Y) e
  have hi (i : I) : Z.rep.Intertwines U (l i) := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro w z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [show Z.rep.action w (e x) = e (Y.rep.action w x) from
      Equivariant.on_rep he.forward w x]
    exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (h i) w x
  refine ⟨Z,he,hi,?_⟩
  intro Z' hz
  apply AlgebraAction.equal_of_coaction
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  apply hs
  intro i
  let w := Dual.ofLin G.frobeniusTwist u
  change l i (Z'.rep.action w z) = l i (Z.rep.action w z)
  exact ((Bar.FiniteGroup.intertwines_all _ _ _).mp (hz i) w z).symm.trans
    ((Bar.FiniteGroup.intertwines_all _ _ _).mp (hi i) w z)
end

namespace SectionChart

theorem coefficient_ext (x y : sectionAlgebra d P)
    (h : ∀ i, coefficient d P i x = coefficient d P i y) : x = y :=
  Subtype.ext (Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext h)))

def scheme : Translation (G := G) (B := sectionAlgebra d P) Y
    G.frobeniusTwist.leftRegular.rep v.equiv (coefficient d P) :=
  translated (G := G) (B := sectionAlgebra d P) (Y := Y)
    G.frobeniusTwist.leftRegular.rep v.equiv (coefficient d P) v.translate coefficient_ext

end SectionChart

end
end PhaseTwo.OrbitGroundFace
