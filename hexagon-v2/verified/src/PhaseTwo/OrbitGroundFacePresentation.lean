import PhaseTwo.OrbitGroundFaceLine

/-! # A ground Cartan presentation on the face, including both degrees and rational translation -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 165000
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
    (b : Retraction X Y U V D Q f) (p : GroundSection.Isomorphism d X U D)
    [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : UpperField.Matches F σ)
    (h : ∀ x, f x = 0 ↔ ∀ i : d.Λ, i.val ∈ face d P → project p i x = 0)


def coefficient (d : F.Data) (P : Finset F.P) (i : d.Λ) :
    sectionAlgebra d P →ₗ[K] Relative.Twist K A :=
  (read d i).comp (sectionAlgebra d P).val.toLinearMap

structure SectionChart (d : F.Data) (P : Finset F.P) (Y : G.frobeniusTwist.AlgebraAction S)
    (V : ℤ → Submodule K S) (Q : ℕ → Submodule K S) where
  equiv : S ≃ₐ[K] sectionAlgebra d P
  translate : ∀ i, Y.rep.Intertwines G.frobeniusTwist.leftRegular.rep
    ((coefficient d P i).comp equiv.toLinearMap)
  row : ∀ m x, (equiv x).val ∈ piece d d.height m ↔ x ∈ V m
  degree : ∀ (q : ℕ) x, (equiv x).val ∈ piece d d.degree q ↔ x ∈ Q q

omit [Algebra.FiniteType K A] in
theorem along_rational (e : S ≃ₐ[K] B) :
    RationalIso Y (Y.alongEquiv e.symm) e :=
  ⟨AlgebraAction.Equivariant.reverse (e := e.symm) (Y.alongEquiv_equivariant e.symm),
    Y.alongEquiv_equivariant e.symm⟩

namespace Retraction

def sectionEquiv : S ≃ₐ[K] sectionAlgebra d P :=
  AlgEquiv.ofBijective ((p.equiv.toAlgHom.comp b.lift).codRestrict (sectionAlgebra d P)
    (b.in_section p red hs h)) ⟨fun _ _ e => Function.LeftInverse.injective
      (show Function.LeftInverse f b.lift from b.right) (p.equiv.injective (congrArg Subtype.val e)),
      by
        rintro ⟨x,hx⟩
        refine ⟨f (p.equiv.symm x),Subtype.ext ?_⟩
        change p.equiv (b.lift (f (p.equiv.symm x))) = x
        rw [(b.lift_fixed p red hs h _).mpr (by rwa [p.equiv.apply_symm_apply]),
          p.equiv.apply_symm_apply]⟩

theorem sectionEquiv_apply (x : S) :
    (b.sectionEquiv p red hs h x).val = p.equiv (b.lift x) := rfl

def chart : SectionChart d P Y V Q := by
  refine ⟨b.sectionEquiv p red hs h,?_,?_,?_⟩
  · intro i
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    change G.frobeniusTwist.leftRegular.rep.action v (read d i (p.equiv (b.lift x))) =
      read d i (p.equiv (b.lift (Y.rep.action v x)))
    rw [← WeightBlock.read_action p,Equivariant.on_rep b.equivariant]
  · intro m x
    rw [b.sectionEquiv_apply,p.row,b.grade]
  intro q x
  rw [b.sectionEquiv_apply,p.degree,b.degree]

theorem chart_apply (x : S) : ((b.chart p red hs h).equiv x).val = p.equiv (b.lift x) := rfl

theorem chart_preserved (i : d.Λ) (hi : i.val ∈ face d P) (x : R) :
    coefficient d P i ((b.chart p red hs h).equiv (f x)) = read d i (p.equiv x) :=
  b.read_preserved p h i hi x

end Retraction

end
end PhaseTwo.OrbitGroundFace
