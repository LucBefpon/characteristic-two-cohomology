import PhaseTwo.LineFieldPair

/-! # Descending the group law from a field extension, on all test algebras -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {L : Type} [Field L] [Algebra K L]
variable {R : Type} [CommRing R] [Algebra K R]

def specialize (p : A →ₐ[K] K[X]) (t : R) : G.Point R := ⟨(aeval t).comp p⟩

theorem specialize_natural {S : Type} [CommRing S] [Algebra K S]
    (p : A →ₐ[K] K[X]) (t : R) (u : R →ₐ[K] S) :
    Point.extend u (specialize (G := G) p t) = specialize p (u t) :=
  Point.ext (AlgHom.ext fun a => (aeval_algHom_apply u t (p a)).symm)

variable {p : A →ₐ[K] K[X]} {ψ : (additiveLine L).Hom (G.extendField L)}
    (h : ∀ a, (p a).map (algebraMap K L) = ψ.pull ((1 : L) ⊗ₜ[K] a))

include h in
theorem specialize_over [Algebra L R] [IsScalarTower K L R] (t : R) :
    specialize (G := G) p t = G.restrictPoint L R (ψ.point (linePoint L t)) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [G.restrictPoint_eval,Hom.point_eval,← h]
  exact (aeval_map_algebraMap L t (p a)).symm

include h in
theorem specialize_add (s t : R) :
    specialize (G := G) p (s+t) = specialize p s * specialize p t := by
  let u := Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)
  suffices e : Point.extend u (specialize (G := G) p (s+t)) =
      Point.extend u (specialize p s * specialize p t) from
    Point.ext (AlgHom.ext fun a => (Scalar.Extends.original K L R).injective
      (congrArg (fun v : G.Point (L ⊗[K] R) => v.eval a) e))
  rw [map_mul,specialize_natural,specialize_natural,specialize_natural,
    specialize_over h,specialize_over h,specialize_over h,map_add,
    linePoint_add,map_mul,map_mul]

include h in
theorem descends : ∃ φ : (additiveLine K).Hom G, φ.pull = p := by
  refine ⟨⟨p,?_⟩,rfl⟩
  intro S _ _ u v
  rw [← linePoint_eval u,← linePoint_eval v,← linePoint_add]
  exact specialize_add h _ _

end
end PhaseTwo.LineField
