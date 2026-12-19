import CharTwo.VertexClosedFunctor

/-!
# Closed subgroup schemes specified by equations alone

A closed subgroup of an affine group can also be specified without
giving its own Hopf algebra. Give an ideal in the ambient coordinate
algebra whose zeros form a subgroup over every K-algebra. Two universal
points yield the comultiplication on the quotient. The universal point,
its inverse, and the neutral section yield the rest of the structure.
This construction allows nonreduced subgroups.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {D : AffineGroup K B}

structure SubgroupEquations (G : AffineGroup K A) where
  ideal : Ideal A
  points : ∀ (S : Type) [CommRing S] [Algebra K S], Subgroup (G.Point S)
  test : ∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S),
    x ∈ points S ↔ ideal ≤ RingHom.ker x.eval.toRingHom

namespace SubgroupEquations
variable (U : G.SubgroupEquations)

abbrev Coord := A ⧸ U.ideal
abbrev π : A →ₐ[K] U.Coord := Ideal.Quotient.mkₐ K U.ideal

theorem extend (p : S →ₐ[K] T) (x : G.Point S) (hx : x ∈ U.points S) :
    Point.extend p x ∈ U.points T := by
  apply (U.test _ _).mpr
  intro a ha
  change p (x.eval a) = 0
  rw [show x.eval a = 0 from (U.test _ _).mp hx ha,map_zero]

theorem universal : (⟨U.π⟩ : G.Point U.Coord) ∈ U.points U.Coord :=
  (U.test _ _).mpr fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha

theorem comul (a : A) (ha : a ∈ U.ideal) :
    Algebra.TensorProduct.map U.π U.π (G.Δ a) = 0 := by
  let x : G.Point (U.Coord ⊗[K] U.Coord) := ⟨includeLeft.comp U.π⟩
  let y : G.Point (U.Coord ⊗[K] U.Coord) := ⟨includeRight.comp U.π⟩
  have hx : x ∈ U.points _ := U.extend (includeLeft : U.Coord →ₐ[K] U.Coord ⊗[K] U.Coord) _ U.universal
  have hy : y ∈ U.points _ := U.extend (includeRight : U.Coord →ₐ[K] U.Coord ⊗[K] U.Coord) _ U.universal
  have h : (x*y).eval a = 0 := (U.test _ _).mp ((U.points _).mul_mem hx hy) ha
  refine Eq.trans ?_ h
  rw [Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add,map_add,ht,hs]
  | tmul b c =>
    rw [productMap_apply_tmul,Algebra.TensorProduct.map_tmul]
    change _ = (U.π b ⊗ₜ[K] (1 : U.Coord)) * ((1 : U.Coord) ⊗ₜ[K] U.π c)
    rw [tmul_mul_tmul,mul_one,one_mul]

theorem counit (a : A) (ha : a ∈ U.ideal) : G.ε a = 0 := by
  have h : (1 : G.Point K).eval a = 0 := (U.test _ _).mp (U.points K).one_mem ha
  exact h

theorem antipode (a : A) (ha : a ∈ U.ideal) : U.π (G.σ a) = 0 :=
  (U.test _ _).mp ((U.points _).inv_mem U.universal) ha

def scheme : AffineGroup K U.Coord :=
  G.quotientGroup U.π (Ideal.Quotient.mkₐ_surjective _ _)
    (Ideal.Quotient.liftₐ U.ideal ((Algebra.TensorProduct.map U.π U.π).comp G.Δ) U.comul)
    (Ideal.Quotient.liftₐ U.ideal G.ε U.counit)
    (Ideal.Quotient.liftₐ U.ideal (U.π.comp G.σ) U.antipode)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def incl : U.scheme.Hom G := Hom.ofComul U.π fun _ => rfl

theorem immersion : U.incl.ClosedImmersion := Ideal.Quotient.mkₐ_surjective _ _

theorem kernel : RingHom.ker U.incl.pull.toRingHom = U.ideal :=
  Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem

theorem range (S : Type) [CommRing S] [Algebra K S] :
    (U.incl.point (R := S)).range = U.points S := by
  apply Subgroup.ext
  intro g
  rw [U.immersion.points,U.kernel,U.test]

end SubgroupEquations

namespace Hom.ClosedImmersion
variable {f : D.Hom G} (hf : f.ClosedImmersion)

def equations : G.SubgroupEquations where
  ideal := RingHom.ker f.pull.toRingHom
  points S _ _ := (f.point (R := S)).range
  test _ _ _ := hf.points

def coordinateEquiv : hf.equations.Coord ≃ₐ[K] B :=
  Ideal.quotientKerAlgEquivOfSurjective hf

theorem coordinateEquiv_apply (a : A) :
    hf.coordinateEquiv (hf.equations.π a) = f.pull a := rfl

end Hom.ClosedImmersion
end
end CharTwo.AffineGroup
