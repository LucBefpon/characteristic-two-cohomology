import PhaseTwo.OrbitFieldTwistRightRational
import CharTwo.BarFunctorInvariants

/-! # Right translation invariants of closed subschemes commute with every field extension -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open OrbitFieldChain Scalar
variable {E D : Type} [Field E] [Algebra K E] [CommRing D] [Algebra E D]
    {H : AffineGroup E D} (e : H.Isomorphism (G.extendField E))
    {I : Ideal A} {J : Ideal D}


def rightScalar : A →+* D := e.hom.pull.toRingHom.comp (incl K E A)

theorem rightScalar_extends : Extends K E (rightScalar e) :=
  ⟨AlgEquiv.ofBijective e.hom.pull (iso_pull e), fun _ => rfl⟩

def rightPoints (R : Type) [CommRing R] [Algebra E R] [Algebra K R] [IsScalarTower K E R] :
    H.Point R ≃* G.Point R := (e.points R).trans (G.restrictPoint E R)

variable (h : I.map (rightScalar e) = J)
include h in
theorem right_mem_base {a : A} (ha : a ∈ right G I) : rightScalar e a ∈ right H J := by
  intro R _ _ g u hu
  let : Algebra K R := Algebra.compHom R (algebraMap K E)
  let : IsScalarTower K E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let r := rightPoints e R
  change (r (g*u)).eval a = (r g).eval a
  rw [map_mul]
  rw [← h] at hu
  exact ha R (r g) (r u) (fun _ hb => hu (Ideal.mem_map_of_mem _ hb))

include h in
theorem right_part_base (u : E →ₗ[K] K) {y : D} (hy : y ∈ right H J) :
    (rightScalar_extends e).part u y ∈ right G I := by
  intro R _ _ g t ht
  let i : R →ₐ[K] E ⊗[K] R := includeRight
  let r := rightPoints e (E ⊗[K] R)
  let g' := r.symm (Point.extend i g)
  let t' := r.symm (Point.extend i t)
  have hg : r g' = Point.extend i g := r.apply_symm_apply _
  have ht' : r t' = Point.extend i t := r.apply_symm_apply _
  have hgt : r (g'*t') = Point.extend i (g*t) := by rw [map_mul,hg,ht',map_mul]
  have hz : J ≤ RingHom.ker t'.eval.toRingHom := by
    rw [← h,Ideal.map_le_iff_le_comap]
    intro a ha
    change (r t').eval a = 0
    rw [ht',Point.extend_eval,show t.eval a = 0 from ht ha,map_zero]
  let w := rightScalar_extends e
  let v := Extends.original K E R
  have comm (a) : (g'*t').eval (rightScalar e a) = i ((g*t).eval a) :=
    congrArg (fun b => b.eval a) hgt
  have comm' (a) : g'.eval (rightScalar e a) = i (g.eval a) :=
    congrArg (fun b => b.eval a) hg
  exact (w.part_natural v (g*t).eval (g'*t').eval comm u y).symm.trans
    ((congrArg (v.part u) (hy _ g' t' hz)).trans (w.part_natural v g.eval g'.eval comm' u y))

def rightBase : right G I →+* right H J :=
  ((rightScalar e).comp (right G I).val.toRingHom).codRestrict _
    (fun x => right_mem_base e h x.property)

theorem rightBase_extends : Extends K E (rightBase e h) := by
  refine (rightScalar_extends e).subalgebra (right G I).val (right H J).val
    Subtype.val_injective Subtype.val_injective (fun _ => rfl) ?_
  exact fun u y => ⟨⟨_,right_part_base e h u y.property⟩,rfl⟩

end
end PhaseTwo.OrbitField
