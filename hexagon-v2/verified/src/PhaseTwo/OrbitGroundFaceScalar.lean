import PhaseTwo.OrbitGroundFaceRetraction
import PhaseTwo.FieldTestMap
import PhaseTwo.HeightKernelScalar

/-! # The canonical section commutes with arbitrary scalar extension -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction WeightBlock
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
variable {D : ℕ → Submodule K R} {F : ℕ → Submodule K S}
    (b : Retraction X Y U V D F f)
open HeightField
variable {R' S' : Type} [CommRing R'] [Algebra E R'] [CommRing S'] [Algebra E S']
    {X' : (G.extendField E).AlgebraAction R'} {Y' : (G.extendField E).AlgebraAction S'}
    {j : R →+* R'} {k : S →+* S'} (a : Scalar.Extends K E j) (z : Scalar.Extends K E k)
    (hx : ∀ x, X'.ρ (j x) = a.coactionMap A (X.ρ x))
    (hy : ∀ x, Y'.ρ (k x) = z.coactionMap A (Y.ρ x))


include hx hy

theorem map_equivariant (hf : X.Equivariant Y f) :
    X'.Equivariant Y' (FieldTest.map a z f) := by
  intro M _ _ p g
  let := Algebra.compHom M (algebraMap K E)
  let := IsScalarTower.of_compHom K E M
  apply FieldTest.point_injective a
  rw [FieldTest.point_map,z.point_of_coaction Y Y' hy,a.point_of_coaction X X' hx,
    FieldTest.point_map]
  exact hf _ _

variable {U' : ℤ → Submodule E R'} {V' : ℤ → Submodule E S'}
    {D' : ℕ → Submodule E R'} {F' : ℕ → Submodule E S'} {f' : R' →ₐ[E] S'}
    (b' : Retraction X' Y' U' V' D' F' f')
    (hu : ∀ m, extendSpace a (U m) = U' m)
    (hv : ∀ m, extendSpace z (V m) = V' m)
    (hf : ∀ x, f' (j x) = k (f x))
include hu hv hf

theorem Retraction.lift_map : FieldTest.map z a b.lift = b'.lift := by
  let v := FieldTest.map z a b.lift
  suffices e : RationalSection X' Y' U' V' f' v.toLinearMap from
    AlgHom.ext fun y => LinearMap.congr_fun (b'.unique _ e) y
  have hr : f'.comp v = AlgHom.id E S' := by
    apply FieldTest.ext z
    intro y
    change f' (FieldTest.map z a b.lift (k y)) = k y
    rw [FieldTest.map_apply,hf,b.right]
  have he : Y'.Equivariant X' v := map_equivariant (X := Y) (Y := X) z a hy hx b.equivariant
  refine ⟨fun y => DFunLike.congr_fun hr y,(Bar.FiniteGroup.intertwines_all _ _ _).mpr
    (fun t x => Equivariant.on_rep he t x),?_⟩
  intro m y hy'
  rw [← hv] at hy'
  rw [← hu,mem_extendSpace]
  intro u
  rw [← HeightGraded.part_linear z a b.lift.toLinearMap v.toLinearMap
    (FieldTest.map_apply z a b.lift) u y]
  exact b.sectionLaw.grade m _ ((mem_extendSpace z _ y).mp hy' u)

theorem Retraction.lift_base (y : S) : b'.lift (k y) = j (b.lift y) := by
  rw [← b.lift_map a z hx hy b' hu hv hf,FieldTest.map_apply]

end
end PhaseTwo.OrbitGroundFace
