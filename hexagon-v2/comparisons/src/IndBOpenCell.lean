import IndBCell
import CharTwo.SymbolSchemeOpposite
import CharTwo.VertexUpperScheme
import CharTwo.HighestCoefficients

/-!
The multiplication U × B⁻ → G is a monomorphism on all affine tests.
In particular a nilpotent test cannot create an additional factorisation.
Density uses the release's root-space calculation on U T U⁻.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup Cell
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A R : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

include red in
theorem intersection (u : d.upperScheme.Point R)
    (h : d.upperInclusion.point u ∈ ((Hull.incl F.minus).point (R := R)).range) : u = 1 := by
  have hp := (d.halves red).1
  have hm : d.upperInclusion.point u ∈ ((Hull.incl F.plus).point (R := R)).range ⊓
      ((Hull.incl F.minus).point (R := R)).range := ⟨⟨(Torus.risingInto hp).point u,rfl⟩,h⟩
  rw [d.opposite_scheme red] at hm
  obtain ⟨t,ht⟩ := hm
  have he : (Torus.torusInto hp).point t = (Torus.risingInto hp).point u :=
    Hull.point_inj F.plus ht
  have hw : t = 1 := by
    have hh := congrArg (Torus.schemeProjection hp).point he
    rwa [Torus.schemeProjection_torus,Torus.schemeProjection_rising] at hh
  apply Hull.point_inj d.upperGroup
  rw [map_one,←ht,hw,map_one]

include red in
theorem cell_unique : Cell.Unique d.upperInclusion (Hull.incl F.minus) := by
  intro S _ _ u v b c h
  unfold Cell.mult at h
  have he : d.upperInclusion.point (v⁻¹*u) = (Hull.incl F.minus).point (c*b⁻¹) := by
    rw [map_mul,map_inv,map_mul,map_inv]
    apply mul_right_cancel (b := (Hull.incl F.minus).point b)
    rw [mul_assoc,h,inv_mul_cancel_left,inv_mul_cancel_right]
  have hu := intersection d red (v⁻¹*u) ⟨c*b⁻¹,he.symm⟩
  have hv : u = v := (inv_mul_eq_one.mp hu).symm
  exact ⟨hv,Hull.point_inj F.minus (mul_left_cancel (hv ▸ h))⟩

include red in
theorem cell_dense : Function.Injective (Cell.pull d.upperInclusion (Hull.incl F.minus)) := by
  let := red.domain
  obtain ⟨r,hr⟩ := root_structure K G red F d
  have hd := (r.spaces hr).dense_product r.central
  intro x y h
  apply sub_eq_zero.mp
  apply hd
  intro u hu t ht v hv
  rw [←d.upperPoints red] at hu
  obtain ⟨z,rfl⟩ := hu
  have hm : t*v ∈ F.minus := F.minus.mul_mem (F.torus_minus ht) hv.1
  have he := congrArg (Algebra.TensorProduct.productMap z.eval (Hull.member F.minus hm).eval) h
  rw [Cell.eval_pull_apply,Cell.eval_pull_apply] at he
  rw [mul_assoc,map_sub,sub_eq_zero]
  exact he

omit [CharP K 2] in
theorem cell_domain : IsDomain (Hull.Coord d.upperGroup ⊗[K] Hull.Coord F.minus) := by
  let := Hull.domain d.upperGroup (F.T.rising_connected d.twiceRho)
  let := Hull.domain F.minus F.negative.1.2.1
  exact Cell.product_domain (Hull.separating _) (Hull.separating _)

#print axioms cell_unique
#print axioms cell_dense
#print axioms cell_domain
end IndB.Borel
