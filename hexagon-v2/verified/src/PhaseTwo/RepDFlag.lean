import PhaseTwo.RepGoodKernel
import PhaseTwo.DefectGood

/-!
# A single fixed flag suffices for the full good filtration test

The dense Lie orbit has the whole cone as its closure. This transports
a good intermediate ring for the cone to the orbit-closure criterion
without changing either the auxiliary algebra or the filtration.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem good_intermediate_base {e : C ≃ₐ[K] B} (he : RationalIso Y X e)
    (hg : GoodIntermediate d X) : GoodIntermediate d Y := by
  obtain ⟨D,_,_,Z,i,h,hh⟩ := hg
  let j := i.comp e.toAlgHom
  refine ⟨D,inferInstance,inferInstance,Z,j,
    ⟨h.target,h.injective.comp e.injective,?_,?_,?_⟩,hh⟩
  · apply equivariant_action.mpr
    intro v c
    exact (Equivariant.on_rep h.equivariant v (e c)).trans
      (congrArg i (Equivariant.on_rep he.forward v c))
  · intro z
    obtain ⟨a,b,hb,hz⟩ := h.birational z
    refine ⟨e.symm a,e.symm b,(map_ne_zero_iff _ e.symm.injective).mpr hb,?_⟩
    change z * i (e (e.symm b)) = i (e (e.symm a))
    rw [e.apply_symm_apply,e.apply_symm_apply,hz]
  intro z
  let := i.toAlgebra
  let := j.toAlgebra
  let := e.symm.toAlgHom.toAlgebra
  let : IsScalarTower B C D := IsScalarTower.of_algebraMap_eq fun b =>
    congrArg i (e.apply_symm_apply b).symm
  exact (show IsIntegral B z from h.integral z).tower_top

theorem full_dense_model (red : G.Reductive) (d : F.Data) :
    ∃ (x : Null G) (e : G.Cone ≃ₐ[K] Coord x.property),
      DenseConeOrbit red x ∧ RationalIso (G.coneAction red.smooth)
        (closureAction red.smooth x.property) e := by
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,_,he⟩ := rc.extend red
  obtain ⟨_,hx,o,_⟩ := cascade_rows red rc he
  have hi : Function.Injective (quotient hx) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply o.lie.detects.injective
    apply G.separating_of_smooth red.smooth
    intro g
    rw [map_zero,map_zero]
    exact (quotient_orbit_iff red.smooth hx a).mp ha g
  let e := AlgEquiv.ofBijective (quotient hx) ⟨hi,quotient_surjective hx⟩
  exact ⟨⟨_,hx⟩,e,dense_of_row o.lie,
    rationalIso_of_equivariant (closure_equivariant red.smooth hx)⟩

theorem cone_intermediate_iff (red : G.Reductive) (d : F.Data) :
    GoodIntermediate d (G.coneAction red.smooth) ↔ CascadeCorootsMod2Indep red := by
  constructor
  · intro h
    obtain ⟨x,_,hd,he⟩ := full_dense_model red d
    exact (single_point_iff red hd).mp
      (intermediate_implies_kernel red x d (good_intermediate_base he.symm h))
  intro hi
  obtain ⟨R,_,_,Y,i,_,hn,hg⟩ := common_normalization red hi
  exact intermediate_of_normalization
    ⟨R,inferInstance,inferInstance,Y,i,hn.cone,⟨(hg.good F d).choose⟩⟩

end PhaseTwo.Rep
