import PhaseTwo.ManuscriptOrbitSmoothCoordinates

/-!
# Toral components of the square-zero equations

When all roots are mutually orthogonal up to sign, the only toral
brackets are along coroot directions. Testing the restricted square
against characters annihilating these directions shows that the
toral part of a null vector lies in the span of the coroot tangents.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity


def toralCoord (d : F.Data) (u : F.P) : G.lie →ₗ[K] K :=
  (F.T.dChar u).comp (d.weightProj 0)

theorem toralCoord_at (d : F.Data) (u : F.P) {z : G.lie} (hz : z ∈ subgroupLie F.T.τ.range) :
    toralCoord d u z = F.T.dChar u z := by
  rw [toralCoord,LinearMap.comp_apply,d.weightProj_same (F.T.tangent_weight_zero hz)]

theorem toralCoord_root (d : F.Data) (u : F.P) (i : d.signedRoots) :
    toralCoord d u (d.signedVector i) = 0 := by
  rw [toralCoord,LinearMap.comp_apply,d.weightProj_other (Ne.symm (d.signedRoot_ne i))
    (d.signedVector_weight i),map_zero]

namespace Axes
variable (P : Axes d) (h : Orthogonal d)
    {u : F.P} (hu : ∀ a ∈ d.roots, (Lattice.pair u (d.coroot a) : K) = 0)

include P in
theorem toral_cross (u : F.P) {x : G.lie} (hx : x ∈ subgroupLie F.T.τ.range) (y : G.lie) :
    toralCoord d u (G.model.ad x y) = 0 := by
  rw [P.expand y,map_add,map_add,F.T.tangent_ad hx (F.T.tangent_weight_zero (P.toral y)),
    F.T.dChar_zero hx,zero_smul,map_zero,zero_add,map_sum,map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul,F.T.tangent_ad hx (d.signedVector_weight i),map_smul,map_smul,
      toralCoord_root,smul_zero,smul_zero]

include P h hu in
theorem toral_bracket (x y : G.lie) : toralCoord d u (G.model.ad x y) = 0 := by
  rw [P.expand y,map_add,map_add,G.model.ad_symm x (d.weightProj 0 y),
    P.toral_cross u (P.toral y),zero_add,map_sum,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul,map_smul,G.model.ad_symm,P.expand x,map_add,map_add,
    G.model.ad_symm _ (d.weightProj 0 x),P.toral_cross u (P.toral x),zero_add,map_sum,map_sum]
  suffices ∀ i : d.signedRoots, toralCoord d u (G.model.ad (d.signedVector j) (d.signedVector i)) = 0 by
    rw [Finset.sum_eq_zero (fun i _ => by rw [map_smul,map_smul,this,smul_zero]),smul_zero]
  intro i
  rcases P.brackets h j i with he | ⟨a,ha,c,he⟩
  · rw [he,map_zero]
  rw [he,map_smul,toralCoord_at _ _ (P.roots.root _ ha).coroot_mem,Root.coroot_pair,
    hu a ha,smul_zero]

include P h hu in
theorem toral_square (x : G.lie) : toralCoord d u (G.rsq x) = (toralCoord d u x)^2 := by
  have hz (S : Finset ↥d.signedRoots) :
      toralCoord d u (G.rsq (∑ i ∈ S, P.coor i x • d.signedVector i)) = 0 := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty,G.local_rsq_zero,map_zero]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi,lie_rsq_add_ad,map_add,map_add,ih,P.toral_bracket h hu,
        ← G.model_rsq,G.model.squareMap_smul,G.model_rsq,P.zero_square,smul_zero,
        map_zero,zero_add,zero_add]
  conv_lhs => rw [P.expand x]
  rw [lie_rsq_add_ad,map_add,map_add,P.toral_bracket h hu,hz,add_zero,add_zero,
    toralCoord_at _ _ (F.T.tangent_sq (P.toral x)),F.T.dChar_sq (P.toral x)]
  rfl

include P h hu in
theorem toral_annihilator (x : Null G) : toralCoord d u x.val = 0 := by
  have he := P.toral_square h hu x.val
  rw [x.property,map_zero] at he
  exact sq_eq_zero_iff.mp he.symm

include P h in
theorem toral_on_root (x : Null G) {a : F.P} (ha : a ∈ d.signedRoots) :
    toralCoord d a x.val = 0 :=
  P.toral_annihilator h (fun _ hb => h.pair_zero ha hb) x

include P in
theorem toral_vanish (he : CorootsEven d) (red : G.Reductive) (x : Null G) :
    d.weightProj 0 x.val = 0 := by
  apply F.T.dChar_detect (P.toral x.val)
  intro u
  change toralCoord d u x.val = 0
  apply P.toral_annihilator (he.orthogonal red)
  intro a ha
  obtain ⟨v,hv⟩ := he a ha
  rw [hv,pair_smul (F := F),Int.cast_mul,Int.cast_ofNat,CharTwo.two_eq_zero,zero_mul]

end Axes

end PhaseTwo.ManuscriptOrbit.Smooth
