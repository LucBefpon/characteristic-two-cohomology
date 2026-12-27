import PhaseTwo.ManuscriptOrbitSmoothTorus

/-!
# Squares of toral coordinates

The toral component of the restricted square expresses the square
of each toral coordinate through quadratic functions of root
coordinates alone. The calculation works inside the reduced cone ring.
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

namespace Axes
variable (P : Axes d)

theorem bilinear_test (u : F.P) (j : d.signedRoots) (S : Finset ↥d.signedRoots) :
    ∃ z ∈ P.base, ∀ x : Null G, ev x z =
      toralCoord d u (G.model.ad (P.coor j x.val • d.signedVector j)
        (∑ i ∈ S, P.coor i x.val • d.signedVector i)) := by
  let c (i : d.signedRoots) := toralCoord d u (G.model.ad (d.signedVector j) (d.signedVector i))
  refine ⟨lin G (P.coor j) * ∑ i ∈ S, c i • lin G (P.coor i),
    P.base.mul_mem (P.base_mem j) (P.base.sum_mem fun i _ => P.base.smul_mem (P.base_mem i) _),
    fun x => ?_⟩
  rw [map_mul,ev_lin,map_sum,G.model.ad_symm,map_smul,G.model.ad_symm,map_smul,smul_eq_mul,
    map_sum,map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,ev_lin,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem quadratic_test (u : F.P) (S : Finset ↥d.signedRoots) :
    ∃ z ∈ P.base, ∀ x : Null G, ev x z =
      toralCoord d u (G.rsq (∑ i ∈ S, P.coor i x.val • d.signedVector i)) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,P.base.zero_mem,fun x => by rw [map_zero,Finset.sum_empty,G.local_rsq_zero,map_zero]⟩
  | insert i S hi ih =>
    obtain ⟨z,hz,he⟩ := ih
    obtain ⟨w,hw,ht⟩ := P.bilinear_test u i S
    refine ⟨z+w,P.base.add_mem hz hw,fun x => ?_⟩
    rw [map_add,he,ht,Finset.sum_insert hi,lie_rsq_add_ad,map_add,map_add,
      rsq_smul_zero G _ (P.zero_square i),map_zero,zero_add]

theorem square_mem (u : F.P) : lin G (toralCoord d u) ^ 2 ∈ P.base := by
  obtain ⟨z,hz,he⟩ := P.quadratic_test u Finset.univ
  suffices lin G (toralCoord d u) ^ 2 = z by rwa [this]
  apply Ground.cone_ext
  intro x
  change ev x _ = ev x _
  rw [he,map_pow,ev_lin]
  have h : toralCoord d u (G.rsq x.val) = 0 := by rw [x.property,map_zero]
  rw [P.expand x.val,lie_rsq_add_ad,map_add,map_add,P.toral_cross u (P.toral x.val),
    add_zero,toralCoord_at _ _ (F.T.tangent_sq (P.toral x.val)),F.T.dChar_sq (P.toral x.val)] at h
  exact add_left_cancel (h.trans (CharTwo.twice K _).symm) |>.symm

end Axes

end PhaseTwo.ManuscriptOrbit.Smooth
