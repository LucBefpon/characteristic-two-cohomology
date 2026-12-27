import PhaseTwo.ManuscriptOrbitSmoothOdd

/-!
# Toral coordinates when every root is divisible by two

The half roots are integral duals of the coroots. The nullcone
equations eliminate all other toral directions.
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


omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem half_pair (sig : d.Signed) (h : Orthogonal d) {u : ↥d.roots → F.P}
    (hu : ∀ i, i.val = (2 : ℤ) • u i) (i j : ↥d.roots) :
    Lattice.pair (u i) (d.coroot j.val) = if i = j then 1 else 0 := by
  split
  · subst j
    have hp := (d.reflection _ i.property).1
    nth_rw 1 [hu i] at hp
    rw [smul_pair] at hp
    omega
  · next hn =>
    have hneg : i.val ≠ -j.val := by
      intro he
      exact sig.asymmetric j.property (by rw [← he]; exact i.property)
    have hp := h _ (positive_signed i.property) _ j.property
      (fun e => hn (Subtype.ext e)) hneg
    rw [hu i,smul_pair] at hp
    omega

namespace Axes
variable (P : Axes d) (h : Orthogonal d) {u : ↥d.roots → F.P}
    (hu : ∀ i, i.val = (2 : ℤ) • u i)

def hVec (i : ↥d.roots) := (P.roots.root i.val i.property).corootTangent

def torusVar (d : F.Data) (u : ↥d.roots → F.P) (i : ↥d.roots) :=
  lin G (toralCoord d (u i))

include P h hu in
theorem torus_expansion (x : Null G) :
    d.weightProj 0 x.val = ∑ i, toralCoord d (u i) x.val • P.hVec i := by
  apply sub_eq_zero.mp
  apply F.T.dChar_detect ((subgroupLie F.T.τ.range).sub_mem (P.toral _) ?_)
  · intro a
    let c (i : ↥d.roots) := Lattice.pair a (d.coroot i.val)
    let b := a - ∑ i, c i • u i
    have hb (i) (hi : i ∈ d.roots) : (Lattice.pair b (d.coroot i) : K) = 0 := by
      let j : ↥d.roots := ⟨i,hi⟩
      rw [show b = _ from rfl,sub_pair,sum_pair,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · rw [smul_pair,half_pair P.rank.support.signed h hu j j,ite_eq_left rfl,mul_one,show c j = _ from rfl,
          sub_self,Int.cast_zero]
      intro k _ hk
      rw [smul_pair,half_pair P.rank.support.signed h hu k j,ite_eq_right hk,mul_zero]
    have hz := P.toral_annihilator h hb x
    let f : F.P →+ K :=
      { toFun := fun t => F.T.dChar t (d.weightProj 0 x.val)
        map_zero' := F.T.dChar_zero (P.toral _)
        map_add' := F.T.dChar_add (P.toral _) }
    change f (a - ∑ i, c i • u i) = 0 at hz
    rw [map_sub,map_sum] at hz
    rw [map_sub,map_sum]
    refine Eq.trans (congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)) hz
    rw [map_zsmul, map_smul,hVec,Root.coroot_pair,smul_eq_mul,zsmul_eq_mul,mul_comm]
    rfl
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Root.coroot_mem _)

include P h hu in
theorem plus_torus (D : Subalgebra K G.Cone) (hD : P.base ≤ D)
    (hz : ∀ i, torusVar d u i ∈ D) : ∀ z, z ∈ D := by
  apply P.root_part _ hD
  intro f
  have he : lin G (f.comp (d.weightProj 0)) =
      ∑ i, f (P.hVec i) • torusVar d u i := by
    apply Ground.cone_ext
    intro x
    change ev x _ = ev x _
    rw [ev_lin,LinearMap.comp_apply,P.torus_expansion h hu x,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,map_smul,torusVar,ev_lin,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [he]
  exact D.sum_mem fun i _ => D.smul_mem (hz i) _

end Axes

end PhaseTwo.ManuscriptOrbit.Smooth
