import PhaseTwo.RepStationary
import PhaseTwo.DefectGoodTransport

/-!
# Projection onto the normalization of an involution orbit

The projection takes the zero component for the toral part of
the infinitesimal centralizer. It preserves invariance under the
reduced centralizer and is linear over the normalized ring.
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

variable {w : F.P ≃ₗ[ℤ] F.P}

theorem projected_fixed (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (ho : Omega d w = ∅)
    {a : A} (ha : RightFixed (expPoint red x).val a) :
    RightFixed (expPoint red x).val
      ((toralDiagonal (G.separating_of_smooth red.smooth) d (expPoint red x).val).proj 0 a) := by
  let n := (expPoint red x).val
  let D := toralDiagonal (G.separating_of_smooth red.smooth) d n
  have hi : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (expPoint red x).property)
  intro g hg
  have hg' : Commute n g := by
    have he : n * g = g * n⁻¹ := eq_mul_inv_of_mul_eq hg
    rwa [hi] at he
  have hs (z : G.Point K) (hz : Commute n z) (i : toralFixed F n) :=
    orbit_fixed_stable red d x hn ho ha
      (v := localAd z i.val) (by
        change localAd n (localAd z i.val) = _
        rw [← localAd_mul,hz.eq,localAd_mul,i.property.2])
  apply D.fixed_proj_zero a (G.regularR g) (ha g hg)
  · exact fun i => ⟨_,hs g hg' i,Cartier.conjugate g i.val⟩
  intro i
  refine ⟨_,hs g⁻¹ hg'.inv_right i,fun z => ?_⟩
  rw [Cartier.conjugate,← localAd_mul,mul_inv_cancel,localAd_one]
  rfl

def open_projection (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (ho : Omega d w = ∅) :
    FieldProjection ((groupAction red x).stabilizer (groupPoint red x))
      ((groupAction red x).orbitDifferential (groupPoint red x)).ker := by
  let sep := G.separating_of_smooth red.smooth
  let n := (expPoint red x).val
  let D := toralDiagonal sep d n
  have he (a : A) (ha : a ∈ orbit_normal red x) (i : toralFixed F n) :
      toralOp F n i a = 0 := by
    apply ha.2
    rw [model_differential red.smooth (group_model red x),atE,involution_kernel]
    exact i.property.2
  refine ⟨D.proj 0,fun a ha => ?_,fun a ha => ?_,fun a ha b => ?_,fun g a => ?_⟩
  · rw [(group_model red x).stabilizer,atE,involution_invariant] at ha
    apply stationary_of_toral red d x hn ho (projected_fixed red d x hn ho ha)
    intro i
    change toralOp F n i (D.proj 0 a) = 0
    rw [D.weight_proj _ _ i,Pi.zero_apply,zero_smul]
  · exact D.proj_same fun i => by rw [he a ha i,Pi.zero_apply,zero_smul]
  · have hm (i : toralFixed F n) (z : A) : toralOp F n i (a*z) = a * toralOp F n i z := by
      have hi : Cartier.field G i.val a = 0 := he _ ha i
      change Cartier.field G i.val (a*z) = _
      rw [Cartier.field_product,hi,mul_zero,add_zero]
      rfl
    exact (D.commute (LinearMap.mul K A a) hm 0 b).symm
  exact (D.commute (G.regularL g) (fun i => Cartier.commute sep g i.val) 0 a).symm

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
def transport_projection {J L} {J' L'} {g : G.Point K}
    (h : _root_.PhaseTwo.DefectGood.Matches g J L J' L') (P : FieldProjection J' L') :
    FieldProjection J L := by
  have hc (a : A) : G.regularR g⁻¹ (G.regularR g a) = a := by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  have hm (u : G.Point K) (a b : A) :
      G.regularR u (a*b) = G.regularR u a * G.regularR u b := map_mul (G.rightPull u) a b
  refine ⟨(G.regularR g⁻¹).comp (P.Q.comp (G.regularR g)),
    fun a ha => h.symm.maps (P.maps _ ?_),fun a ha => ?_,fun a ha b => ?_,fun k a => ?_⟩
  · intro k hk
    change G.regularR k (G.regularR g a) = _
    have ht : G.regularR (g⁻¹*k*g) a = a := ha _ ((h.points k).mp hk)
    rw [← mul_apply_eq_comp,← map_mul,show k*g = g*(g⁻¹*k*g) from by group,
      map_mul,mul_apply_eq_comp,ht]
  · simp only [LinearMap.comp_apply,P.fixes _ (h.maps ha),hc]
  · simp only [LinearMap.comp_apply,hm,P.linear _ (h.maps ha),hc]
  simp only [LinearMap.comp_apply]
  rw [← G.commutesLR k g a,P.commute,← G.commutesLR]


end PhaseTwo.Rep
