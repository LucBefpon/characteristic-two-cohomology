import PhaseTwo.ManuscriptPicardWeights
import PhaseTwo.ManuscriptPicardEvaluation

/-!
# Right support of normalized functions and the commutator

Right weights of normalized functions lie in the integral image of
one minus the involution. Their chosen lifts evaluate on the translation
subgroup and give the diagonal action on the whole right-weight expansion.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open _root_.PhaseTwo.DefectGood

def preweight (w : F.P ≃ₗ[ℤ] F.P) (i : F.P) : F.P :=
  if h : ∃ b, i = b - w b then h.choose else 0

theorem preweight_eq (w : F.P ≃ₗ[ℤ] F.P) (i : F.P) (h : ∃ b, i = b - w b) :
    i = preweight w i - w (preweight w i) := by
  rw [preweight,dite_eq_left h]
  exact h.choose_spec

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {redY : Y.Reductive} {y : Null Y}

theorem right_image (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    {i : F.P} {a : A} (ha : a ∈ orbit_normal redY y) (hi : d.rightSplit.proj i a ≠ 0) :
    i = preweight w i - w (preweight w i) := by
  apply preweight_eq
  have hh := ha.1
  rw [(group_model redY y).stabilizer,atE,involution_invariant] at hh
  apply (ManuscriptOrdinary.toral_test redY d hn (expPoint redY y).property i
    (anti hn (expPoint redY y).property hh hi)).mp
  intro v
  have ht : Cartier.field Y v.val a = 0 := by
    apply ha.2
    rw [model_differential redY.smooth (group_model redY y),atE,involution_kernel]
    exact v.property.2
  have h := project_field (Y.separating_of_smooth redY.smooth) d i a v.property.1
  rw [ht,map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hi

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem torus_lift (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    {z : Y.Point R} (hz : z ∈ minus π F w R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (e : R →ₐ[K] S),
      Function.Injective e ∧ ∃ v : Fin F.rank → Sˣ,
        conjugated n (F.T.splitMap.hom S v) = Point.extend e z * base S n ∧
        ∀ b, e (z.eval (F.T.charLift b)) = (ringCharacter (b - w b) v : S) := by
  obtain ⟨_,t,ht,rfl⟩ := (minus_iff π F w z).mp hz
  obtain ⟨S,_,_,_,_,hu,_,v,hv⟩ := (cor_translations_scheme (K := K) (w := w) t).mp ht
  let e := IsScalarTower.toAlgHom K R S
  have hz : Point.extend e (F.T.splitMap.hom R t) =
      F.T.splitMap.hom S (v*(torusActRing w.toLinearMap v)⁻¹) := by
    rw [F.T.splitMap.natural,hv]
    rfl
  refine ⟨S,_,_,e,hu,v,?_,fun b => ?_⟩
  · have hm := ManuscriptOrbit.normalizer_on_rings hn v
    have hi' : (base S n)⁻¹ = base S n := by rw [← base_inv,(Chart.invol_iff _).mp hi]
    have he : (F.T.splitMap.hom S (torusActRing w.toLinearMap v))⁻¹ * base S n =
        base S n * (F.T.splitMap.hom S v)⁻¹ := by
      have h₂ : base S n * base S n = 1 := inv_eq_iff_mul_eq_one.mp hi'
      rw [← hm,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,h₂,mul_one,hi']
    rw [hz,map_mul,map_inv,mul_assoc,he,conjugated,mul_assoc]
  change (Point.extend e (F.T.splitMap.hom R t)).eval (F.T.charLift b) = _
  rw [hz,ManuscriptOrbit.LieTranslation.character_value,ringCharacter_mul,ringCharacter_inv,
    ringCharacter_torusActRing,ringCharacter_sub]
  rfl

end PhaseTwo.ManuscriptPicard
