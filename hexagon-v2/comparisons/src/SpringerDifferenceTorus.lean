import PhaseTwo.ManuscriptOrbitTranslationMinors
import PhaseTwo.DerivedCoverCenterRoot
import PhaseTwo.DerivedCoverSchemeKernel

/-!
# Scheme image of 1-w on the torus

The torus morphism is given on every algebra by t ↦ t w(t)⁻¹ followed
by the specified embedding into Y. Compare the kernel of its Laurent
pullback with the fixed-lattice test. Thus the actual ideal of the
intersection is a sum of ideals, without taking a radical.
-/
noncomputable section
namespace SpringerDifferenceTorus
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Lattice
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 150000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {Y : AffineGroup K A} {G : AffineGroup K B} {F : Y.Flag} [IsAlgClosed K]

def difference (w : F.P ≃ₗ[ℤ] F.P) : Y.SplitMap F.rank where
  hom R _ _ :=
    (F.T.splitMap.hom R).comp ((MonoidHom.id _) * (torusActRing w.toLinearMap)⁻¹)
  natural := by
    intro S T _ _ _ _ p x
    change Point.extend p (F.T.splitMap.hom S (x * (torusActRing w.toLinearMap x)⁻¹)) =
      F.T.splitMap.hom T _
    rw [F.T.splitMap.natural]
    congr 1
    funext i
    change Units.map p.toRingHom.toMonoidHom
      (x i * (ringCharacter (w (unitVector i)) x)⁻¹) =
        Units.map p.toRingHom.toMonoidHom (x i) *
          (ringCharacter (w (unitVector i)) (fun j => Units.map p.toRingHom.toMonoidHom (x j)))⁻¹
    rw [map_mul,map_inv,ringCharacter_map]

theorem difference_apply (w : F.P ≃ₗ[ℤ] F.P) (x : Fin F.rank → Rˣ) :
    (difference w).hom R x = F.T.splitMap.hom R (x * (torusActRing w.toLinearMap x)⁻¹) := rfl


theorem fixed (w : F.P ≃ₗ[ℤ] F.P) {a : F.P} (ha : a ∈ fixedLattice w) :
    F.T.charLift a - 1 ∈ RingHom.ker (difference w).pull.toRingHom := by
  let x := SplitMap.universal K F.rank
  change ((difference w).hom _ x).eval (F.T.charLift a - 1) = 0
  rw [difference_apply,map_sub,map_one,char_test,monomial_test]
  change (ringCharacter a (x * (torusActRing w.toLinearMap x)⁻¹) : SplitMap.Laurent K F.rank) - 1 = 0
  rw [ringCharacter_mul,ringCharacter_inv,ringCharacter_torusActRing]
  change (↑(ringCharacter a x * (ringCharacter (w a) x)⁻¹) : SplitMap.Laurent K F.rank) - 1 = 0
  rw [(mem_fixedLattice w a).mp ha,mul_inv_cancel,Units.val_one,sub_self]

theorem image (w : F.P ≃ₗ[ℤ] F.P) (z : Y.Point R) :
    (∃ t ∈ oneSubWTorusScheme w R, F.T.splitMap.hom R t = z) ↔
      RingHom.ker (difference w).pull.toRingHom ≤ RingHom.ker z.eval.toRingHom := by
  constructor
  · rintro ⟨t,ht,rfl⟩ a ha
    obtain ⟨S,_,_,_,_,hi,_,u,hu⟩ := (oneSubWTorus_fppf_lift t).mp ht
    let p := IsScalarTower.toAlgHom K R S
    have e : Point.extend p (F.T.splitMap.hom R t) = (difference w).hom S u := by
      rw [F.T.splitMap.natural,difference_apply,hu]
      rfl
    apply hi
    change (Point.extend p (F.T.splitMap.hom R t)).eval a = algebraMap R S 0
    rw [e,SplitMap.hom_eval,show (difference w).pull a = 0 from ha,map_zero,map_zero]
  intro h
  obtain ⟨I,hI⟩ := F.T.splitMap_closed.2
  have le : I ≤ RingHom.ker (difference w).pull.toRingHom := by
    let x := SplitMap.universal K F.rank
    exact (hI _ ((difference w).hom _ x)).mp ⟨_,(difference_apply w x).symm⟩
  obtain ⟨t,rfl⟩ := (hI R z).mpr (le.trans h)
  refine ⟨t,?_,rfl⟩
  intro a ha
  have hz : (F.T.splitMap.hom R t).eval (F.T.charLift a - 1) = 0 := h (fixed w ha)
  rw [map_sub,map_one,sub_eq_zero,char_test,monomial_test] at hz
  exact Units.ext hz

theorem intersection (ρ : Y.Hom G) (w : F.P ≃ₗ[ℤ] F.P) (z : Y.Point R) :
    z ∈ minus ρ F w R ↔ (SchemeKernel.equations ρ).ideal ⊔
      RingHom.ker (difference w).pull.toRingHom ≤ RingHom.ker z.eval.toRingHom := by
  rw [minus_iff,sup_le_iff,←(SchemeKernel.equations ρ).test,image]
  rfl

theorem ideal (ρ : Y.Hom G) (w : F.P ≃ₗ[ℤ] F.P) (U : Y.SubgroupEquations)
    (hU : ∀ (T : Type) [CommRing T] [Algebra K T], U.points T = minus ρ F w T) :
    U.ideal = (SchemeKernel.equations ρ).ideal ⊔ RingHom.ker (difference w).pull.toRingHom := by
  let I := (SchemeKernel.equations ρ).ideal ⊔ RingHom.ker (difference w).pull.toRingHom
  have e (T : Type) [CommRing T] [Algebra K T] (z : Y.Point T) :
      U.ideal ≤ RingHom.ker z.eval.toRingHom ↔ I ≤ RingHom.ker z.eval.toRingHom := by
    rw [←U.test,hU,intersection]
  have eq (J : Ideal A) : U.ideal ≤ J ↔ I ≤ J := by
    have he := e (A ⧸ J) ⟨Ideal.Quotient.mkₐ K J⟩
    have hk : RingHom.ker (Ideal.Quotient.mkₐ K J).toRingHom = J :=
      Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem
    exact hk ▸ (show U.ideal ≤ RingHom.ker (Ideal.Quotient.mkₐ K J).toRingHom ↔
      I ≤ RingHom.ker (Ideal.Quotient.mkₐ K J).toRingHom from he)
  exact le_antisymm ((eq I).mpr le_rfl) ((eq U.ideal).mp le_rfl)

#print axioms difference_apply
#print axioms image
#print axioms intersection
#print axioms ideal
end SpringerDifferenceTorus
