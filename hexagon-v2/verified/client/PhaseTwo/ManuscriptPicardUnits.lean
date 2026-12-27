import PhaseTwo.ManuscriptPicardProfile
import PhaseTwo.ManuscriptPicardClassification
import PhaseTwo.ManuscriptPicardSimplyConnected

/-!
# Units and the identity eigenspace

Units of the ordinary normalization have constant image after passage
to the graded Lie algebra. Squaring a translation eigenfunction places
it in the base ring. Therefore an invertible eigenfunction necessarily
has the identity character.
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

open _root_.PhaseTwo.ManuscriptOrbit.Double
open CharTwo.ExtensionA204.OrbitAndOrdinary

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

theorem scalar_square {u : orbit_normal red x} (hu : IsUnit u) :
    ∃ c : K, u.val ^ 2 = algebraMap K C c := by
  obtain ⟨e,_,_⟩ := unique_restriction red x
  obtain ⟨ι,hι⟩ := lifts e
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨_,⟨_,hl,_⟩,_⟩ := paired_face.{0} red d x
  let := hl.ring.domain
  let g := ManuscriptOrbit.Double.ordinary red x
  obtain ⟨c,hc⟩ := graded_zero red x (ι u)
  have he := Polynomial.eq_C_of_natDegree_eq_zero
    (Polynomial.natDegree_eq_zero_of_isUnit ((hu.map ι).map (gradingMap g)))
  have ha : ι u = algebraMap K _ c := by
    change (gradingMap g (ι u)).eval 0 = _ at hc
    have h₁ := grading_one g (ι u)
    rw [he,Polynomial.eval_C] at hc h₁
    exact h₁.symm.trans hc
  refine ⟨c,?_⟩
  rw [← hι,section_sq,ha,e.commutes,Subalgebra.coe_algebraMap,AlgHom.commutes]

namespace Label
variable (m : Mark red redY π x y F w)

def baseMap (red : G.Reductive) (π : Y.Hom G) (x : Null G) : orbit_normal red x →+* A :=
  (π.pull.comp (orbit_normal red x).val).toRingHom

include m in
theorem unit_square {a : A} (hu : IsUnit a) (ha : eig m 1 a) :
    ∃ c : K, a^2 = algebraMap K A c := by
  let := redY.domain
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨p,hp⟩ := (eig_one m _).mp ha
  have hn : Fixed (fiber red π x).incl (u⁻¹).val := by
    apply fixed_cancel u.ne_zero ((fixed_iff red m.isogeny x _).mpr ⟨p,hp⟩)
    rw [Units.inv_mul,fixed_iff_co,map_one]
    rfl
  obtain ⟨q,hq⟩ := (fixed_iff red m.isogeny x _).mp hn
  have hpq : p*q = 1 := by
    apply Subtype.ext
    apply m.isogeny.pull_injective
    rw [Subalgebra.coe_mul,map_mul,hp,hq,Units.mul_inv,Subalgebra.coe_one,map_one]
  have hpu : IsUnit p := ⟨⟨p,q,hpq,(mul_comm _ _).trans hpq⟩,rfl⟩
  obtain ⟨c,hc⟩ := scalar_square hpu
  exact ⟨c,by rw [← hp,← map_pow,hc,π.pull.commutes]⟩

theorem unit {χ : X m} {a : A} (ha : eig m χ a) (hu : IsUnit a) : χ = 1 := by
  let := redY.domain
  let := Y.coordinate_char
  have h := eig_mul m ha ha
  rw [square m,← sq] at h
  obtain ⟨c,hc⟩ := unit_square m (hu.pow 2) h
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  have he : a^2 = algebraMap K A b := by
    apply frobenius_inj A 2
    change (a^2)^2 = (algebraMap K A b)^2
    rw [hc,← map_pow,hb]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  have he' : a = algebraMap K A t := by
    apply frobenius_inj A 2
    change a^2 = (algebraMap K A t)^2
    rw [he,← map_pow,ht]
  have h₁ : eig m 1 a := (eig_one m a).mpr
    ⟨algebraMap K _ t,by rw [Subalgebra.coe_algebraMap,π.pull.commutes,← he']⟩
  apply profile_injective m
  by_contra hn
  obtain ⟨μ,hμ⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr hn)
  rw [map_sub] at hμ
  have eq := (eig_slice m ha μ).symm.trans (eig_slice m h₁ μ)
  rw [smul_left_injective K hu.ne_zero eq,sub_self] at hμ
  exact zero_ne_one hμ

def grading : Grading (baseMap red π x) (X m) where
  eig := eig m
  zero χ := by rw [eig,map_zero,TensorProduct.tmul_zero]
  add := by
    intro χ a b ha hb
    unfold eig at *
    rw [map_add,ha,hb,TensorProduct.tmul_add]
  mul := eig_mul m
  image := eig_one m
  injective := fun _ _ h => Subtype.ext (m.isogeny.pull_injective h)
  unit := unit m

end Label
end PhaseTwo.ManuscriptPicard
