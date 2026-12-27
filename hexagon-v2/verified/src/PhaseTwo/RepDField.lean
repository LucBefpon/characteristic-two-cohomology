import PhaseTwo.RepDProduct

/-!
# Dominant equivariant rational maps seen on function fields

The action on functions extends uniquely to fractions. Equivariance
on an arbitrary test algebra restricts at the generic point to the
ordinary intertwining identities for every geometric group element.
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
open scoped TensorProduct
open Algebra.TensorProduct


section
omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem acts_injectively (Y : G.AlgebraAction C) (g : G.Point K) :
    Function.Injective (Y.act g) := by
  have h : Function.LeftInverse (Y.act g⁻¹) (Y.act g) := by
    intro c
    rw [← AlgHom.comp_apply,← act_mul,inv_mul_cancel,act_one,AlgHom.id_apply]
  exact h.injective

theorem acts_on_base {R : Type} [CommRing R] [Algebra K R]
    (Y : G.AlgebraAction C) (p : C →ₐ[K] R) (g : G.Point K) :
    Y.point p (base R g) = p.comp (Y.act g) := by
  rw [act,point_extend,extend_base,AlgHom.comp_id]

variable [IsDomain C]

def fractionAct (Y : G.AlgebraAction C) (g : G.Point K) : FractionRing C →ₐ[K] FractionRing C where
  toRingHom := Degree.fieldMap (Y.act g).toRingHom (acts_injectively Y g)
  commutes' k := by
    rw [IsScalarTower.algebraMap_apply K C (FractionRing C)]
    exact (Degree.fieldMap_apply (Y.act g).toRingHom (acts_injectively Y g) _).trans
      (congrArg (algebraMap C (FractionRing C)) ((Y.act g).commutes k))

theorem fractionAct_base (Y : G.AlgebraAction C) (g : G.Point K) (c : C) :
    fractionAct Y g (algebraMap C (FractionRing C) c) =
      algebraMap C (FractionRing C) (Y.act g c) :=
  Degree.fieldMap_apply (Y.act g).toRingHom (acts_injectively Y g) c

def FieldRational (X : G.AlgebraAction B) (Y : G.AlgebraAction C) : Prop :=
  ∃ f : B →ₐ[K] FractionRing C, Function.Injective f ∧
    ∀ (g : G.Point K) (b : B), f (X.act g b) = fractionAct Y g (f b)

omit [IsDomain C] in
theorem fraction_lift_injective {s : C} {p : C →ₐ[K] FractionRing C}
    (hi : Function.Injective p) (hs : IsUnit (p s)) :
    Function.Injective (awayLiftAlgHom p hs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,c,hz'⟩ := IsLocalization.Away.surj s z
  have he := congrArg (awayLiftAlgHom p hs) hz'
  rw [map_mul,hz,zero_mul,awayLiftAlgHom_algebraMap] at he
  have hc := hi (he.symm.trans (map_zero p).symm)
  rw [hc,map_zero] at hz'
  have hu : IsUnit (algebraMap C (Localization.Away s) s) :=
    IsLocalization.Away.algebraMap_isUnit s
  exact (hu.pow n).mul_left_inj.mp (hz'.trans (zero_mul _).symm)

end

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem field_rational_of_dominant [IsDomain C] (h : DominantEquivariantRationalMap X Y) :
    FieldRational X Y := by
  obtain ⟨s,hs,f,hf,he⟩ := h
  let p := IsScalarTower.toAlgHom K C (FractionRing C)
  have hi : Function.Injective p := IsFractionRing.injective C _
  have hu : IsUnit (p s) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff p hi).mpr hs)
  refine ⟨(awayLiftAlgHom p hu).comp f,(fraction_lift_injective hi hu).comp hf,?_⟩
  intro g b
  have hgp : Y.point p (base _ g) = (fractionAct Y g).comp p := by
    rw [acts_on_base]
    exact AlgHom.ext fun c => (fractionAct_base Y g c).symm
  have hv : IsUnit (Y.point p (base _ g) s) := by
    rw [hgp]
    exact hu.map (fractionAct Y g)
  have ht := he _ p hu (base _ g) hv
  rw [acts_on_base X] at ht
  have ht' : awayLiftAlgHom (Y.point p (base _ g)) hv =
      (fractionAct Y g).comp (awayLiftAlgHom p hu) := by
    clear ht
    revert hv
    rw [hgp]
    intro _
    exact awayLiftAlgHom_comp p hu (fractionAct Y g)
  rw [ht'] at ht
  exact (DFunLike.congr_fun ht b).symm

end PhaseTwo.Rep
