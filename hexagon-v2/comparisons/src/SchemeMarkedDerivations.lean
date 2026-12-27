import SchemeMarkedLocal
import Mathlib.RingTheory.Derivation.Basic

/-!
# The tangent space over the actual residue field

Identify the affine tangent with derivations of the local ring into its
residue field. On the local ring itself this is a residue-linear pairing
with its cotangent space. No finite type or reducedness is needed.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.AffineGroup.OrbitRank PhaseTwo.Manuscript.Local
open IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

variable (x : R →ₐ[K] K)

def residueIso : K ≃ₐ[K] ResidueField (Stalk x) :=
  AlgEquiv.ofBijective (Algebra.ofId K (ResidueField (Stalk x))) (residue_bijective x)

theorem residueIso_eval (t : Stalk x) :
    residueIso x (Germ.eval x t) = IsLocalRing.residue (Stalk x) t := by
  symm
  apply (Ideal.Quotient.eq (I := maximalIdeal (Stalk x))).mpr
  rw [← eval_ker, RingHom.mem_ker, map_sub, (Germ.eval x).commutes,
    Algebra.algebraMap_self_apply, sub_self]

def changeIdeal : (RingHom.ker (Germ.eval x)).Cotangent ≃ₗ[K] CotangentSpace (Stalk x) :=
  (Ideal.Cotangent.equivOfEq _ _ (eval_ker x)).restrictScalars K

theorem changeIdeal_base (a : R) :
    changeIdeal x (classAt (Germ.eval x) (Germ.η x a)) =
      localCotangent x (classAt x a) := by
  change (maximalIdeal (Stalk x)).toCotangent
      (LinearEquiv.ofEq _ _ (eval_ker x) (center (Germ.eval x) (Germ.η x a))) =
    localCotangent x ((RingHom.ker x).toCotangent (center x a))
  rw [localCotangent_class]
  apply congrArg (maximalIdeal (Stalk x)).toCotangent
  apply Subtype.ext
  change (center (Germ.eval x) (Germ.η x a)).val = Germ.η x (center x a).val
  rw [center_val, center_val, Germ.eval_η, map_sub, (Germ.η x).commutes]

def tangentOnStalk : tangentSpace x ≃ₗ[K] tangentSpace (Germ.eval x) :=
  ((localDual x).trans (changeIdeal x).dualMap).trans (affineDual (Germ.eval x)).symm

theorem tangentOnStalk_base (v : tangentSpace x) (a : R) :
    (tangentOnStalk x v).val (Germ.η x a) = v.val a := by
  change localDual x v (changeIdeal x (classAt (Germ.eval x) (Germ.η x a))) = _
  rw [changeIdeal_base]
  change affineDual x v ((localCotangent x).symm (localCotangent x (classAt x a))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact restrictTangent_center x v a

theorem tangentOnStalk_ext (v w : tangentSpace (Germ.eval x))
    (h : ∀ a, v.val (Germ.η x a) = w.val (Germ.η x a)) : v = w := by
  obtain ⟨v, rfl⟩ := (tangentOnStalk x).surjective v
  obtain ⟨w, rfl⟩ := (tangentOnStalk x).surjective w
  apply congrArg (tangentOnStalk x)
  exact Subtype.ext (LinearMap.ext fun a => (tangentOnStalk_base x v a).symm.trans
    ((h a).trans (tangentOnStalk_base x w a)))

abbrev PointDerivation := Derivation K (Stalk x) (ResidueField (Stalk x))

/-- Changing the values from K to the residue field turns exactly the
release product rule into mathlib's Leibniz identity. -/
def residueDerivation : tangentSpace (Germ.eval x) ≃ₗ[K] PointDerivation x where
  toFun v := Derivation.mk' ((residueIso x).toLinearMap.comp v.val) (by
    intro a b
    change residueIso x (v.val (a*b)) =
      a • residueIso x (v.val b) + b • residueIso x (v.val a)
    rw [v.property, map_add, map_mul, map_mul, residueIso_eval, residueIso_eval,
      Algebra.smul_def, Algebra.smul_def, ResidueField.algebraMap_eq])
  invFun D := ⟨(residueIso x).symm.toLinearMap.comp D.toLinearMap, by
    intro a b
    change (residueIso x).symm (D (a*b)) =
      Germ.eval x a * (residueIso x).symm (D b) + Germ.eval x b * (residueIso x).symm (D a)
    apply (residueIso x).injective
    rw [AlgEquiv.apply_symm_apply, D.leibniz, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, residueIso_eval, residueIso_eval,
      Algebra.smul_def, Algebra.smul_def, ResidueField.algebraMap_eq]⟩
  left_inv v := Subtype.ext (LinearMap.ext fun a => (residueIso x).symm_apply_apply (v.val a))
  right_inv D := Derivation.ext fun a => (residueIso x).apply_symm_apply (D a)
  map_add' v w := Derivation.ext fun a => map_add (residueIso x) (v.val a) (w.val a)
  map_smul' c v := Derivation.ext fun a => map_smul (residueIso x) c (v.val a)

def pointDeriv : tangentSpace x ≃ₗ[K] PointDerivation x :=
  (tangentOnStalk x).trans (residueDerivation x)

theorem pointDeriv_base (v : tangentSpace x) (a : R) :
    pointDeriv x v (Germ.η x a) = residueIso x (v.val a) :=
  congrArg (residueIso x) (tangentOnStalk_base x v a)

def residueDual : Module.Dual K (CotangentSpace (Stalk x)) ≃ₗ[K]
    Module.Dual (ResidueField (Stalk x)) (CotangentSpace (Stalk x)) :=
  letI := IsScalarTower.to₁₃₄ K (Stalk x) (ResidueField (Stalk x)) (CotangentSpace (Stalk x))
  ((LinearEquiv.refl K (CotangentSpace (Stalk x))).arrowCongr
    (residueIso x).toLinearEquiv).trans
      (LinearMap.extendScalarsOfSurjectiveEquiv (residue_bijective x).2)

def residuePairing : PointDerivation x ≃ₗ[ResidueField (Stalk x)]
    Module.Dual (ResidueField (Stalk x)) (CotangentSpace (Stalk x)) :=
  (((residueDerivation x).symm.trans (affineDual (Germ.eval x))).trans
    ((changeIdeal x).symm.dualMap.trans (residueDual x))).extendScalarsOfSurjective
      (residue_bijective x).2

theorem residuePairing_class (D : PointDerivation x) (b : maximalIdeal (Stalk x)) :
    residuePairing x D (IsLocalRing.toCotangentSpace (Stalk x) b) = D b.val :=
  (residueIso x).apply_symm_apply (D b.val)

theorem residuePairing_natural (v : tangentSpace x) :
    residuePairing x (pointDeriv x v) = residueDual x (localDual x v) := by
  apply LinearMap.ext
  intro z
  obtain ⟨u, rfl⟩ := (localCotangent x).surjective z
  obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective u
  rw [localCotangent_class]
  change residuePairing x (pointDeriv x v)
    (IsLocalRing.toCotangentSpace _ ⟨Germ.η x a.val, eta_le x a.property⟩) =
      residueIso x (localDual x v ((maximalIdeal (Stalk x)).toCotangent
        ⟨Germ.η x a.val, eta_le x a.property⟩))
  rw [residuePairing_class, localDual_class]
  exact pointDeriv_base x v a.val

end
end SchemeMarked

#print axioms SchemeMarked.residueIso_eval
#print axioms SchemeMarked.tangentOnStalk_base
#print axioms SchemeMarked.pointDeriv
#print axioms SchemeMarked.pointDeriv_base
#print axioms SchemeMarked.residuePairing
#print axioms SchemeMarked.residuePairing_class
#print axioms SchemeMarked.residuePairing_natural
