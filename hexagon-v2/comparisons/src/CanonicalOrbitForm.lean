import PhaseTwo.ManuscriptPicardPoly

/-!
# Natural action on the dual of alternating multiderivations

Conjugate each multiderivation by the given algebra automorphism.
The corresponding formula on its dual uses the inverse on the argument.
The dual basis element is the invariant volume when the chosen vector
is invariant. Its dilation weight is opposite to the vector weight.
-/

namespace CanonicalOrbit
noncomputable section
open PhaseTwo.ManuscriptPicard (poly canonical)
open PhaseTwo.ManuscriptVolume (Jacobian)
open scoped Classical
set_option autoImplicit false
variable {R K ι : Type} [Field K] [CommRing R] [Algebra K R] {J : poly K ι R}

def pushVector (e : R ≃ₐ[K] R) (P : poly K ι R) : poly K ι R := by
  have h : Jacobian K P.val := P.property
  refine ⟨fun x => e (P.val (e.symm ∘ x)),?_⟩
  constructor
  · intro x i a b
    rw [Function.comp_update,Function.comp_update,Function.comp_update,map_add,h.add,map_add]
  · intro x i a b
    rw [Function.comp_update,Function.comp_update,Function.comp_update,map_mul,h.mul,
      map_add,map_mul,map_mul,e.apply_symm_apply,e.apply_symm_apply]
  · intro x i a
    rw [Function.comp_update,AlgEquiv.commutes,h.constant,map_zero]
  intro x i j hij
  rw [Function.comp_update]
  change e (P.val (Function.update (e.symm ∘ x) i ((e.symm ∘ x) j))) = 0
  rw [h.repeat' _ _ _ hij,map_zero]

theorem pushVector_apply (e : R ≃ₐ[K] R) (P : poly K ι R) (x : ι → R) :
    (pushVector e P).val x = e (P.val (e.symm ∘ x)) := rfl

theorem pushVector_add (e : R ≃ₐ[K] R) (P Q : poly K ι R) :
    pushVector e (P + Q) = pushVector e P + pushVector e Q :=
  Subtype.ext (funext fun _ => map_add e _ _)

theorem pushVector_smul (e : R ≃ₐ[K] R) (a : R) (P : poly K ι R) :
    pushVector e (a • P) = e a • pushVector e P :=
  Subtype.ext (funext fun _ => map_mul e _ _)

def pushForm (e : R ≃ₐ[K] R) (w : canonical K ι R) : canonical K ι R where
  toFun P := e (w (pushVector e.symm P))
  map_add' P Q := by rw [pushVector_add,map_add,map_add]
  map_smul' a P := by
    change e (w (pushVector e.symm (a • P))) = a * e (w (pushVector e.symm P))
    rw [pushVector_smul,map_smul,smul_eq_mul,map_mul,e.apply_symm_apply]

theorem pushForm_apply (e : R ≃ₐ[K] R) (w : canonical K ι R) (P : poly K ι R) :
    pushForm e w P = e (w (pushVector e.symm P)) := rfl

variable (hJ : Function.Bijective (fun a : R => a • J))

def basisVector (hJ : Function.Bijective (fun a : R => a • J)) :
    R ≃ₗ[R] poly K ι R :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (poly K ι R) J) hJ

theorem basisVector_apply (a : R) : basisVector hJ a = a • J := rfl

theorem basis_one : basisVector hJ 1 = J := one_smul R J

include hJ in
theorem form_ext {w v : canonical K ι R} (h : w J = v J) : w = v := by
  apply LinearMap.ext
  intro P
  obtain ⟨a,ha⟩ := hJ.surjective P
  change a • J = P at ha
  rw [← ha,map_smul,map_smul,h]

def volume (hJ : Function.Bijective (fun a : R => a • J)) : canonical K ι R :=
  (basisVector hJ).symm.toLinearMap

theorem volume_apply : volume hJ J = 1 :=
  (basisVector hJ).symm_apply_eq.mpr (basis_one hJ).symm

def volumeEquiv (hJ : Function.Bijective (fun a : R => a • J)) :
    R ≃ₗ[R] canonical K ι R where
  toFun a := a • volume hJ
  invFun w := w J
  left_inv a := by
    change (a • volume hJ) J = a
    rw [LinearMap.smul_apply,volume_apply,smul_eq_mul,mul_one]
  right_inv w := form_ext hJ (by rw [LinearMap.smul_apply,volume_apply,smul_eq_mul,mul_one])
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

theorem volumeEquiv_apply (a : R) : volumeEquiv hJ a J = a := (volumeEquiv hJ).left_inv a

theorem volumeEquiv_one : volumeEquiv hJ 1 = volume hJ := one_smul R _

theorem volume_natural (e : R ≃ₐ[K] R) (t : K)
    (h : ∀ s, J.val (e ∘ s) = t • e (J.val s)) (a : R) :
    pushForm e (volumeEquiv hJ a) = t • volumeEquiv hJ (e a) := by
  have hv : pushVector e.symm J = (algebraMap K R t) • J := by
    refine Subtype.ext (funext fun s => ?_)
    rw [pushVector_apply,AlgEquiv.symm_symm,h,map_smul,e.symm_apply_apply,Algebra.smul_def]
    rfl
  apply form_ext hJ
  rw [pushForm_apply,hv,map_smul,smul_eq_mul,map_mul,AlgEquiv.commutes,LinearMap.smul_apply,
    volumeEquiv_apply,volumeEquiv_apply,Algebra.smul_def]

#print axioms CanonicalOrbit.volumeEquiv
#print axioms CanonicalOrbit.volume_natural

end
end CanonicalOrbit
