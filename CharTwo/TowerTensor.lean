import CharTwo.ScalarExtension

/-!
# Coherence of tensor product comparison maps

The equality on elements of the original algebra determines the full
tensor product diagram. The algebras at M reached directly and through L
can have distinct presentations.
-/
namespace CharTwo.Scalar.Extends
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L M R S T U : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra K R] [Algebra L S] [Algebra M T] [Algebra M U]
    {p : R →+* S} {q : S →+* T} {r : R →+* U}

/-- Equality of the two maps from the iterated tensor product. -/
theorem tower (hp : Extends K L p) (hq : Extends L M q) (hr : Extends K M r)
    (e : T ≃ₐ[M] U) (he : ∀ x, e (q (p x)) = r x) :
    e.toAlgHom.comp (hq.equiv.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id M M) hp.equiv.toAlgHom)) =
    hr.equiv.toAlgHom.comp (cancelBaseChange K L M M R).toAlgHom := by
  let _ : Algebra L U := Algebra.compHom U (algebraMap L M)
  let _ := IsScalarTower.of_compHom L M U
  apply Algebra.TensorProduct.ext'
  intro c y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
    rw [TensorProduct.tmul_add, map_add, map_add, hy, hz]
  | tmul d x =>
    rw [AlgHom.comp_apply,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom,AlgEquiv.coe_toAlgHom,AlgEquiv.coe_toAlgHom,hp.equiv_tmul,hq.equiv_tmul,
      AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.coe_toAlgHom,cancelBaseChange_tmul,hr.equiv_tmul]
    rw [Algebra.smul_def d,map_mul,hq.scalar,map_smul,map_mul,e.commutes,he,
      ← Algebra.smul_def,Algebra.smul_def d,mul_comm,← mul_smul]

end
end CharTwo.Scalar.Extends

