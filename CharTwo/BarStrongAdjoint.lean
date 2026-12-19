import CharTwo.VertexFRegular
import CharTwo.VertexCoind

/-!
# Recovering splittings from a perfect relative multiplication pairing
If multiplication followed by a trace identifies a ring with its
relative dual, an additive Frobenius-linear functional into the base
ring determines a unique Frobenius-linear operator on the extension.
A finite basis test then verifies a splitting at a specified element.
-/
noncomputable section
namespace CharTwo.Vertex.FRegular
open Injective
set_option autoImplicit false

variable {S R I : Type} [CommRing S] [CommRing R] [Algebra S R] [CharP R 2]
  {e : ℕ} {f : R →+ S}
  (hf : ∀ p x, f ((algebraMap S R p)^(2^e)*x) = p*f x)

def dualOperator (hf : ∀ p x, f ((algebraMap S R p)^(2^e)*x) = p*f x) :
    R →+ Coind S R S where
  toFun x := Coind.ofLin {
    toFun y := f (y^(2^e)*x)
    map_add' y z := by
      rw [← iterateFrobenius_def,map_add,iterateFrobenius_def,iterateFrobenius_def,add_mul,map_add]
    map_smul' p y := by
      change f ((p • y)^(2^e)*x) = p*f (y^(2^e)*x)
      rw [Algebra.smul_def,mul_pow,mul_assoc,hf] }
  map_zero' := by
    apply Coind.ext
    intro y
    change f (y^(2^e)*0) = 0
    rw [mul_zero,map_zero]
  map_add' x z := by
    apply Coind.ext
    intro y
    change f (y^(2^e)*(x+z)) = f (y^(2^e)*x) + f (y^(2^e)*z)
    rw [mul_add,map_add]

theorem dualOperator_apply (x y : R) :
    dualOperator hf x y = f (y^(2^e)*x) := rfl

theorem dualOperator_mul (x y : R) :
    dualOperator hf (x^(2^e)*y) = x • dualOperator hf y := by
  apply Coind.ext
  intro z
  rw [Coind.act_apply,dualOperator_apply,dualOperator_apply,mul_pow,mul_assoc]

variable (m : R →ₗ[S] S) (hm : Function.Bijective (Coind.adjoint (A := R) m))

/-- The value operator is characterized by its pairing with every multiplier. -/
def recoverOperator (hm : Function.Bijective (Coind.adjoint (A := R) m))
    (hf : ∀ p x, f ((algebraMap S R p)^(2^e)*x) = p*f x) : R →+ R :=
  (LinearEquiv.ofBijective _ hm).symm.toLinearMap.toAddMonoidHom.comp (dualOperator hf)

theorem recoverOperator_adjoint (x : R) :
    Coind.adjoint (A := R) m (recoverOperator m hm hf x) = dualOperator hf x :=
  (LinearEquiv.ofBijective _ hm).apply_symm_apply _

theorem recoverOperator_mul : FLinear e (recoverOperator m hm hf) := by
  intro x y
  apply hm.injective
  rw [recoverOperator_adjoint,dualOperator_mul,← smul_eq_mul,map_smul,recoverOperator_adjoint]

theorem recoverOperator_iff (x y : R) :
    recoverOperator m hm hf x = y ↔ ∀ z, f (z^(2^e)*x) = m (z*y) := by
  rw [← hm.injective.eq_iff,recoverOperator_adjoint]
  exact ⟨fun h z => congrArg (fun a : Coind S R S => a z) h,fun h => Coind.ext h⟩

include hf hm in
theorem splitAt_of_adjoint (B : Module.Basis I S R) {y : R}
    (hy : ∀ i, f ((B i)^(2^e)*y) = m (B i)) : SplitAt y := by
  refine ⟨e,_,recoverOperator_mul hf m hm,hm.injective ?_⟩
  rw [recoverOperator_adjoint]
  change (dualOperator hf y).lin = (Coind.adjoint (A := R) m 1).lin
  apply B.ext
  intro i
  change f ((B i)^(2^e)*y) = m (B i * 1)
  rw [hy,mul_one]

end CharTwo.Vertex.FRegular
