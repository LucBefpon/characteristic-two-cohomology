import CharTwo.ScalarTate
import CharTwo.FixedAlgebras

/-!
# First-kernel invariants on scalar extensions

The test for invariance uses all algebras, including nonreduced ones.
Restriction of a point preserves the first-kernel equations. Therefore
equivariance on test points suffices to extend invariant functions.
-/
namespace CharTwo
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (k : Scalar.Extends K L j)

namespace Scalar.Extends
variable {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]

def point (p : C →ₐ[L] R) : B →ₐ[K] R where
  __ := p.toRingHom.comp j
  commutes' c := by
    change p (j (algebraMap K B c)) = _
    rw [k.scalar,p.commutes,← IsScalarTower.algebraMap_apply]

theorem point_apply (p : C →ₐ[L] R) (b : B) : k.point p b = p (j b) := rfl

end Scalar.Extends

namespace AffineGroup
variable {A : Type} [CommRing A] [Algebra K A] (G : AffineGroup K A)

theorem restrictPoint_first (L R : Type) [Field L] [Algebra K L] [CommRing R]
    [Algebra L R] [Algebra K R] [IsScalarTower K L R] (g : (G.extendField L).Point R)
    (hg : (G.extendField L).InFirst g) : G.InFirst (G.restrictPoint L R g) := by
  intro a
  rw [G.restrictPoint_eval,hg,G.extendField_ε,← IsScalarTower.algebraMap_apply]

variable {G} (X : G.AlgebraAction B) (Y : (G.extendField L).AlgebraAction C)

theorem scalar_first
    (he : ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
      (p : C →ₐ[L] R) (g : (G.extendField L).Point R),
      k.point (Y.point p g) = X.point (k.point p) (G.restrictPoint L R g))
    {b : B} (hb : b ∈ X.firstInvariants) : j b ∈ Y.firstInvariants := by
  intro R _ _ p g hg
  let : Algebra K R := Algebra.compHom R (algebraMap K L)
  let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change k.point (Y.point p g) b = k.point p b
  rw [he]
  exact hb R _ _ (G.restrictPoint_first L R g hg)

include k in
theorem scalar_surjective {D E : Type} [CommRing D] [Algebra K D] [CommRing E] [Algebra L E]
    {i : D →+* E} (h : Scalar.Extends K L i)
    (f : D →ₐ[K] X.firstInvariants) (g : E →ₐ[L] Y.firstInvariants)
    (he : ∀ a, (g (i a)).val = j (f a).val)
    (hi : ∀ b ∈ X.firstInvariants, j b ∈ Y.firstInvariants)
    (hg : Function.Surjective g) : Function.Surjective f := by
  intro b
  obtain ⟨x,hx⟩ := hg ⟨j b.val,hi _ b.property⟩
  obtain ⟨a,ha⟩ := h.range_descend k (X.firstInvariants.val.comp f)
    (Y.firstInvariants.val.comp g) he (c := b.val)
    (show Y.firstInvariants.val.comp g x = j b.val from congrArg Subtype.val hx)
  exact ⟨a,Subtype.ext ha⟩

end AffineGroup
end
end CharTwo
