import PhaseTwo.ManuscriptPicardCocycle
import PhaseTwo.ManuscriptPicardUTransport
import PhaseTwo.OrbitFieldChainImage
import PhaseTwo.ManuscriptOrbitTranslationProjection

/-!
# Scalar extension and polynomial conjugation paths

The auxiliary field for the paths may be an algebraic closure. It is
independent of the Galois splitting field used for the Springer argument.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B R T D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing D] [Algebra K D]
    {N : AffineGroup K B}

def baseMap (L : Type) [Field L] [Algebra K L] (f : R →ₐ[K] A) :
    L ⊗[K] R →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.map (AlgHom.id K L) f

theorem baseMap_tmul (f : R →ₐ[K] A) (c : L) (r : R) :
    baseMap L f (c ⊗ₜ[K] r) = c ⊗ₜ[K] f r := by
  rw [baseMap,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]

theorem baseMap_up (L : Type) [Field L] [Algebra K L] (f : R →ₐ[K] A) (r : R) :
    baseMap L f (up L r) = up L (f r) := baseMap_tmul f 1 r

theorem baseMap_injective (L : Type) [Field L] [Algebra K L] {f : R →ₐ[K] A}
    (hf : Function.Injective f) : Function.Injective (baseMap L f) :=
  OrbitFieldChain.tensor_injective (p := AlgHom.id K L) (q := f) Function.injective_id hf

def rightMap (B : Type) [CommRing B] [Algebra K B] (f : A →ₐ[K] T) :
    B ⊗[K] A →ₐ[K] B ⊗[K] T := Algebra.TensorProduct.map (AlgHom.id K B) f

theorem rightMap_tmul (p : A →ₐ[K] T) (b : B) (a : A) :
    rightMap B p (b ⊗ₜ[K] a) = b ⊗ₜ[K] p a := by
  rw [rightMap,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]

theorem rightMap_slice (p : A →ₐ[K] T) (μ : B →ₗ[K] K) (z : B ⊗[K] A) :
    CharTwo.slice μ (rightMap B p z) = p (CharTwo.slice μ z) :=
  (ManuscriptOrbit.Translation.sliced_map μ p z).symm

namespace Action

variable (M : Action N A)

def expand (z : N.Point T) (g : L ⊗[K] A →ₐ[K] T) : L ⊗[K] A →ₐ[K] T :=
  productMap (g.comp includeLeft) (M.act z (g.comp (up L)))

theorem expand_up (z : N.Point T) (g : L ⊗[K] A →ₐ[K] T) (a : A) :
    M.expand z g (up L a) = M.act z (g.comp (up L)) a := by
  rw [expand,up,includeRight_apply,productMap_apply_tmul,map_one,one_mul]

theorem expand_tmul (z : N.Point T) (g : L ⊗[K] A →ₐ[K] T) (c : L) (a : A) :
    M.expand z g (c ⊗ₜ[K] a) = g (c ⊗ₜ[K] (1 : A)) * M.act z (g.comp (up L)) a := by
  rw [expand,productMap_apply_tmul]
  rfl

theorem expand_over {f : R →ₐ[K] A} (ho : M.Over f) (z : N.Point T)
    (g : L ⊗[K] A →ₐ[K] T) (r : L ⊗[K] R) :
    M.expand z g (baseMap L f r) = g (baseMap L f r) := by
  induction r using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul c a =>
    rw [baseMap_tmul,expand_tmul,ho T z _ a,AlgHom.comp_apply,← map_mul]
    change g ((c ⊗ₜ[K] (1:A)) * ((1:L) ⊗ₜ[K] f a)) = _
    rw [tmul_mul_tmul,mul_one,one_mul]

theorem expanded_co (g : A →ₐ[K] T) (a : A) :
    M.act (T := B ⊗[K] T) ⟨includeLeft⟩ (includeRight.comp g) a = rightMap B g (M.co a) := by
  rw [← M.co_eval]
  suffices productMap (includeLeft : B →ₐ[K] B ⊗[K] T) (includeRight.comp g) =
      rightMap B g by exact DFunLike.congr_fun this _
  apply Algebra.TensorProduct.ext'
  intro b x
  rw [productMap_apply_tmul,rightMap_tmul]
  change (b ⊗ₜ[K] (1:T))*((1:B) ⊗ₜ[K] g x) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

/-- A polynomial path on the pair of varieties, starting at the identity
upstairs. Its endpoint must commute with translations. -/
structure Motion (f : R →ₐ[K] A) (L : Type) [Field L] [Algebra K L] where
  P : L ⊗[K] R →+* (L ⊗[K] R)[X]
  Q : L ⊗[K] A →+* (L ⊗[K] A)[X]
  zero : ∀ a, (Q a).eval 0 = a
  over : ∀ r, (P r).map (baseMap L f).toRingHom = Q (baseMap L f r)
  q : L ⊗[K] A →ₐ[K] L ⊗[K] A
  one : ∀ a, (Q a).eval 1 = q a
  commutes : ∀ (T : Type) [CommRing T] [Algebra K T] (z : N.Point T) (g : L ⊗[K] A →ₐ[K] T),
    M.expand z (g.comp q) = (M.expand z g).comp q

variable {M} {f : R →ₐ[K] A}

theorem Motion.co (m : M.Motion f L) (a : A) :
    M.expand (T := B ⊗[K] (L ⊗[K] A)) ⟨includeLeft⟩ includeRight (m.q (up L a)) =
      rightMap B m.q (rightMap B (up L) (M.co a)) := by
  let z : N.Point (B ⊗[K] (L ⊗[K] A)) := ⟨includeLeft⟩
  let g : L ⊗[K] A →ₐ[K] B ⊗[K] (L ⊗[K] A) := includeRight
  change ((M.expand z g).comp m.q) (up L a) = _
  rw [← m.commutes,expand_up]
  change M.act z (g.comp (m.q.comp (up L))) a = _
  refine (M.expanded_co (m.q.comp (up L)) a).trans ?_
  generalize M.co a = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul b a => rw [rightMap_tmul,rightMap_tmul,rightMap_tmul,AlgHom.comp_apply]

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
