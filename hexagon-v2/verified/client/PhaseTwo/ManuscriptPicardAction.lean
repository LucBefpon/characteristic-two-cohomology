import PhaseTwo.ManuscriptPicardGalois
import PhaseTwo.ManuscriptPicardCharacters
import PhaseTwo.ManuscriptPicardClassification

/-!
# Character spaces for a finite translation action

The action is evaluated on all algebras, as is necessary for the
connected kernel in positive characteristic. A point of the variety
is an algebra homomorphism from its coordinate ring.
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

structure Action (N : AffineGroup K B) (A : Type) [CommRing A] [Algebra K A] where
  act {T : Type} [CommRing T] [Algebra K T] : N.Point T → (A →ₐ[K] T) → (A →ₐ[K] T)
  one {T : Type} [CommRing T] [Algebra K T] (g : A →ₐ[K] T) : act 1 g = g
  mul {T : Type} [CommRing T] [Algebra K T] (z w : N.Point T) (g : A →ₐ[K] T) :
    act (z*w) g = act z (act w g)
  natural {T D : Type} [CommRing T] [Algebra K T] [CommRing D] [Algebra K D]
    (j : T →ₐ[K] D) (z : N.Point T) (g : A →ₐ[K] T) :
    j.comp (act z g) = act (Point.extend j z) (j.comp g)

namespace Action

variable (M : Action N A) (f : R →ₐ[K] A)

def Over : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (z : N.Point T) (g : A →ₐ[K] T) (r : R),
    M.act z g (f r) = g (f r)

def Fibers : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (g h : A →ₐ[K] T),
    (∀ r, g (f r) = h (f r)) → ∃ z : N.Point T, M.act z g = h

def Weight (χ : Characters N) (a : A) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (z : N.Point T) (g : A →ₐ[K] T),
    M.act z g a = z.eval χ.val.val * g a

def co : A →ₐ[K] B ⊗[K] A := M.act ⟨includeLeft⟩ includeRight

theorem co_eval (z : N.Point T) (g : A →ₐ[K] T) (a : A) :
    productMap z.eval g (M.co a) = M.act z g a := by
  let p := productMap z.eval g
  let w : N.Point (B ⊗[K] A) := ⟨includeLeft⟩
  have hw : Point.extend p w = z := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change productMap z.eval g (b ⊗ₜ[K] (1 : A)) = _
    rw [productMap_apply_tmul,map_one,mul_one]
  have hg : p.comp (includeRight : A →ₐ[K] B ⊗[K] A) = g := by
    apply AlgHom.ext
    intro a
    change productMap z.eval g ((1 : B) ⊗ₜ[K] a) = _
    rw [productMap_apply_tmul,map_one,one_mul]
  change (p.comp (M.act w includeRight)) a = _
  rw [M.natural,hw,hg]

theorem weight_iff (χ : Characters N) (a : A) :
    M.Weight χ a ↔ M.co a = χ.val.val ⊗ₜ[K] a := by
  constructor
  · intro h
    have he := h (B ⊗[K] A) ⟨includeLeft⟩ includeRight
    change M.co a = (χ.val.val ⊗ₜ[K] (1:A)) * ((1:B) ⊗ₜ[K] a) at he
    rwa [tmul_mul_tmul,mul_one,one_mul] at he
  intro h T _ _ z g
  rw [← M.co_eval,h,productMap_apply_tmul]

variable {M f}

theorem Weight.mul {χ ψ : Characters N} {a b : A} (ha : M.Weight χ a) (hb : M.Weight ψ b) :
    M.Weight (χ*ψ) (a*b) := by
  intro T _ _ z g
  change _ = z.eval (χ.val.val*ψ.val.val) * _
  rw [map_mul,ha T z g,hb T z g,map_mul,map_mul,mul_mul_mul_comm]

theorem Weight.trivial (e : A →ₐ[K] K) (hs : ScalarUnits K A)
    {χ : Characters N} {a : A} (ha : M.Weight χ a) (hu : IsUnit a) : χ = 1 := by
  obtain ⟨c,rfl⟩ := hs a hu
  let g := (Algebra.ofId K B).comp e
  apply charExt
  change χ.val.val = 1
  have h := ha B N.generic g
  rw [(M.act _ _).commutes,g.commutes,generic_eval] at h
  apply ((hu.map g).mul_left_inj).mp
  rw [one_mul,g.commutes,h.symm]

def Quotient (M : Action N A) (f : R →ₐ[K] A) : Prop :=
  Function.Injective f ∧ ∀ a, M.Weight 1 a ↔ ∃ r, f r = a

theorem quotient [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsDomain A]
    (hf : Function.Injective f) (hc : Covers f.toRingHom) (ho : M.Over f) (ht : M.Fibers f) :
    M.Quotient f := by
  refine ⟨hf,fun a => ⟨fun h => ?_,?_⟩⟩
  · apply regular (p := f.toRingHom) hf hc
    refine GenericConstant.rational hf ?_
    intro T _ _ g g' he _
    obtain ⟨z,rfl⟩ := ht T g g' he
    have h' := h T z g
    change _ = z.eval 1 * _ at h'
    rwa [map_one,one_mul,eq_comm] at h'
  rintro ⟨r,rfl⟩ T _ _ z g
  change _ = z.eval 1 * _
  rw [map_one,one_mul,ho T z g]

def grading (h : M.Quotient f) (e : A →ₐ[K] K) (hs : ScalarUnits K A) :
    Grading f.toRingHom (Characters N) where
  eig := M.Weight
  zero χ T _ _ z g := by rw [map_zero,map_zero,mul_zero]
  add := by
    intro χ a b ha hb T _ _ z g
    rw [map_add,ha T z g,hb T z g,map_add,mul_add]
  mul := Weight.mul
  image := h.2
  injective := h.1
  unit := Weight.trivial e hs

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
