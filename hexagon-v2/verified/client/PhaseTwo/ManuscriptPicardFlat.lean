import PhaseTwo.ManuscriptPicardFiber
import PhaseTwo.ManuscriptNormalDivides

/-!
# Descent of flatness, normality, and invariant functions

The geometric fibers computed on all algebras have constant length.
Over the algebraic closure this gives flatness by the finite-rank
criterion. Faithful flatness then descends along the field extension.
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

open OrbitOpen Rep

theorem extension_eq (f : R →ₐ[K] A) (z : L ⊗[K] R) :
    extensionMap L f z = baseMap L f z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c a =>
    rw [extensionMap,Algebra.TensorProduct.map_tmul,baseMap_tmul,AlgHom.id_apply]

theorem extension_inj (L : Type) [Field L] [Algebra K L] {f : R →ₐ[K] A}
    (hf : Function.Injective f) : Function.Injective (extensionMap L f) :=
  fun x y he => baseMap_injective L hf
    ((extension_eq f x).symm.trans (he.trans (extension_eq f y)))

theorem extension_finite (L : Type) [Field L] [Algebra K L] {f : R →ₐ[K] A}
    (hf : f.toRingHom.Finite) : (extensionMap L f).toRingHom.Finite := by
  let := f.toAlgebra
  let : Algebra R (L ⊗[K] R) := rightAlgebra
  let : Algebra (L ⊗[K] R) (L ⊗[K] A) := (extensionMap L f).toRingHom.toAlgebra
  let e : ((L ⊗[K] R) ⊗[R] A) ≃ₐ[L ⊗[K] R] (L ⊗[K] A) := Clauses.coordinateBaseChange L f
  let : Module.Finite R A := hf
  let := Module.Finite.base_change R (L ⊗[K] R) A
  exact Module.Finite.equiv e.toLinearEquiv

omit [Algebra K A] [Algebra K R] in
theorem normal_of_faithful [IsDomain R] [IsDomain A] [IsIntegrallyClosed A]
    {f : R →+* A} (hf : OrbitOpen.FaithfullyFlat f) : IsIntegrallyClosed R := by
  let := f.toAlgebra
  have hp : OrbitOpen.Pure R A := hf.pure
  apply ManuscriptNormal.normal_dvd f (OrbitOpen.Pure.injective hp)
  rintro d x ⟨a,ha⟩
  let I := Ideal.span {d}
  let q := Ideal.Quotient.mk I
  have he : q d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  apply hp (R ⧸ I)
  rw [map_zero,TensorProduct.mk_apply]
  change (1:A) ⊗ₜ[R] algebraMap R (R ⧸ I) x = _
  rw [Algebra.algebraMap_eq_smul_one,← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]
  change f x ⊗ₜ[R] (1 : R ⧸ I) = _
  rw [ha]
  change (d • a) ⊗ₜ[R] (1 : R ⧸ I) = _
  rw [TensorProduct.smul_tmul,Algebra.smul_def,show algebraMap R (R ⧸ I) d = 0 from he,
    zero_mul,TensorProduct.tmul_zero]

theorem normal_ground [IsDomain A] [IsDomain (L ⊗[K] A)] [IsIntegrallyClosed (L ⊗[K] A)] :
    IsIntegrallyClosed A :=
  normal_of_faithful (f := (up (K := K) (A := A) L).toRingHom) (faithful_extension L A)

namespace Action

variable {M : Action N A} {f : R →ₐ[K] A}

theorem quotient_of_faithful (hf : OrbitOpen.FaithfullyFlat f.toRingHom)
    (ho : M.Over f) (ht : M.Fibers f) : M.Quotient f := by
  let := f.toAlgebra
  let : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have hp : OrbitOpen.Pure R A := hf.pure
  refine ⟨OrbitOpen.Pure.injective hp,fun a => ⟨fun h => ?_,?_⟩⟩
  · apply hp.equalizer
    let l : A →ₐ[K] A ⊗[R] A :=
      (includeLeft (R := R) (S := R) (A := A) (B := A)).restrictScalars K
    let r : A →ₐ[K] A ⊗[R] A :=
      (includeRight (R := R) (A := A) (B := A)).restrictScalars K
    have he (c : R) : r (f c) = l (f c) :=
      ((includeRight : A →ₐ[R] A ⊗[R] A).commutes c).trans
        ((includeLeft : A →ₐ[R] A ⊗[R] A).commutes c).symm
    obtain ⟨z,hz⟩ := ht _ r l he
    change l a = r a
    rw [← hz,h _ z r,show (1 : Characters N).val.val = 1 from rfl,map_one,one_mul]
  rintro ⟨c,rfl⟩ T _ _ z g
  change _ = z.eval 1 * _
  rw [ho T z g,map_one,one_mul]

variable [IsAlgClosed L] [Algebra.FiniteType K R] [IsDomain (L ⊗[K] A)]
    [IsDomain (L ⊗[K] R)]

theorem extension_fppf (hi : Function.Injective f) (hn : f.toRingHom.Finite)
    (ho : M.Over f) (ht : M.Fibers f) (hf : M.Free)
    (hs : ∀ y : R →ₐ[K] L, ∃ x : A →ₐ[K] L, x.comp f = y) :
    Fppf (extensionMap L f).toRingHom := by
  apply ManuscriptLate.LocusDescent.fppf (extensionMap L f) (extension_finite L hn)
    (extension_inj L hi)
  intro y z
  obtain ⟨_,hx⟩ := hs (Scalar.restrict L y)
  obtain ⟨_,hu⟩ := hs (Scalar.restrict L z)
  obtain ⟨e⟩ := fiber_iso ho ht hf hx
  obtain ⟨e'⟩ := fiber_iso ho ht hf hu
  exact e.toLinearEquiv.finrank_eq.trans e'.toLinearEquiv.finrank_eq.symm

theorem fppf (hi : Function.Injective f) (hn : f.toRingHom.Finite)
    (ho : M.Over f) (ht : M.Fibers f) (hf : M.Free)
    (hs : ∀ y : R →ₐ[K] L, ∃ x : A →ₐ[K] L, x.comp f = y) :
    Fppf f.toRingHom := by
  let := Algebra.FiniteType.isNoetherianRing K R
  exact ⟨faithful_of_extensionMap L f (extension_fppf hi hn ho ht hf hs).ff,
    RingHom.FinitePresentation.of_finiteType.mp hn.finiteType⟩

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
