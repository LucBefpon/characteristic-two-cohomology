import PhaseTwo.ManuscriptChowModel

/-!
# Restriction of the finite fiber to the affine open
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Polynomial
variable [Algebra F A] [Algebra F[X] A] [IsScalarTower F F[X] A]
    {a b : F} {s : Fin 4 → A} {j : A} {D : Subalgebra F[X] A}

abbrev point (D : Subalgebra F[X] A) (c : F) :=
  (Ideal.Quotient.mkₐ F (over A c)).comp (D.val.restrictScalars F)

def restrictFiber (D : Subalgebra F[X] A) (c : F) : Fiber D c →ₐ[F] Fiber A c :=
  Ideal.Quotient.liftₐ (over D c) (point D c) (by
    have ht : over D c ≤ RingHom.ker (point D c) := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (show algebraMap F[X] A (X - C c) ∈ over A c from Ideal.subset_span (Set.mem_singleton _))
    exact fun _ hx => ht hx)

theorem restrictFiber_apply (c : F) (x : D) :
    restrictFiber D c (Ideal.Quotient.mk (over D c) x) =
      Ideal.Quotient.mk (over A c) x.val := rfl

theorem finite_cancel [Algebra F B] {T : Type} [CommRing T] [Algebra F T] [Module.Finite F B]
    (f : B →ₐ[F] T) (u : B) (hu : IsUnit (f u)) (y : T) (h : f u * y ∈ f.range) :
    y ∈ f.range := by
  let W := f.range
  let := Module.Finite.of_surjective (f.rangeRestrict.toLinearMap) f.rangeRestrict_surjective
  let z : W := f.rangeRestrict u
  have hi : Function.Injective (LinearMap.mulLeft F z) := by
    intro a b he
    apply Subtype.ext
    exact hu.mul_left_cancel (show f u * a.val = f u * b.val from congrArg Subtype.val he)
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hi (⟨_,h⟩ : W)
  have he : f u * w.val = f u * y := congrArg Subtype.val hw
  exact (hu.mul_left_cancel he) ▸ w.property

theorem Model.surjective (m : Model s j D) (hg : ∀ x, x ∈ Algebra.adjoin F[X] (Set.range s))
    (c : F) (hc : c = 0 ∨ c = 1) [Module.Finite F (Fiber D c)] :
    Function.Surjective (restrictFiber D c) := by
  let f := restrictFiber D c
  let q := Ideal.Quotient.mk (over A c)
  let u := Ideal.Quotient.mk (over D c) (⟨j,m.one⟩ : D)
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨n,hn⟩ := m.clear hg x
  refine finite_cancel f (u^n) (by rw [map_pow]; exact (m.unit c hc).pow _) (q x) ?_
  refine ⟨Ideal.Quotient.mk (over D c) (⟨_,hn⟩ : D),?_⟩
  rw [map_pow]
  change q (j^n*x) = (q j)^n * q x
  rw [map_mul,map_pow]

theorem Model.kernel (m : Model s j D) (hg : ∀ x, x ∈ Algebra.adjoin F[X] (Set.range s))
    (c : F) {x : D} (hx : restrictFiber D c (Ideal.Quotient.mk (over D c) x) = 0) :
    ∃ n : ℕ, (⟨j,m.one⟩ : D)^n * x ∈ over D c := by
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk (over A c) x.val = 0 from hx))
  obtain ⟨n,hn⟩ := m.clear hg y
  refine ⟨n,Ideal.mem_span_singleton.mpr ⟨⟨_,hn⟩,?_⟩⟩
  apply Subtype.ext
  change j^n * x.val = algebraMap F[X] A (X - C c) * (j^n*y)
  rw [hy,mul_left_comm]

end
end PhaseTwo.ManuscriptChow
