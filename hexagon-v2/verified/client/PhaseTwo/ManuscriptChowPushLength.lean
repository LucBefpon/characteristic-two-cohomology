import PhaseTwo.ManuscriptChowLeading

/-!
# Generic lengths after presenting a closed fiber in the ambient affine scheme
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

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

open scoped ENat

theorem length_surj (q : R →+* A) (I : Ideal R) (hq : Function.Surjective q)
    (he : ∀ x, q x = 0 ↔ x ∈ I) : Module.length R (R ⧸ I) = Module.length A A := by
  let := q.toAlgebra
  let f : R →ₐ[R] A := Algebra.ofId R A
  have hf : Function.Surjective f := hq
  have hk : RingHom.ker f = I := Ideal.ext (fun x => he x)
  rw [← hk]
  exact (Ideal.quotientKerAlgEquivOfSurjective hf).toLinearEquiv.length_eq.trans
    (Module.length_eq_of_surjective (M := A) (show Function.Surjective (algebraMap R A) from hq))

theorem transfer_mass (r : R →+* A) (J : Ideal A)
    (hr : ∀ y, ∃ x, y - r x ∈ J) (S : Submonoid R) :
    mass S (J.comap r) = mass (S.map r) J := by
  let T := S.map r
  let L := Localization T
  let M := Localization S
  let I := J.map (algebraMap A L)
  let q := Ideal.Quotient.mk I
  have hs : S ≤ T.comap r := fun x hx => show r x ∈ S.map r from ⟨x,hx,rfl⟩
  let i : M →+* L := IsLocalization.map L r hs
  have hq : Function.Surjective (q.comp i) := by
    intro z
    obtain ⟨y,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) z
    obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq T y
    obtain ⟨x,hx⟩ := hr a
    obtain ⟨u,hu,hb⟩ := b.property
    let s : S := ⟨u,hu⟩
    refine ⟨IsLocalization.mk' M x s,?_⟩
    rw [RingHom.comp_apply]
    change q (IsLocalization.map L r hs (IsLocalization.mk' M x s)) = _
    rw [IsLocalization.map_mk',show (⟨r s.val,hs s.property⟩ : T) = b from Subtype.ext hb]
    have ha : q (algebraMap A L a) = q (algebraMap A L (r x)) := by
      rw [← sub_eq_zero,← map_sub,← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    rw [IsLocalization.mk'_eq_mul_mk'_one,IsLocalization.mk'_eq_mul_mk'_one a b,
      map_mul,map_mul,ha]
  have he (x : M) : (q.comp i) x = 0 ↔ x ∈ (J.comap r).map (algebraMap R M) := by
    obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq S x
    change Ideal.Quotient.mk I (IsLocalization.map L r hs (IsLocalization.mk' M a b)) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,IsLocalization.map_mk']
    unfold I
    rw [IsLocalization.mk'_mem_map_algebraMap_iff,IsLocalization.mk'_mem_map_algebraMap_iff]
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,h⟩
      exact ⟨u,hu,by rw [Ideal.mem_comap,map_mul];exact h⟩
    rintro ⟨u,hu,h⟩
    rw [Ideal.mem_comap,map_mul] at h
    exact ⟨r u,hs hu,h⟩
  exact (length_surj _ _ hq he).trans (length_surj q I Ideal.Quotient.mk_surjective
    (fun _ => Ideal.Quotient.eq_zero_iff_mem)).symm

end
end PhaseTwo.ManuscriptChow
