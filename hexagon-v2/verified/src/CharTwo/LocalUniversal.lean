import CharTwo.LocalSpectrum
import CharTwo.Affine
import CharTwo.Finite
import Frontier.LiftSolution

/-!
# Universal homeomorphism for evaluation

The square containment persists after arbitrary base change. To
control the kernel, descend Frobenius through evaluation into the
reduction of the new base, and use the universal property of the
tensor product with its scalar action twisted by Frobenius.
-/

namespace CharTwo.Local
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def squareHom (h : (1 : R) + 1 = 0) : R →+* R where
  toFun x := x^2
  map_zero' := zero_pow (by decide)
  map_one' := one_pow 2
  map_add' x y := by
    have h₂ : x*y + x*y = 0 := by rw [← two_mul, ← one_add_one_eq_two, h, zero_mul]
    rw [pow_two, add_mul, mul_add, mul_add, mul_comm y x, add_assoc, ← add_assoc (x*y),
      h₂, zero_add, pow_two, pow_two]
  map_mul' x y := mul_pow _ _ _

theorem two_zero_ext (h : (1 : R) + 1 = 0) (A : Type) [CommRing A] [Algebra R A] :
    (1 : A) + 1 = 0 := by
  simpa only [map_add, map_one, map_zero] using congrArg (algebraMap R A) h

variable [Algebra R A] [Algebra R B]

abbrev baseInclusion (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : B →+* A ⊗[R] B :=
  (includeRight (R := R) (A := A) (B := B)).toRingHom

theorem base_squares (h : Squares (algebraMap R A)) (h₂ : (1 : R) + 1 = 0) :
    Squares (baseInclusion R A B) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    rw [map_add, ha, hb]
    exact (map_add (squareHom (two_zero_ext h₂ (A ⊗[R] B))) x y).symm
  | tmul a b =>
    obtain ⟨r,hr⟩ := h a
    refine ⟨r • (b*b),?_⟩
    change (1 : A) ⊗ₜ[R] _ = _
    rw [pow_two, tmul_mul_tmul, ← pow_two a, ← hr, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]

theorem lift_base {C : Type} [CommRing C] (g : A →+* C) (σ : B →+* C)
    (hc : ∀ r, g (algebraMap R A r) = σ (algebraMap R B r)) :
    ∃ l : A ⊗[R] B →+* C, ∀ y, l ((1 : A) ⊗ₜ[R] y) = σ y := by
  let := (σ.comp (algebraMap R B)).toAlgebra
  let f : A →ₐ[R] C := { __ := g, commutes' := hc }
  let b : B →ₐ[R] C := { __ := σ, commutes' := fun _ => rfl }
  let l := Algebra.TensorProduct.lift f b (fun _ _ => Commute.all _ _)
  exact ⟨l.toRingHom, fun y => (lift_tmul _ _ _ 1 y).trans (by rw [map_one, one_mul]; rfl)⟩

theorem base_kernel (h : Squares (algebraMap R A)) (h₂ : (1 : R) + 1 = 0)
    (hk : RingHom.ker (algebraMap R A) ≤ nilradical R) :
    RingHom.ker (baseInclusion R A B) ≤ nilradical B := by
  let C := B ⧸ nilradical B
  let π := Ideal.Quotient.mk (nilradical B)
  let φ := π.comp (algebraMap R B)
  have hφ (r : R) (hr : algebraMap R A r = 0) : φ r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr
      ((mem_nilradical.mp (hk hr)).map (algebraMap R B)))
  obtain ⟨g,hg⟩ := Frontier.Lift.descend (algebraMap R A) φ
    (squareHom (two_zero_ext h₂ A)) hφ h
  let σ := π.comp (squareHom (two_zero_ext h₂ B))
  have hc (r : R) : g (algebraMap R A r) = σ (algebraMap R B r) := by
    change _ = π (algebraMap R B r ^ 2)
    rw [← map_pow]
    exact hg _ _ (map_pow _ _ _)
  obtain ⟨l,hl⟩ := lift_base g σ hc
  intro y hy
  have he : (1 : A) ⊗ₜ[R] y = 0 := hy
  have hz := hl y
  rw [he, map_zero] at hz
  exact mem_nilradical.mpr (IsNilpotent.of_pow (m := 2) (mem_nilradical.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hz.symm)))

/-- Every affine base change induces a homeomorphism of spectra. -/
def UniversalHomeomorphism (f : R →+* A) : Prop :=
  let := f.toAlgebra
  ∀ (S : Type) [CommRing S] [Algebra R S],
    IsHomeomorph (PrimeSpectrum.comap (baseInclusion R A S))

omit [Algebra R A] in
theorem Squares.universal {f : R →+* A} (h : Squares f) (h₂ : (1 : R) + 1 = 0)
    (hk : RingHom.ker f ≤ nilradical R) : UniversalHomeomorphism f := by
  let := f.toAlgebra
  intro S _ _
  exact (base_squares (R := R) (A := A) (B := S) h h₂).homeomorphism (base_kernel h h₂ hk)

end
end CharTwo.Local

namespace CharTwo.Differential
noncomputable section
open Local
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    (D : Differential K A)

theorem eval_universal : UniversalHomeomorphism D.eval.toRingHom :=
  Squares.universal (f := D.eval.toRingHom) D.square_in_range (twice K _)
    (show RingHom.ker D.eval ≤ nilradical D.H from D.ker_eval.le)

theorem eval_dimension : ringKrullDim D.H = ringKrullDim D.Cone :=
  Squares.dim (f := D.eval.toRingHom) D.square_in_range D.ker_eval.le

end
end CharTwo.Differential
