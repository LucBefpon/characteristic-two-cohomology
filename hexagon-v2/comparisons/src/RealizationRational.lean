import CharTwo.FiberDescent
import CharTwo.DegreeBasic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Perfect

/-! # Point separation gives rational generation in characteristic zero

Test the release's fiber equations against embeddings into the algebraic
closure of the function field. The purely inseparable ambiguity vanishes
in characteristic zero. No finite generation assumption on the smaller
algebra is needed.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B]
open Algebra.TensorProduct
open scoped TensorProduct
variable [IsAlgClosed L] [Algebra.FiniteType L B] {R : Subalgebra L B}
  (h : ∀ x y : B →ₐ[L] L, (∀ b ∈ R, x b = y b) → x = y)
include h

theorem separate_fields {C : Type} [Field C] (p q : B →+* C)
    (he : ∀ b ∈ R, p b = q b) : p = q := by
  let := (p.comp (algebraMap L B)).toAlgebra
  let f : B →ₐ[L] C := { p with commutes' := fun _ => rfl }
  let k : B →ₐ[L] C := { q with commutes' := fun c => (he _ (R.algebraMap_mem c)).symm }
  have hle : Fiber.relation R.val ≤ RingHom.ker (productMap f k) := by
    apply (Fiber.relation_le _ _).mpr
    apply AlgHom.ext
    intro b
    simp only [AlgHom.comp_apply,product_left,product_right]
    exact he b b.property
  apply RingHom.ext
  intro b
  have hc : Fiber.Constant R.val b := by
    intro x y hxy
    have e := h x y (fun z hz => DFunLike.congr_fun hxy (⟨z,hz⟩ : R))
    rw [e]
  obtain ⟨n,hn⟩ := Fiber.difference R.val b hc
  have eq : productMap f k ((includeLeft (S := L) b - includeRight b)^n) = 0 := hle hn
  rw [map_pow,map_sub,product_left,product_right] at eq
  exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp ⟨n,eq⟩)

variable [CharZero L] [IsDomain B]

theorem rational_generation (b : B) : ∃ d ∈ R, d ≠ 0 ∧ d*b ∈ R := by
  let F := FractionRing R
  let E' := FractionRing B
  let j : F →+* E' := Degree.fieldMap R.val.toRingHom Subtype.val_injective
  have hj (a : R) : j (algebraMap R F a) = algebraMap B E' a.val :=
    Degree.fieldMap_apply _ _ _
  let := j.toAlgebra
  let : CharZero R := ⟨fun _ _ he => Nat.cast_injective (R := L)
    ((algebraMap L R).injective (by rwa [map_natCast,map_natCast]))⟩
  let : Nonempty (E' →+* AlgebraicClosure E') := ⟨algebraMap _ _⟩
  let : IsPurelyInseparable F E' := by
    apply IsPurelyInseparable.of_injective_comp_algebraMap F E' (AlgebraicClosure E')
    intro p q hpq
    have hp (a : R) : p (algebraMap B E' a.val) = q (algebraMap B E' a.val) := by
      rw [← hj]
      exact DFunLike.congr_fun hpq (algebraMap R F a)
    have he := separate_fields h (p.comp (algebraMap B E')) (q.comp (algebraMap B E'))
      (fun x hx => hp ⟨x,hx⟩)
    exact IsFractionRing.ringHom_ext (A := B) fun x => DFunLike.congr_fun he x
  obtain ⟨n,z,hz⟩ := IsPurelyInseparable.pow_mem F 1 (algebraMap B E' b)
  rw [one_pow,pow_one] at hz
  obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective R z
  change j _ = algebraMap B E' b at hz
  rw [map_div₀,hj,hj] at hz
  have hd' : d.val ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hd (Subtype.ext h0)
  have he : d.val*b = a.val := by
    apply IsFractionRing.injective B E'
    rw [map_mul,mul_comm]
    exact ((div_eq_iff (show algebraMap B E' d.val ≠ 0 from
      (map_ne_zero_iff _ (IsFractionRing.injective B E')).mpr hd')).mp hz).symm
  exact ⟨d.val,d.property,hd',he.symm ▸ a.property⟩

#print axioms separate_fields
#print axioms rational_generation
end PhaseTwo.Manuscript.Forms.Comparison
