import PhaseTwo.RepIntermediate
import PhaseTwo.HeightRationalIso

/-! # Integral birational maps after extension of the base field -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}

def induced (i : B →ₐ[K] C) : U →ₐ[L] W :=
  hc.equiv.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id L L) i).comp
    hb.equiv.symm.toAlgHom)

theorem induced_apply (i : B →ₐ[K] C) (x : B) : induced hb hc i (f x) = g (i x) := by
  change hc.equiv (Algebra.TensorProduct.map (AlgHom.id L L) i (hb.equiv.symm (f x))) = _
  rw [← hb.equiv_one,hb.equiv.symm_apply_apply,Algebra.TensorProduct.map_tmul]
  exact hc.equiv_one _

include hb in
theorem part_ext {x : U} (h : ∀ u, hb.part u x = 0) : x = 0 := by
  obtain ⟨s,hs⟩ := hb.expand x
  rw [← hs]
  exact Finset.sum_eq_zero fun _ _ => by rw [h,map_zero,smul_zero]

include hb hc

theorem induced_injective (hi : Function.Injective i)
    (he : ∀ b, j (f b) = g (i b)) : Function.Injective j := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => part_ext hb fun u => ?_
  apply hi
  rw [← hb.part_natural hc i j he,hx,map_zero,map_zero]

omit hb in
theorem fractions [IsDomain B] (he : ∀ b, j (f b) = g (i b))
    (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a)
    (z : W) : ∃ (a : U) (b : B), b ≠ 0 ∧ z * j (f b) = j a := by
  obtain ⟨t,rfl⟩ := hc.equiv.surjective z
  induction t using TensorProduct.inductionOn with
  | tmul d x =>
    obtain ⟨a,b,hb',hx⟩ := hr x
    refine ⟨d • f a,b,hb',?_⟩
    rw [hc.equiv_tmul,map_smul,he,he,smul_mul_assoc,← map_mul,hx]
  | add x y hx hy =>
    obtain ⟨a,b,hb',hx⟩ := hx
    obtain ⟨c,d,hd,hy⟩ := hy
    refine ⟨a * f d + c * f b,b*d,mul_ne_zero hb' hd,?_⟩
    rw [map_add,map_mul,map_mul,add_mul,← mul_assoc,hx,mul_comm (j (f b)),
      ← mul_assoc,hy,map_add,map_mul,map_mul]

omit hb in
theorem cancel [IsDomain C] {z : W} {x : C} (hx : x ≠ 0) (h : z * g x = 0) : z = 0 := by
  refine part_ext hc fun u => ?_
  have hz := congrArg (hc.part u) h
  rw [hc.part_mul,map_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right hx

theorem target_domain [IsDomain B] [IsDomain C] [IsDomain U] (hi : Function.Injective i)
    (he : ∀ b, j (f b) = g (i b)) (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a) :
    IsDomain W := by
  have hj := induced_injective hb hc hi he
  let : Nontrivial W := Function.Injective.nontrivial hj
  let : NoZeroDivisors W := by
    constructor
    intro x y hxy
    obtain ⟨a,b,hb',hx⟩ := fractions hc he hr x
    obtain ⟨c,d,hd,hy⟩ := fractions hc he hr y
    have h : a * c = 0 := by
      apply hj
      rw [map_mul,← hx,← hy,mul_mul_mul_comm,hxy,zero_mul,map_zero]
    rw [he] at hx hy
    rcases mul_eq_zero.mp h with ha|hc'
    · rw [ha,map_zero] at hx
      exact Or.inl (cancel hc ((map_ne_zero_iff _ hi).mpr hb') hx)
    rw [hc',map_zero] at hy
    exact Or.inr (cancel hc ((map_ne_zero_iff _ hi).mpr hd) hy)
  exact NoZeroDivisors.to_isDomain W


omit hb in
theorem target_integral (he : ∀ b, j (f b) = g (i b))
    (hi : ∀ c : C, letI := i.toAlgebra; IsIntegral B c)
    (z : W) : letI := j.toAlgebra; IsIntegral U z := by
  let := i.toAlgebra
  let := j.toAlgebra
  obtain ⟨t,rfl⟩ := hc.equiv.surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add]
    exact IsIntegral.add hx hy
  | tmul d x =>
    rw [hc.equiv_tmul,Algebra.smul_def,← j.commutes]
    exact IsIntegral.mul (isIntegral_algebraMap (R := U) (x := algebraMap L U d))
      (IsIntegral.map_of_comp_eq f g (RingHom.ext he) (hi x))

end PhaseTwo.NormalField
