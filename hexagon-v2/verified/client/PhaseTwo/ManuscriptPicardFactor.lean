import PhaseTwo.ManuscriptPicardGauss
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A polynomial family of rank-one pairings

One entry equal to one on the zero section suffices. We first use
principality of the column ideal over the fraction field and then
descend the two factors separately.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

variable {ι κ : Type} {i₀ : ι} {j₀ : κ}

open Submodule.IsPrincipal

theorem field_column (B : ι → κ → L[X]) (hp : (B i₀ j₀).eval 0 = 1)
    (h : ∀ i j, B i j₀ * B i₀ j = B i₀ j₀ * B i j) :
    ∃ d g : L[X], d.eval 0 = 1 ∧ g.eval 0 = 1 ∧ B i₀ j₀ = d*g ∧
      (∀ i, d ∣ B i j₀) ∧ ∀ j, g ∣ B i₀ j := by
  let I := Ideal.span (Set.range (fun i => B i j₀))
  let a := generator I
  have hd (i) : a ∣ B i j₀ := (mem_iff_generator_dvd I).mp (Ideal.subset_span ⟨i,rfl⟩)
  have ha : a.eval 0 ≠ 0 := by
    obtain ⟨z,hz⟩ := hd i₀
    intro h0
    rw [hz,eval_mul,h0,zero_mul] at hp
    exact zero_ne_one hp
  let d := a * C (a.eval 0)⁻¹
  have h0 : d.eval 0 = 1 := by rw [show d = _ from rfl,eval_mul,eval_C,mul_inv_cancel₀ ha]
  have hd' (i) : d ∣ B i j₀ := by
    obtain ⟨z,hz⟩ := hd i
    refine ⟨C (a.eval 0) * z,?_⟩
    dsimp only [d]
    rw [mul_assoc,← mul_assoc (C _),← C_mul,inv_mul_cancel₀ ha,C_1,one_mul,hz]
  obtain ⟨g,hg⟩ := hd' i₀
  rw [hg,eval_mul,h0,one_mul] at hp
  refine ⟨d,g,h0,hp,hg,hd',?_⟩
  intro j
  have hdI : d ∈ I := I.mul_mem_right _ (generator_mem I)
  have hd0 : d ≠ 0 := by
    intro h0'
    rw [h0',eval_zero] at h0
    exact zero_ne_one h0
  suffices B i₀ j₀ ∣ d * B i₀ j by
    rw [hg] at this
    exact (mul_dvd_mul_iff_left hd0).mp this
  suffices ∀ z ∈ I, B i₀ j₀ ∣ z * B i₀ j from this d hdI
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact ⟨_,h i j⟩
  | zero => rw [zero_mul]; exact dvd_zero _
  | add x y _ _ hx hy => rw [add_mul]; exact dvd_add hx hy
  | smul c x _ hx => rw [smul_eq_mul,mul_assoc]; exact dvd_mul_of_dvd_right hx _

variable [IsDomain R] [IsIntegrallyClosed R]

theorem factor (B : ι → κ → R[X]) (hp : (B i₀ j₀).eval 0 = 1)
    (h : ∀ i j, B i j₀ * B i₀ j = B i₀ j₀ * B i j) :
    ∃ u : ι → R[X], ∃ v : κ → R[X], ∀ i j, B i j = u i * v j := by
  let f := algebraMap R (FractionRing R)
  have hn (i j) : (B i j₀).map f * (B i₀ j).map f = (B i₀ j₀).map f * (B i j).map f := by
    rw [← Polynomial.map_mul,← Polynomial.map_mul,h]
  obtain ⟨d,g,hd,hg,he,h₁,h₂⟩ := field_column (i₀ := i₀) (j₀ := j₀)
    (fun i j => (B i j).map f) (by rw [eval_zero_map,hp,map_one]) hn
  choose u hu using fun i => quotient_factor hp hd he (h₁ i)
  choose v hv using fun j => quotient_factor hp hg (he.trans (mul_comm _ _)) (h₂ j)
  refine ⟨u,v,fun i j => ?_⟩
  have h0 : (B i₀ j₀).map f ≠ 0 := by
    intro h0
    have hh := congrArg (eval 0) h0
    rw [eval_zero_map,hp,map_one,eval_zero] at hh
    exact one_ne_zero hh
  apply Polynomial.map_injective f (IsFractionRing.injective _ _)
  apply mul_left_cancel₀ h0
  rw [← hn i j,hu,hv,Polynomial.map_mul,he]
  ring

end PhaseTwo.ManuscriptPicard
