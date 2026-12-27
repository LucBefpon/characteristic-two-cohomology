import PhaseTwo.ManuscriptPicardLineDenominator

/-! # Clearing denominators for every translate of one function -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

open CharTwo.Vertex

theorem left (g x : G.Point K) (a : A) :
    x.eval (G.regularL g a) = (g⁻¹*x).eval a :=
  G.regular_left a g x

theorem Fixed.span {S : Subgroup (G.Point K)} (ha : Fixed S a) {b : A}
    (hb : b ∈ orbitSpan G a) : Fixed S b := by
  intro x t ht
  induction hb using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g,rfl⟩ := hz
    rw [left,left,←mul_assoc,ha _ _ ht]
  | zero => rw [map_zero,map_zero]
  | add z w _ _ hz hw => rw [map_add,map_add,hz,hw]
  | smul c z _ hz => rw [map_smul,map_smul,hz]

theorem extend_denominator [Fact p.Prime] [CharP K p] [IsDomain A] {n : ℕ}
    {d : pol K V} {f : pol K V →ₐ[K] A[X]} {s : Finset A}
    (h : ∀ b ∈ s, d ∈ denominators f (C b ^ (p^n : ℕ))) (ha : a ∈ Submodule.span K (s : Set A)) :
    d ∈ denominators f (C a ^ (p^n : ℕ)) := by
  let := charP_of_injective_algebraMap (algebraMap K A[X]).injective p
  induction ha using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero =>
    rw [in_denominators,map_zero,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),zero_mul]
    exact f.range.zero_mem
  | add z w _ _ hz hw =>
    rw [in_denominators,map_add,add_pow_char_pow,add_mul]
    exact f.range.add_mem hz hw
  | smul c z _ hz =>
    rw [in_denominators,Algebra.smul_def,map_mul,mul_pow,mul_assoc,
      ← Polynomial.algebraMap_apply,←map_pow]
    exact f.range.mul_mem (f.range.algebraMap_mem _) hz

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]
    (h : Flag.RegularCoefficients ρ) (v : V)

theorem common (p : ℕ) [Fact p.Prime] [CharP K p] (hv : v ≠ 0)
    (ha : Fixed (Projective.line ρ v) a) :
    ∃ (n : ℕ) (d : pol K V), ray h v d ≠ 0 ∧ ∀ g : G.Point K,
      d ∈ denominators (ray h v) (C (G.regularL g a) ^ (p^n : ℕ)) := by
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp (orbit_finite G a)
  have hh (u : A[X]) (hu : u ∈ s.image C) :
      ∃ (n : ℕ) (d : pol K V), ray h v d ≠ 0 ∧ d ∈ denominators (ray h v) (u^(p^n : ℕ)) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    exact denominator h v p hv (ha.span (by rw [←hs]; exact Submodule.subset_span hz))
  obtain ⟨n,d,hd,hw⟩ := denominatorFamily p (s.image C) hh
  refine ⟨n,d,hd,fun g => extend_denominator (s := s)
    (fun b hb => hw _ (Finset.mem_image_of_mem _ hb)) ?_⟩
  rw [hs]
  exact Submodule.subset_span ⟨g,rfl⟩

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
