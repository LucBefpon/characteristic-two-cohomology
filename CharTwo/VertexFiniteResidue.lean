import CharTwo.VertexArtinian
import CharTwo.VertexByParameters
import CharTwo.VertexRadical
import CharTwo.Finite
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Finiteness of the parameter quotient on the puncture

A finite section algebra modulo an ideal containing a power of each
coordinate square is finite-dimensional over the ground field. The proof
passes through the radical of the augmentation ideal in cohomology. It
uses neither reducedness of the sections nor restriction injectivity.
-/

noncomputable section
namespace CharTwo.Vertex

open Cover Regular MvPolynomial

set_option autoImplicit false

theorem finite_of_integral_image {K A R : Type} [Field K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] [Algebra A R] [IsScalarTower K A R]
    [Algebra.FiniteType K A] [Module.Finite A R]
    (hi : ∀ a : A, IsIntegral K (algebraMap A R a)) : Module.Finite K R := by
  let f := IsScalarTower.toAlgHom K A R
  let : Algebra.FiniteType K f.range :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : Algebra.IsIntegral K f.range := f.range.isIntegral_iff.mpr (by
    rintro _ ⟨a,rfl⟩
    exact hi a)
  let : Module.Finite K f.range := Algebra.IsIntegral.finite
  let := f.rangeRestrict.toRingHom.toAlgebra
  let : IsScalarTower A f.range R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite f.range R := Module.Finite.of_restrictScalars_finite A f.range R
  exact Module.Finite.trans f.range R

theorem finite_of_integral_quotient_image {K A R : Type} [Field K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] [Algebra A R] [IsScalarTower K A R]
    [Algebra.FiniteType K A] [Module.Finite A R] (I : Ideal R)
    (hi : ∀ a : A, IsIntegral K (Ideal.Quotient.mk I (algebraMap A R a))) :
    Module.Finite K (R ⧸ I) :=
  finite_of_integral_image (K := K) (A := A) (R := R ⧸ I) hi

variable {ι K : Type} [Field K] [CharP K 2] [DecidableEq ι]
    {D : Differential K (Poly ι K)}

omit [DecidableEq ι] in
theorem square_radical_augmentation {R : Type} [CommRing R] (h : Quadratic D)
    [Algebra K R] (f : D.H →ₐ[K] R)
    (hs : ∀ i, IsNilpotent (f (squareClass D i))) (a : D.H) :
    IsIntegral K (f a) := by
  let I : Ideal D.H := RingHom.ker f
  have hle : squareIdeal D ≤ Ideal.radical (R := D.H) I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn⟩ := hs i
    exact ⟨n,RingHom.mem_ker.mpr (by rw [map_pow,hn])⟩
  have ha : a - algebraMap K D.H (augmentation h a) ∈ RingHom.ker (augmentation h) := by
    rw [RingHom.mem_ker,map_sub,AlgHom.commutes]
    exact sub_self _
  obtain ⟨n,hn⟩ := hle (square_mem h ha)
  rw [RingHom.mem_ker,map_pow,map_pow,map_sub,AlgHom.commutes] at hn
  have hi : IsIntegral K (f a - algebraMap K R (augmentation h a)) := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    apply IsIntegral.of_pow (Nat.succ_pos n)
    rw [pow_succ,hn,zero_mul]
    exact isIntegral_zero
  simpa only [sub_add_cancel] using hi.add (isIntegral_algebraMap (x := augmentation h a))

variable [Fintype ι]

set_option maxHeartbeats 800000 in
theorem finite_residue_of_radical (h : Quadratic D) [Module.Finite D.H ↥(Puncture D)]
    {I : Ideal ↥(Puncture D)} (hs : ∀ i, images (squareClass D) i ∈ I.radical) :
    Module.Finite K (↥(Puncture D) ⧸ I) := by
  let := D.cohomology_finiteType
  refine finite_of_integral_quotient_image (K := K) (A := D.H) (R := ↥(Puncture D)) I ?_
  let f := (Ideal.Quotient.mkₐ K I).comp (IsScalarTower.toAlgHom K D.H ↥(Puncture D))
  refine square_radical_augmentation (R := ↥(Puncture D) ⧸ I) h f ?_
  intro i
  obtain ⟨n,hn⟩ := hs i
  refine ⟨n,?_⟩
  change (Ideal.Quotient.mk I (images (squareClass D) i)) ^ n = 0
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hn

theorem finite_residue_of_bound (h : Quadratic D) [Module.Finite D.H ↥(Puncture D)]
    {I : Ideal ↥(Puncture D)} {n : ℕ} (ht : VanishAbove I (SectionHom D) n) :
    Module.Finite K (↥(Puncture D) ⧸ I) := by
  apply finite_residue_of_radical h
  intro i
  exact ⟨n+1,ht (by omega) (((sectionDegreeRules D).coord i).pow (n+1))⟩

/-- The grading as a family of finite decompositions with multiplication. -/
def sectionGrading (h : Quadratic D) (hn : NoNegative D) :
    Grading (algebraMap K ↥(Puncture D)) (SectionHom D) where
  proj := sectionProj h
  homogeneous := sectionPart_hom h
  on_pure := by
    intro q x hx p
    by_cases he : p = q
    · rw [he,ite_eq_left rfl,hx.proj_self h]
    rw [ite_eq_right he,hx.proj_other h he]
  decompose := sections_sum h
  multiply := fun hx hy => hx.mul hy
  scalar := by
    intro c
    rw [IsScalarTower.algebraMap_apply K D.H ↥(Puncture D),← D.cls.commutes c]
    apply SectionHom.global
    change Hom _ (algebraMap K (Poly ι K) c)
    rw [← C_eq_algebraMap]
    exact hom_nat.mpr (isHomogeneous_C ι c)
  positive := fun {q x} hq hx => hn q hq x hx

end CharTwo.Vertex
