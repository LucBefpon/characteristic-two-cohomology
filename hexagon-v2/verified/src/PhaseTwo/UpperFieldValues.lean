import PhaseTwo.UpperFieldSection
import PhaseTwo.GroundFiltrationInduced

/-! # Every geometric induced section is obtained by extending scalars -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField GroundSection
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)
open GroundFiltration AddMonoidAlgebra

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
theorem original_part (p : L →ₗ[K] K) (x : L ⊗[K] A) :
    (Scalar.Extends.original K L A).part p x = slice p x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c a =>
    rw [slice_tmul,← Scalar.smul_one]
    exact (Scalar.Extends.original K L A).part_smul p c a

include hs red in
theorem section_base (μ : F.P) (f : d.nabla μ) {x : L ⊗[K] Relative.Twist K A}
    (hx : ∀ g, points G L x g = f.val g ^ 2) : x ∈ (induced d μ).baseChange L := by
  let J := G.frobeniusTwist
  let b := Scalar.Extends.original K L (Relative.Twist K A)
  have he := right_scalar (G := J) (L := L)
  have hu := (right_lower hs red d x).mpr (fun g u h => by
    rw [hx,hx,f.property.2.1 _ _ h])
  have ht := (right_torus hs red d x μ).mpr (fun g t h => by
    rw [hx,hx,f.property.2.2 _ _ h,mul_pow])
  have hw := (invariants_iff _ _ x).mp hu
  apply (ABFamily.piece_iff _ _).mpr
  intro p
  rw [← original_part,section_laws hs red d]
  exact ⟨(invariants_iff _ _ _).mpr
    (eigen_part b (HeightKernel.along_scalar b he (hs.lower red d).incl) (a := 1) hw p),
    eigen_part b (HeightKernel.along_scalar b he σ) ht p⟩

variable {red d hs}

theorem values_surjective (red : G.Reductive) (d : F.Data) (hs : Matches F σ)
    (μ : F.P) (f : d.nabla μ) :
    ∃ x : L ⊗[K] induced d μ, ∀ g, values d μ x g = f.val g ^ 2 := by
  obtain ⟨a,ha⟩ := f.property.1
  obtain ⟨x,hx⟩ := (frobTransport red L).toTarget a
  have hn (g) : points G L x g = f.val g ^ 2 := by
    rw [← ha]
    exact hx g
  obtain ⟨t,ht⟩ := section_base hs red d μ f hn
  refine ⟨t,fun g => ?_⟩
  rw [values,LinearMap.comp_apply,ht]
  exact hn g

end PhaseTwo.UpperField
