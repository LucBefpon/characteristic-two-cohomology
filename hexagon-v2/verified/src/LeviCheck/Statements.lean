import LeviCheck.Restriction
import Rev59.Statements

/-!
# Levi clauses of Theorems A and B and Corollary 7.5

The geometric good filtration is used over the algebraic closure for
Theorem A. Its consequences descend, leaving neither a flag nor a
perfectness assumption on the ground field. Theorem B concerns the
inverse twists over the algebraically closed field.
-/
namespace LeviCheck
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.ExtensionA204.OrbitAndOrdinary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- Theorem A over the algebraically closed base, with the Levi
condition imposed on the given inclusion itself. -/
theorem theoremA_levi_surjective [IsAlgClosed K] (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) :
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
      (∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y) := by
  obtain ⟨⟨F⟩, hF⟩ := root_data_existence K L redL
  obtain ⟨d⟩ := hF F
  exact surjective_of_good redL redG ι hι d (leviGoodRestriction redL redG ι hι d)

/-- Theorem A and Corollary 7.5 over every field of characteristic two.
Both restrictions are onto, with filtration-preserving lifts of Tate classes. -/
theorem theoremA_levi_surjective_field (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) :
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
      (∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y) := by
  let E := AlgebraicClosure K
  obtain ⟨⟨F⟩, hF⟩ := root_data_existence E (L.extendField E) (redL.extendField E)
  obtain ⟨d⟩ := hF F
  exact Rev59.Overlay.theoremA_levi_surjective_field_of_good redL redG ι hι d
    (leviGoodRestriction (redL.extendField E) (redG.extendField E) (ι.scalarExtension E) hι d)

/-- Corollary 7.5, including uniqueness, equivariance, and grading of
the factor over the original field. -/
theorem theoremA_levi_factorization_field (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      f = ψ.comp ι.pullExt := by
  let E := AlgebraicClosure K
  obtain ⟨⟨F⟩, hF⟩ := root_data_existence E (L.extendField E) (redL.extendField E)
  obtain ⟨d⟩ := hF F
  exact Rev59.Overlay.theoremA_levi_factorization_field_of_good redL redG ι hι d
    (leviGoodRestriction (redL.extendField E) (redG.extendField E) (ι.scalarExtension E) hι d)
    f hf

/-- Theorem B. Both actual restriction kernels have exhaustive good
filtrations for the specified Levi flag. -/
theorem theoremB_levi_good_kernel [IsAlgClosed K] (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) {FL : L.Flag} (dL : FL.Data) :
    Nonempty (GoodFiltrationSub dL ((G.extUntwist redG.smooth).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullExt).toLinearMap)) ∧
    Nonempty (GoodFiltrationSub dL ((G.tateUntwist redG.smooth).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullT).toLinearMap)) :=
  Rev59.Overlay.theoremB_levi_good_kernel_of_good redL redG ι hι dL
    (leviGoodRestriction redL redG ι hι dL)

end
end LeviCheck
