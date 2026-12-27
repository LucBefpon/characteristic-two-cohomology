import PhaseTwo.ABDimensionRestriction
import PhaseTwo.ABDimensionUntwist

/-! # The restriction kernel and its geometric untwist -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 230000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]
open CharTwo.AstraSprint.Levi
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} (ι : L.Hom G)


def kernel_untwist (q : ℕ) : (ABDegree.restriction ι q).ker ≃+ ker ι q :=
  forget (G.FirstExtq q) (L.FirstExtq q) ι.pullExt (fun _ hx => ι.pullExt_degree hx)

theorem kernel_untwist_smul {q : ℕ} (c : K) (x : (ABDegree.restriction ι q).ker) :
    kernel_untwist ι q (c • x) = c^2 • kernel_untwist ι q x :=
  forget_smul (G.FirstExtq q) (L.FirstExtq q) ι.pullExt (fun _ hx => ι.pullExt_degree hx) c x

theorem finrank_untwisted [IsAlgClosed K] (q : ℕ) :
    Module.finrank K (ker ι q) = Module.finrank K (ABDegree.restriction ι q).ker :=
  forget_finrank (G.FirstExtq q) (L.FirstExtq q) ι.pullExt (fun _ hx => ι.pullExt_degree hx)

theorem geometric_ker (E : Type) [Field E] [Algebra K E] [CharP E 2] [IsAlgClosed E] (q : ℕ) :
    Module.finrank K (ker ι q) =
      Module.finrank E (ABDegree.restriction (ι.scalarExtension E) q).ker :=
  (finrank_ker ι E q).trans (finrank_untwisted (ι.scalarExtension E) q)

end
end PhaseTwo.ABDimension
