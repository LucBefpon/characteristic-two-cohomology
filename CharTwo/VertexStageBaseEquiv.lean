import CharTwo.VertexStageBase

/-!
# Scalar extension commutes with these inverse limits

For finite-dimensional terms and a finite-dimensional direct limit,
identify an extended dual with functionals valued in the test algebra.
The result follows from the direct limit universal property. This
argument requires no finite presentation of the test algebra.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct
open scoped TensorProduct
set_option autoImplicit false
universe v
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {n : ℕ} {p : ℤ}
    (S : Type v) [CommRing S] [Algebra K S]

theorem extended_family (x : system S U n p) :
    ∃ f : LocalCohomology U n (-p) →ₗ[K] S,
      ∀ m, f.comp (inclusion U m n (-p)) = extend S (x.val m) := by
  refine (isColimit U n (-p) (fun m => extend S (x.val m)) ?_).exists
  intro m k b z
  rw [← extend_pull, x.property b]

variable [CharP K 2] [IsNoetherianRing R] [Module.Finite K (U.space 0)]
    (L : Internal U) (n : ℕ) (p : ℤ) [Module.Finite K (LocalCohomology U n (-p))]

include L in
theorem compare_surjective : Function.Surjective (compare S U n p) := by
  intro x
  obtain ⟨f,hf⟩ := extended_family S x
  obtain ⟨t,rfl⟩ := (extend_bijective (K := K) (M := LocalCohomology U n (-p)) S).2 f
  refine ⟨LinearEquiv.baseChange K S _ _ (dualEquiv U n p) t,Subtype.ext (funext fun m => ?_)⟩
  rw [compare_dual]
  let := piece_finite L m n (-p)
  apply (extend_bijective (K := K) (M := Piece U m n (-p)) S).1
  apply LinearMap.ext
  intro z
  rw [extend_pull,←hf,LinearMap.comp_apply]

def baseEquiv : S ⊗[K] LimitDual U n p ≃ₗ[S] system S U n p :=
  LinearEquiv.ofBijective (compare S U n p)
    ⟨compare_injective S U n p,compare_surjective S L n p⟩

theorem baseEquiv_apply (x : S ⊗[K] LimitDual U n p) (m : ℕ) :
    (baseEquiv S L n p x).val m = (coordinate U m n p).baseChange S x := rfl

end
end CharTwo.Canonical.Stage
