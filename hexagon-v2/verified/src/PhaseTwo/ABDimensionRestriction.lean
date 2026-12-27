import PhaseTwo.ABDimensionDegree
import PhaseTwo.ABDimensionKernel

/-! # The genuine kernel of restriction in every degree before any geometric extension -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]
open CharTwo.AstraSprint.Levi
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} (ι : L.Hom G)


def restriction (q : ℕ) : G.FirstExtq q →ₗ[K] L.FirstExtq q :=
  (ι.pullExt.toLinearMap.domRestrict (G.FirstExtq q)).codRestrict _
    (fun x => ι.pullExt_degree x.property)

theorem restriction_apply {q : ℕ} (x : G.FirstExtq q) :
    (restriction ι q x).val = ι.pullExt x.val := rfl

abbrev ker (q : ℕ) := (restriction ι q).ker

omit [CharP K 2] in
theorem finite_submodule {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (U : Submodule K M) : Module.Finite K U :=
  Module.Finite.of_injective U.subtype U.injective_subtype

theorem finite_ker (red : G.Reductive) (q : ℕ) : Module.Finite K (ker ι q) := by
  let := finite_degree red q
  exact finite_submodule (M := ↥(G.FirstExtq q)) (ker ι q)

theorem restriction_natural [CharP E 2] {q : ℕ} (c : E) (x : G.FirstExtq q) :
    restriction (ι.scalarExtension E) q (extend_degree G E q (c ⊗ₜ[K] x)) =
      extend_degree L E q (c ⊗ₜ[K] (restriction ι q x)) := by
  apply Subtype.ext
  let f := (ι.scalarExtension E).pullExt
  exact (congrArg f (extend_degree_tmul c x)).trans
    ((map_smul f c _).trans ((congrArg (c • ·) (ι.scalarExt_natural E x.val)).trans
      (extend_degree_tmul c (restriction ι q x)).symm))

/-- Scalar extension for the kernel needs neither a Levi assumption nor a smoothness hypothesis. -/
def extend_ker (E : Type) [Field E] [Algebra K E] [CharP E 2] (q : ℕ) :
    E ⊗[K] (ker ι q) ≃ₗ[E] ker (ι.scalarExtension E) q :=
  restrict_base (extend_degree G E q) (ker ι q) (ker (ι.scalarExtension E) q)
    (kernel_commutes (restriction ι q) (restriction (ι.scalarExtension E) q)
      (extend_degree G E q) (extend_degree L E q) (restriction_natural ι))

theorem extend_ker_tmul [CharP E 2] {q : ℕ} (c : E) (x : ker ι q) :
    (extend_ker ι E q (c ⊗ₜ[K] x)).val.val = c • G.scalarExt E x.val.val :=
  extend_degree_tmul c x.val

theorem finrank_ker (E : Type) [Field E] [Algebra K E] [CharP E 2] (q : ℕ) :
    Module.finrank K (ker ι q) = Module.finrank E (ker (ι.scalarExtension E) q) :=
  finrank_scalar (M := ↥(ker ι q)) (N := ↥(ker (ι.scalarExtension E) q)) (extend_ker ι E q)

end
end PhaseTwo.ABDimension
