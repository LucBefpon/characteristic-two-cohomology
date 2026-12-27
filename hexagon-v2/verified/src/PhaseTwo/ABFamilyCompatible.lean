import PhaseTwo.ABFamilyUniversal

/-! # Compatibility over a common parameter ring -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {S : Type} [CommRing S] [Algebra K S]
open Algebra.TensorProduct
variable {red : G.Reductive} {f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T}
open CharTwo.AstraSprint.Levi
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K B} {redL : L.Reductive} {k : S ⊗[K] L.FirstExt →ₐ[S] S ⊗[K] L.T}

/-- Compatibility on the base rings passes to every pair of equivariant
multiplicative splittings over the same parameter algebra. -/
theorem compatible (ι : L.Hom G) (hf : IsFamily red f) (hk : IsFamily redL k)
    (e : ∀ x, ι.pullT (splitting red x) = splitting redL (ι.pullExt x))
    (z : S ⊗[K] G.FirstExt) :
    Algebra.TensorProduct.map (AlgHom.id S S) ι.pullT (f z) =
      k (Algebra.TensorProduct.map (AlgHom.id S S) ι.pullExt z) := by
  have he : (Algebra.TensorProduct.map (AlgHom.id S S) ι.pullT).comp f =
      k.comp (Algebra.TensorProduct.map (AlgHom.id S S) ι.pullExt) := by
    apply Algebra.TensorProduct.ext'
    intro s x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf.tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, hk.tmul, e]
  exact DFunLike.congr_fun he z

theorem central (ι : L.Hom G) (hι : CentralIsogeny ι)
    (hf : IsFamily red f) (hk : IsFamily redL k) (z : S ⊗[K] G.FirstExt) :
    Algebra.TensorProduct.map (AlgHom.id S S) ι.pullT (f z) =
      k (Algebra.TensorProduct.map (AlgHom.id S S) ι.pullExt z) :=
  compatible ι hf hk (theoremA_central redL red ι hι) z

theorem levi (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (hf : IsFamily red f) (hk : IsFamily redL k) (z : S ⊗[K] G.FirstExt) :
    Algebra.TensorProduct.map (AlgHom.id S S) ι.pullT (f z) =
      k (Algebra.TensorProduct.map (AlgHom.id S S) ι.pullExt z) :=
  compatible ι hf hk (splitting_levi redL red ι hι) z

end
end PhaseTwo.ABFamily
