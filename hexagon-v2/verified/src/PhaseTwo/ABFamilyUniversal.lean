import PhaseTwo.ABFamilyUnique
import PhaseTwo.ABFamilyPoints
import PhaseTwo.ABFamilySymbols

/-! # Test-algebra formulation and strictness of the universal splitting -/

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

/-- A test on every parameter and Tate point and an equality of symbols
on the full extended pieces characterize the isomorphism, among all algebra maps. -/
theorem characterize (red : G.Reductive) (f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T) :
    ((∀ (B : Type) [CommRing B] [Algebra K B]
        (r : S →ₐ[K] B) (p : G.T →ₐ[K] B) (g : G.Point B),
        value f r (G.tateAction.point p g) = G.extAction.point (value f r p) g) ∧
      ExactSymbols red f) ↔ f = (constant red S).toAlgHom := by
  rw [← test_iff, exact_iff, ← family_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.equivariant, h.lifts⟩⟩

theorem IsFamily.strict (h : IsFamily red f) (q : ℕ) (z : S ⊗[K] G.FirstExt) :
    f z ∈ order G S q ↔ z ∈ (extTail G q).baseChange S := by
  rw [family_iff.mp h, AlgEquiv.coe_toAlgHom, order, mem_iff, piece_iff]
  exact forall_congr' fun u => by rw [constant_slice, (splitting_spec red).mem_F_iff]

/-- Arbitrary reparametrization, including nilpotent thickenings and
non-flat maps of test rings. -/
theorem natural {U : Type} [CommRing U] [Algebra K U]
    {k : U ⊗[K] G.FirstExt →ₐ[U] U ⊗[K] G.T}
    (hf : IsFamily red f) (hk : IsFamily red k) (r : S →ₐ[K] U) (z : S ⊗[K] G.FirstExt) :
    Algebra.TensorProduct.map r (AlgHom.id K G.T) (f z) =
      k (Algebra.TensorProduct.map r (AlgHom.id K G.FirstExt) z) := by
  have he : (Algebra.TensorProduct.map r (AlgHom.id K G.T)).comp (f.restrictScalars K) =
      (k.restrictScalars K).comp (Algebra.TensorProduct.map r (AlgHom.id K G.FirstExt)) := by
    apply Algebra.TensorProduct.ext'
    intro s x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgHom.restrictScalars_apply, hf.tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, hk.tmul]
    rfl
  exact DFunLike.congr_fun he z

end
end PhaseTwo.ABFamily
