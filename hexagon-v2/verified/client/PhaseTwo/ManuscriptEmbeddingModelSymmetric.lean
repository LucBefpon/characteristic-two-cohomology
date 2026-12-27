import CharTwo.VertexSymmetricUniversal
import PhaseTwo.ManuscriptEmbeddingModelSection

/-!
# The rational action on the polynomial ring of a linear system
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {W M : Type} [CommRing W] [Algebra K W] [AddCommGroup M] [Module K M]
    (U : SymmetricModel K M W) (B : G.Representation M)

def freeModel {ι : Type} (b : Module.Basis ι K M) :
    SymmetricModel K M (MvPolynomial ι K) where
  linear := b.constr K MvPolynomial.X
  universal S _ _ u := by
    refine ⟨MvPolynomial.aeval (fun i => u (b i)), ?_, ?_⟩
    · apply b.ext
      intro i
      rw [LinearMap.comp_apply,Module.Basis.constr_basis,AlgHom.toLinearMap_apply,
        MvPolynomial.aeval_X]
    · intro f h
      apply MvPolynomial.algHom_ext
      intro i
      have hl := LinearMap.congr_fun h (b i)
      rw [LinearMap.comp_apply,Module.Basis.constr_basis,AlgHom.toLinearMap_apply] at hl
      rw [hl,MvPolynomial.aeval_X]

def onFree : G.Point K →* (W →ₐ[K] W) where
  toFun g := U.lift (U.linear.comp (B.onPoints g))
  map_one' := by
    apply U.hom_ext
    intro m
    rw [SymmetricModel.lift_linear,LinearMap.comp_apply,map_one]
    rfl
  map_mul' g h := by
    apply U.hom_ext
    intro m
    change _ = U.lift _ (U.lift _ (U.linear m))
    rw [SymmetricModel.lift_linear,SymmetricModel.lift_linear,LinearMap.comp_apply,
      LinearMap.comp_apply,SymmetricModel.lift_linear,LinearMap.comp_apply,map_mul]
    rfl

theorem onFree_linear (g : G.Point K) (m : M) :
    onFree U B g (U.linear m) = U.linear (B.onPoints g m) :=
  U.lift_linear _ m

theorem freeAction (sep : G.separating) :
    ∃ V : G.AlgebraAction W, ∀ g m, V.act g (U.linear m) = U.linear (B.onPoints g m) := by
  let ρ := U.lift ((TensorProduct.map U.linear LinearMap.id).comp B.coact)
  have hr : Regular (onFree U B) := by
    intro w
    refine ⟨ρ w,fun g => ?_⟩
    have he : (specialize W g).comp ρ = onFree U B g := by
      apply U.hom_ext
      intro m
      rw [AlgHom.comp_apply,SymmetricModel.lift_linear,LinearMap.comp_apply,specialize_apply,
        Bar.FiniteGroup.slice_map,onFree_linear]
      rfl
    exact DFunLike.congr_fun he w
  obtain ⟨V,hV⟩ := of_regular sep _ hr
  exact ⟨V,fun g m => by rw [hV,onFree_linear]⟩

end
end PhaseTwo.ManuscriptEmbedding.Model
