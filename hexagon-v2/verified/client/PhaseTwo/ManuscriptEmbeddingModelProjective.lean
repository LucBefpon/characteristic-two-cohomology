import PhaseTwo.ManuscriptEmbeddingModelLinear
import PhaseTwo.ManuscriptEmbeddingModelAll

/-!
# Ambient projective coordinates suffice for normality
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

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {T : Subalgebra K E} {u : M →ₗ[K] T} {v : M}

def ProjectiveChart (X : G.AlgebraAction R) (T : Subalgebra K E) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M) (_ : Module.Finite K M)
    (B : G.Representation M) (u : M →ₗ[K] T) (v : M), u v = 1 ∧
      Algebra.adjoin K (Set.range u) = ⊤ ∧ Ratios X B u v

theorem from_ratios {B : G.Representation M} {V : G.AlgebraAction W}
    (hV : ∀ g m, V.act g (U.linear m) = U.linear (B.onPoints g m))
    (hv : u v = 1) (h : Ratios X B u v) :
    ∃ tr : Trivialization X V T, ∀ w i, tr.f i w = (homogeneous U u w).coeff i := by
  refine ⟨⟨dehom (homogeneous U u),U.linear v,?_,?_⟩,fun _ _ => rfl⟩
  · rw [dehom_apply,homogeneous_unit U u hv,Polynomial.coeff_X_one]
  · intro g w i
    have hf : dehom (homogeneous U u) 1 (V.act g (U.linear v)) = u (B.onPoints g v) := by
      rw [hV,dehom_apply,homogeneous_linear,← pow_one (Polynomial.X : Polynomial T),
        Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
    rw [hf]
    exact transformation_coeff U hV h g w i

theorem ProjectiveChart.ambient (sep : G.separating) (h : ProjectiveChart X T) :
    Ambient X T := by
  obtain ⟨M,_,_,_,B,u,v,hv,hg,hr⟩ := h
  let U := freeModel (Module.finBasis K M)
  obtain ⟨V,hV⟩ := freeAction U B sep
  obtain ⟨tr,htr⟩ := from_ratios U hV hv hr
  exact ⟨_,_,_,inferInstance,V,tr,homogeneous U u,htr,homogeneous_surjective U u hv hg⟩

end
end PhaseTwo.ManuscriptEmbedding.Model
