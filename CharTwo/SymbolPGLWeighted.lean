import CharTwo.SymbolPGLRestriction
import CharTwo.SymbolPGLIndex
import CharTwo.SymbolPGLDerivedTransport

/-!
# The weight spaces for the two isogeny types

The pullback in even degree identifies weight spaces for the inverse
scalar twists in Theorem B. These are the scheme weight subspaces, tested
over arbitrary commutative algebras.
-/
namespace CharTwo.PGL2.Matched
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice
attribute [local instance] finite_type
variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  {F : (S K).Flag} {J : (group K).Flag} (h : Matched K F J) (b : F.Data) (d : J.Data)

include h
omit [IsAlgClosed K] in
theorem parameter_preimage (v : TorusPoints K J.rank) :
    ∃ u, J.T.τ v = (projection K).point (F.T.τ u) := by
  have hmem : J.T.τ v ∈ F.T.τ.range.map (projection K).point := by
    rw [←h.torus];exact ⟨v,rfl⟩
  obtain ⟨_,⟨u,rfl⟩,ht⟩ := hmem
  exact ⟨u,ht.symm⟩

theorem weight_degree (n : ℕ) (x : J.P) (z : Untwist K (group K).FirstExt) :
    Transfer.twist (projection K).pullExt z ∈
        b.extWeightSpace (SL2.reductive K) n (weightMap b d x) ↔
    z ∈ d.extWeightSpace (reductive K) n x :=
  Transfer.derived_iff (projection K) (SL2.reductive K) (reductive K) (pullExt_injective K)
    b d (weightMap b d x) x h.image_parameter h.parameter_preimage (h.character_pull b d x)
    n (pullExt_degree K n) z

theorem weight_multiplicity (n : ℕ) (x : J.P) :
    Module.finrank K (d.extWeightSpace (reductive K) (2*n) x) =
      Module.finrank K (b.extWeightSpace (SL2.reductive K) (2*n) (weightMap b d x)) :=
  Transfer.derived (projection K) (SL2.reductive K) (reductive K) (pullExt_injective K)
    b d (weightMap b d x) x h.image_parameter h.parameter_preimage (h.character_pull b d x)
    (2*n) (pullExt_degree K (2*n)) (even_onto K (even_two_mul n))

end
end CharTwo.PGL2.Matched
