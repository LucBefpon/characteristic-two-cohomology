import CharTwo.SymbolPGLNatural
import CharTwo.SymbolPGLWeightTransfer

/-!
# Even cohomological degrees under the central isogeny

The actual restriction on self-Ext identifies the source with
each even component on the target and has zero image in odd degree.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup
attribute [local instance] finite_type
variable (K : Type) [Field K] [CharP K 2]

theorem pullExt_degree (q : ℕ) (z : (group K).FirstExt) :
    (projection K).pullExt z ∈ (S K).FirstExtq q ↔ z ∈ (group K).FirstExtq q := by
  have h := (SL2.cohomology_degree K q (value K z)).trans (degree K q z).symm
  exact Eq.mpr (congrArg (fun y : (S K).FirstExt =>
    y ∈ (S K).FirstExtq q ↔ z ∈ (group K).FirstExtq q) (pullExt K z)) h

theorem even_onto {n : ℕ} (hn : Even n) (y : (S K).FirstExt) (hy : y ∈ (S K).FirstExtq n) :
    ∃ z, (projection K).pullExt z = y := by
  obtain ⟨p,rfl⟩ := (SL2.cohomology K).surjective y
  exact (pullExt_range K p).mpr
    ((homogeneous_mem_iff K ((SL2.cohomology_degree K n p).mp hy)).mpr (Or.inl hn))

theorem degree_image {n : ℕ} (hn : Even n) :
    ((group K).FirstExtq n).map (projection K).pullExt.toLinearMap = (S K).FirstExtq n :=
  Transfer.image (projection K).pullExt _ _ (pullExt_degree K n) (even_onto K hn)

theorem degree_dimension {n : ℕ} (hn : Even n) :
    Module.finrank K ((group K).FirstExtq n) = Module.finrank K ((S K).FirstExtq n) :=
  Transfer.rank (projection K).pullExt _ _ (pullExt_injective K) (pullExt_degree K n) (even_onto K hn)

end
end CharTwo.PGL2
