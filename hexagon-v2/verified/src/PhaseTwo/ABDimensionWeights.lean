import PhaseTwo.ABDimensionDegree

/-! # Decomposing finite submodules using the whole torus functor -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Symbol
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
    [Infinite K] (d : F.Data) (V : G.Representation M) (U : Submodule K M)


variable (h : Weights.Stable (Representation.onPoints V) U) (S : Finset F.P)

abbrev slice (a : F.P) := U ⊓ d.schemeWeight V a

include h in
theorem projection_mem (x : U) (a : F.P) :
    (d.split V).proj a x.val ∈ slice d V U a := by
  rw [slice,d.schemeWeight_eq]
  exact ⟨(d.split V).proj_mem (fun t _ => h t) x.property a,(d.split V).weight_proj _ _⟩

def projections : U →ₗ[K] (∀ a : S, slice d V U a.val) :=
  LinearMap.pi fun a => (((d.split V).proj a.val).comp U.subtype).codRestrict _
    (fun x => projection_mem d V U h x a.val)

theorem projections_injective (hS : ∀ a, a ∉ S → slice d V U a = ⊥) :
    Function.Injective (projections d V U h S) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change x.val = 0
  rw [← (d.split V).sum_proj x.val]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a ∈ S
  · exact congrArg Subtype.val (congrFun hx ⟨a,ha⟩)
  have hm := projection_mem d V U h x a
  rw [hS a ha] at hm
  exact hm

theorem projections_surjective : Function.Surjective (projections d V U h S) := by
  classical
  intro v
  refine ⟨⟨∑ a : S, (v a).val,U.sum_mem fun a _ => (v a).property.1⟩,?_⟩
  funext a
  apply Subtype.ext
  change (d.split V).proj a.val (∑ j : S, (v j).val) = (v a).val
  have hw (j : S) : (v j).val ∈ d.weight V j.val :=
    (d.schemeWeight_eq V _).symm ▸ (v j).property.2
  rw [map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · exact (d.split V).proj_same (hw a)
  exact fun j _ hj => (d.split V).proj_other (fun e => hj (Subtype.ext e.symm)) (hw j)

def weightsEquiv (hS : ∀ a, a ∉ S → slice d V U a = ⊥) :
    U ≃ₗ[K] (∀ a : S, slice d V U a.val) :=
  LinearEquiv.ofBijective (projections d V U h S)
    ⟨projections_injective d V U h S hS,projections_surjective d V U h S⟩

include h in
theorem finrank_weights [Module.Finite K U] (hS : ∀ a, a ∉ S → slice d V U a = ⊥) :
    Module.finrank K U = ∑ a ∈ S, Module.finrank K (slice d V U a) := by
  let (a : F.P) : Module.Finite K (slice d V U a) := Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : slice d V U a ≤ U)) (Submodule.inclusion_injective _)
  rw [(weightsEquiv d V U h S hS).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_attach S (fun a => Module.finrank K (slice d V U a))

end
end PhaseTwo.ABDimension
