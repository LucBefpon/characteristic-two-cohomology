import RealizationExistence
import CharTwo.SymbolRootDimension
import PhaseTwo.ManuscriptEarlyFormsRootAd

/-! # Checking the target Cartan by the expected tangent dimension

The characteristic-two RootRank argument uses restricted-Lie-algebra
projections. The ordinary adjoint expansion gives the requisite
projections over any infinite field.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice
open scoped Classical
set_option autoImplicit false

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
  {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

section
variable [Infinite L] [Algebra.FiniteType L B]

namespace Realization
variable (E) {a b : D.P} {v : H.lie}

theorem adjointSplit : E.weights.Split H.localAction := by
  intro v
  obtain ⟨S,x,hx,he⟩ := ad_expansion D.T v
  refine ⟨S,fun i => if i ∈ S then x i else 0,fun i => ?_,fun _ h => ite_eq_right h,?_⟩
  · dsimp only
    split
    · next hi => exact E.adEig.mpr (hx i hi).1
    exact Submodule.zero_mem _
  exact (Finset.sum_congr rfl fun _ hi => ite_eq_left hi).trans he

theorem zeroProjection (x : E.RootCoordinates) :
    (adjointSplit E).proj 0 (E.rootEmbedding x) = x.1.val := by
  let s := adjointSplit E
  rw [E.rootEmbedding_apply,map_add,s.proj_same (E.adEig.mpr (D.T.tangent_weight_zero x.1.property)),
    map_sum,Finset.sum_eq_zero,add_zero]
  intro i _
  rw [map_smul,s.proj_other (E.signedRoot_ne i).symm (E.adEig.mpr (E.signedVector_weight i)),
    smul_zero]

theorem rootProjection (x : E.RootCoordinates) (i : E.signedRoots) :
    (adjointSplit E).proj i.val (E.rootEmbedding x) = x.2 i • E.signedVector i := by
  let s := adjointSplit E
  rw [E.rootEmbedding_apply,map_add,s.proj_other (E.signedRoot_ne i)
    (E.adEig.mpr (D.T.tangent_weight_zero x.1.property)),zero_add,map_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul,s.proj_same (E.adEig.mpr (E.signedVector_weight i))]
  intro j _ hj
  rw [map_smul,s.proj_other (show i.val ≠ j.val from fun he => hj (Subtype.ext he.symm))
    (E.adEig.mpr (E.signedVector_weight j)),smul_zero]

theorem injectiveCoordinates : Function.Injective E.rootEmbedding := by
  intro x y h
  apply Prod.ext
  · apply Subtype.ext
    rw [← zeroProjection E,← zeroProjection E,h]
  funext i
  apply smul_left_injective L (E.signedVector_ne i)
  change x.2 i • E.signedVector i = y.2 i • E.signedVector i
  rw [← rootProjection E,← rootProjection E,h]

theorem coordinateRank : Module.finrank L E.RootCoordinates = D.rank + E.signedRoots.card := by
  let := finiteLie H
  rw [Module.finrank_prod,D.T.lie_rank,Module.finrank_pi,Fintype.card_coe]

theorem ontoOfRank (h : E.RootRank) : Function.Surjective E.rootEmbedding := by
  let := finiteLie H
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp (injectiveCoordinates E)
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (injectiveCoordinates E))
    (by rw [coordinateRank];exact h)

end Realization

open Realization

theorem cartanOfRank (h : E.RootRank) : Cartan E := by
  let s := adjointSplit E
  constructor
  · intro x hx
    obtain ⟨u,rfl⟩ := ontoOfRank E h x
    rw [← s.proj_same (E.adEig.mpr hx),zeroProjection]
    exact u.1.property
  intro a ha v hv hw
  obtain ⟨u,rfl⟩ := ontoOfRank E h v
  apply (E.mem_signedRoots a).mp
  by_contra hn
  apply hv
  rw [← s.proj_same (E.adEig.mpr hw),E.rootEmbedding_apply,map_add,
    s.proj_other ha (E.adEig.mpr (D.T.tangent_weight_zero u.1.property)),zero_add,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,s.proj_other (show a ≠ i.val from fun he => hn (he.symm ▸ i.property))
    (E.adEig.mpr (E.signedVector_weight i)),smul_zero]

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

theorem exists_corollary11_1_of_rank (red : G.Reductive) (e : Match d E)
    (h : Module.finrank L H.lie ≤ D.rank + E.signedRoots.card) (i : d.Λ) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module L M) (_ : Module.Finite L M)
      (V : H.Representation M) (v : M) (Q : M →ₗ[L] Module.Dual L M),
      Highest E V (e.wt i.val) v ∧ SimpleAction V.onPoints ∧ Form V Q ∧
      (Even (d.degree i.val) → ∀ x y, Q x y = Q y x) ∧
      (Odd (d.degree i.val) → ∀ x, Q x x = 0) :=
  exists_corollary11_1 red e (cartanOfRank h) i

#print axioms cartanOfRank
#print axioms exists_corollary11_1_of_rank

end PhaseTwo.Manuscript.Forms
