import PhaseTwo.ManuscriptSteinbergCoordinates
import CharTwo.SymbolRootDimension

/-!
# The signed-root embedding works in arbitrary characteristic
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [IsAlgClosed K] [Algebra.FiniteType K A]

def components (d : F.Data) (x : d.RootCoordinates) (b : F.P) : G.lie :=
  if h : b ∈ d.signedRoots then x.2 ⟨b,h⟩ • d.signedVector ⟨b,h⟩ else x.1.val

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem component_zero (d : F.Data) (x : d.RootCoordinates) : components d x 0 = x.1 := by
  have hn : 0 ∉ d.signedRoots := fun h => d.signedRoot_ne ⟨0,h⟩ rfl
  simp [components,hn]

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem column_expansion (d : F.Data) (x : d.RootCoordinates) (t : TorusPoints K F.rank) :
    ∑ i ∈ insert 0 d.signedRoots, (character i t : K) • components d x i =
      localAd (F.T.τ t) (d.rootEmbedding x) := by
  have hn : 0 ∉ d.signedRoots := fun h => d.signedRoot_ne ⟨0,h⟩ rfl
  have ht := F.T.tangent_weight_zero x.1.property t
  rw [Finset.sum_insert hn,component_zero,rootEmbedding_apply,map_add,ht,map_sum]
  congr 1
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [components,dite_eq_left i.property,map_smul,d.signedVector_weight i,smul_comm])

omit [Algebra.FiniteType K A] in
theorem columns_injective (d : F.Data) : Function.Injective d.rootEmbedding := by
  intro x y h
  have hc := coefficient_eq (K := K) (insert 0 d.signedRoots) (components d x) (components d y)
    (fun t => by rw [column_expansion,column_expansion,h])
  apply Prod.ext
  · apply Subtype.ext
    simpa only [component_zero] using hc 0 (Finset.mem_insert_self _ _)
  funext i
  apply smul_left_injective K (d.signedVector_ne i)
  simpa only [components,dite_eq_left i.property] using
    hc i.val (Finset.mem_insert_of_mem i.property)

theorem columns_rank (d : F.Data) :
    Module.finrank K d.RootCoordinates = F.rank + d.signedRoots.card := by
  let := finiteLie G
  rw [Module.finrank_prod,F.T.lie_rank,Module.finrank_pi,Fintype.card_coe]

theorem columns_lower (d : F.Data) : F.rank + d.signedRoots.card ≤ Module.finrank K G.lie := by
  let := finiteLie G
  rw [← columns_rank d]
  exact LinearMap.finrank_le_finrank_of_injective (columns_injective d)

def columnBasis (h : d.RootRank) : d.RootCoordinates ≃ₗ[K] G.lie := by
  let := finiteLie G
  have he : Module.finrank K d.RootCoordinates = Module.finrank K G.lie :=
    (columns_rank d).trans (le_antisymm (columns_lower d) h)
  exact LinearEquiv.ofBijective d.rootEmbedding
    ⟨columns_injective d,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
      (columns_injective d)⟩

end
end PhaseTwo.ManuscriptSpringer
