import PhaseTwo.ManuscriptPicardSectionRotate

/-!
# Coordinates and point separation for the product with the adjoint torus
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

open Algebra.TensorProduct

abbrev Stage (D : System d) := A ⊗[K] Source D

abbrev axesPair (D : System d) : Product K A (Source D) (Stage D) :=
  Product.tensor K A (Source D)

def inputs (D : System d) (y : G.Point K) (s : TorusPoints K F.rank) : Stage D →ₐ[K] K :=
  (axesPair D).join y.eval (SplitMap.eval K s)

theorem inputs_tmul (D : System d) (y : G.Point K) (s : TorusPoints K F.rank)
    (a : A) (b : Source D) : inputs D y s (a ⊗ₜ[K] b) = y.eval a * SplitMap.eval K s b :=
  productMap_apply_tmul _ _ _ _

theorem inputs_surjective (D : System d) (f : Stage D →ₐ[K] K) :
    ∃ y s, f = inputs D y s := by
  let P := axesPair D
  refine ⟨⟨f.comp P.left⟩,SplitMap.tuple (f.comp P.right),?_⟩
  apply P.unique
  · exact (P.first _ _).symm
  rw [inputs,P.second,SplitMap.eval_tuple]

theorem finite_stage [Algebra.FiniteType K A] (D : System d) : Algebra.FiniteType K (Stage D) := by
  let := splitTorus_finiteType K F.rank
  exact tensor_finiteType

theorem smooth_stage (g : Geometry d) :
    (prodGroup G (splitTorus K F.rank)).Smooth :=
  prodGroup_smooth (G₁ := G) (G₂ := splitTorus K F.rank) g.smooth (splitTorus_smooth K F.rank)

theorem stage_separates [Infinite K] (g : Geometry d) (D : System d) {v : Stage D}
    (h : ∀ y s, inputs D y s v = 0) : v = 0 := by
  have ht : (splitTorus K F.rank).separating := by
    intro a b he
    exact SplitMap.laurent_ext fun t => he ((splitTorus_chart K F.rank).τ t)
  apply ht.tensor
  intro z
  obtain ⟨t,rfl⟩ := splitTorus_chart_surjective K F.rank z
  rw [map_zero]
  apply g.separating
  intro y
  rw [map_zero,←h y t]
  clear h
  induction v using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | tmul a b =>
    rw [Bar.FiniteGroup.slice_simple,map_smul,smul_eq_mul,inputs_tmul,mul_comm]
    rfl

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
