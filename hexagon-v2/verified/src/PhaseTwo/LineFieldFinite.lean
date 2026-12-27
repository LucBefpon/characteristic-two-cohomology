import PhaseTwo.LineFieldCriterion
import PhaseTwo.SquareFieldGenerators

/-! # Finitely many scalars determine the field of an entire line -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

def coordinates (G : AffineGroup K A) : Finset G.Involutions :=
  letI : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  SquareField.generators K G.Involutions

theorem test_generators :
    (∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ) ↔
      ∀ b ∈ coordinates G, ∃ q : L[X], q^2 = (ray x (forward red b)).map (algebraMap K L) := by
  let u := (mapAlgHom (Algebra.ofId K L)).comp (ray x)
  let f := u.toRingHom.comp (forward red)
  have hf (c : K) : f (algebraMap K G.Involutions c) = algebraMap K L[X] c ^ 2 := by
    change u (forward red _) = _
    rw [forward_scalar,map_pow,u.commutes]
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact (overfield_squares red x L).trans
    (SquareField.on_generators f hf (SquareField.generated_top K G.Involutions))

theorem test_coefficients :
    (∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ) ↔
      ∀ b ∈ coordinates G, ∀ n, ∃ z : L, z^2 = algebraMap K L (coefficient red x b n) := by
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  have h := (overfield_squares red x M).mp
    (canonical_closed (red.extendField M) (extendNull red M x))
  rw [test_generators]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  obtain ⟨q,hq⟩ := h b
  have e : q^2 = ((ray x (forward red b)).map (algebraMap K L)).map (algebraMap L M) := by
    rw [hq,Polynomial.map_map]
    rfl
  simpa only [coeff_map,coefficient] using square_descends M e

def scalars : Finset K := by
  classical
  exact (coordinates G).biUnion (fun b =>
    (Finset.range ((ray x (forward red b)).natDegree + 1)).image (coefficient red x b))

theorem scalars_iff :
    (∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ) ↔
      SquareField.HasRoots (scalars red x : Set K) L := by
  classical
  rw [test_coefficients]
  constructor
  · intro h c hc
    obtain ⟨b,hb,hc⟩ := Finset.mem_biUnion.mp (show c ∈ scalars red x from hc)
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hc
    exact h b hb n
  intro h b hb n
  by_cases hn : n < (ray x (forward red b)).natDegree + 1
  · apply h
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩⟩
  refine ⟨0,?_⟩
  rw [coefficient,coeff_eq_zero_of_natDegree_lt (by omega),map_zero,zero_pow (by decide : 2 ≠ 0)]

end
end PhaseTwo.LineField
