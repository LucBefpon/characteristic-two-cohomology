import PhaseTwo.OrbitFieldSpanBase
import PhaseTwo.ConeVertex

/-! # The scheme tangent cone and the polynomial grading at its reduced vertex -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open CharTwo.AffineGroup.OrbitRank
open Multiplicity

section
omit [CharP K 2]
variable {B : Type} [CommRing B] [Algebra K B] {m : Ideal B}

theorem constant_piece (m : Ideal B) (a : K) :
    algebraMap K (Tangent m) a ∈ piece K m 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (mem_piece.mpr ⟨1,Symbol.mem_zero _ _,term_one _ _⟩)

theorem power_piece {a : Tangent m} (ha : a ∈ piece K m 1) (n : ℕ) :
    a ^ n ∈ piece K m n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact mem_piece.mpr ⟨1,Symbol.mem_zero _ _,term_one _ _⟩
  | succ n ih =>
    rw [pow_succ]
    exact mul_piece ih ha

theorem prod_piece {ι : Type} (s : Finset ι) (d : ι → ℕ) (a : ι → Tangent m)
    (ha : ∀ i, a i ∈ piece K m (d i)) :
    ∏ i ∈ s, a i ∈ piece K m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact mem_piece.mpr ⟨1,Symbol.mem_zero _ _,term_one _ _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact mul_piece (ha i) ih

end

open MvPolynomial

theorem initial_variable (J : Ideal G.Involutions) (i : G.Index) :
    initialMap G J (X i) ∈ piece K (nZ J) 1 := by
  apply gradedQuot_piece (Ideal.Quotient.mkₐ K J) (Highest.involutionMaximal G)
  apply gradedQuot_piece (Inversion.restrict G.σ) G.m
  change G.fromPolynomial (X i) ∈ piece K G.m 1
  rw [G.fromPolynomial_X,G.linearSymbol_apply]
  exact mem_piece.mpr ⟨_,_,rfl⟩

theorem initial_monomial (J : Ideal G.Involutions) (d : G.Index →₀ ℕ) (a : K) :
    initialMap G J (monomial d a) ∈ piece K (nZ J) d.degree := by
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod,Finsupp.degree_apply]
  change initialMap G J (algebraMap K G.Q a) * _ ∈ _
  rw [AlgHom.commutes]
  simpa only [zero_add] using mul_piece (constant_piece (nZ J) a)
    (prod_piece d.support (fun i => d i) (fun i => initialMap G J (X i ^ d i)) (by
      intro i
      rw [map_pow]
      exact power_piece (initial_variable J i) _))

theorem initial_component (J : Ideal G.Involutions) (q : ℕ) (p : G.Q) :
    proj (adic (nZ J)) q (initialMap G J p) = initialMap G J (homogeneousComponent q p) := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | monomial m a =>
    rw [project_of_piece (initial_monomial J m a),
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        (isHomogeneous_monomial (d := m) a rfl))]
    split
    · rfl
    exact (map_zero _).symm

end
end PhaseTwo.OrbitField
