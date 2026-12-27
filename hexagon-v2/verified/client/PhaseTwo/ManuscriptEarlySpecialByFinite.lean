import PhaseTwo.ManuscriptEarlySpecialByGroup
import CharTwo.Finite

/-! # Finiteness of the quotient and its coordinate algebra -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open scoped TensorProduct
namespace ByScalars
variable (K) (h : p ∣ n+1) [Algebra K R]

def generators (n : ℕ) : Set (Coord K n) := Set.range fun i : Index n => entry K n i.1 i.2

omit [NeZero n] [CharP K 2] [IsAlgClosed K] in
theorem generate (n : ℕ) : Algebra.adjoin K (generators K n) = ⊤ := by
  apply eq_top_iff.mpr
  intro b hb
  clear hb
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K n) b
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ _
  | add f g hf hg =>
    rw [map_add]
    exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hf (Algebra.subset_adjoin ⟨i,rfl⟩)

omit [NeZero n] [CharP K 2] [IsAlgClosed K] in
include h in
theorem module_finite (Q : Subalgebra K (Coord K n))
    (hQ : ∀ i j, (entry K n i j)^p ∈ Q) : Module.Finite Q (Coord K n) := by
  apply finite_over_generators Q _ (generate K n)
  rintro _ ⟨i,rfl⟩
  have hp : 0 < p := Nat.pos_of_dvd_of_pos h (Nat.succ_pos _)
  apply IsIntegral.of_pow hp
  change IsIntegral Q (algebraMap Q (Coord K n) ⟨_,hQ i.1 i.2⟩)
  exact isIntegral_algebraMap

omit [NeZero n] [CharP K 2] in
include h in
theorem finite : Module.Finite (fixed K n p) (Coord K n) :=
  module_finite K h _ (power K h)

omit [NeZero n] [CharP K 2] in
include h in
theorem finite_type : Algebra.FiniteType K (fixed K n p) := by
  let t := (fun x => x^p) '' generators K n
  let Q := Algebra.adjoin K t
  have hQ : ∀ i j, (entry K n i j)^p ∈ Q := fun i j =>
    Algebra.subset_adjoin ⟨_,⟨(i,j),rfl⟩,rfl⟩
  let := module_finite K h Q hQ
  let : Algebra.FiniteType K Q :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).image _)
  apply finiteType_intermediate (S := Q)
  apply Algebra.adjoin_le
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact power K h _ _

end ByScalars

end
end PhaseTwo.Manuscript.Special
