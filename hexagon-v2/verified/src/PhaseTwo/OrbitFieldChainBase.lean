import PhaseTwo.OrbitFieldChainSquares
import CharTwo.ScalarExtension

/-! # Recovering relative squares from roots after field extension -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {L : Type} [Field L] [Algebra K L]
open Scalar


theorem incl_squares (L : Type) [Field L] [Algebra K L] {a : A}
    (ha : a ∈ squares K A) : (1 : L) ⊗ₜ[K] a ∈ squares L (L ⊗[K] A) := by
  let i : A →ₐ[K] L ⊗[K] A := includeRight
  have h : squares K A ≤ ((squares L (L ⊗[K] A)).restrictScalars K).comap i := by
    apply Algebra.adjoin_le
    rintro _ ⟨b,rfl⟩
    change i (b^2) ∈ squares L (L ⊗[K] A)
    rw [map_pow]
    exact sq_mem L _
  exact h ha

variable [CharP K 2]

theorem sum_sq (K : Type) [Field K] [CharP K 2] [Algebra K A] {ι : Type} (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, (f i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,zero_pow (by decide : (2:ℕ) ≠ 0)]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,AffineGroup.add_sq K,ih]

/-- An extended root whose coefficients lie in U gives a ground
relative square, with no perfection assumption. -/
theorem relative_of_root {U : Subalgebra K A} {a : A} {z : L ⊗[K] A}
    (hz : z^2 = (1:L) ⊗ₜ[K] a) (hv : ∀ u : L →ₗ[K] K, slice u z ∈ U) : a ∈ relative U := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  obtain ⟨s,hs⟩ := Scalar.tensor_sum K L z
  have he : slice u ((∑ i ∈ s, Scalar.basis K L i ⊗ₜ[K] slice ((Scalar.basis K L).coord i) z)^2) = a := by
    rw [hs,hz,slice_tmul,hu,one_smul]
  rw [sum_sq K,map_sum] at he
  rw [← he]
  apply Subalgebra.sum_mem
  intro i _
  rw [Algebra.TensorProduct.tmul_pow,slice_tmul]
  exact (relative U).smul_mem (square_mem (hv _)) _

theorem square_of_root {a : A} {z : L ⊗[K] A} (hz : z^2 = (1:L) ⊗ₜ[K] a) :
    a ∈ squares K A :=
  (relative_inf (⊤ : Subalgebra K A) (relative_of_root hz (fun _ => Algebra.mem_top))).2

theorem squares_iff [CharP L 2] [IsAlgClosed L] (a : A) :
    a ∈ squares K A ↔ ∃ z : L ⊗[K] A, z^2 = (1:L) ⊗ₜ[K] a :=
  ⟨fun ha => (mem_squares_iff _).mp (incl_squares L ha),fun ⟨_,h⟩ => square_of_root h⟩

end
end PhaseTwo.OrbitFieldChain
