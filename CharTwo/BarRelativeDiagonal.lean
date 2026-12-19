import CharTwo.BarRelativeChain
import CharTwo.BarComodule

/-! # The generic diagonal intertwines substitutions over test algebras -/

namespace CharTwo.Bar.Relative
noncomputable section
open Cochain MvPolynomial FiniteGroup
open scoped TensorProduct
open Algebra.TensorProduct

variable {K V β R ι : Type} [Field K] [NonUnitalRing V] [Module K V]
    [Fintype β] [CommRing R] [Algebra K R] (b : Module.Basis β K V)
    (q : V →ₗ[K] β → R) [Fintype ι] (v : ι → V)

local notation "Q" => MvPolynomial ι K

theorem diagonal_basis (f : Cochain K V) :
    diagonal v f = C (f []) +
      ∑ j, (∑ i, X i * C (b.coord j (v i))) * diagonal v (shift (b j) f) := by
  rw [diagonal_rec]
  congr 1
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset β))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  let L := firstDiagonal v f
  have h : ∑ j, b.coord j (v i) • L (b j) = L (v i) := by
    rw [show (∑ j, b.coord j (v i) • L (b j)) =
      L (∑ j, b.coord j (v i) • b j) by rw [map_sum]; simp only [map_smul]]
    exact congrArg L (b.sum_repr _)
  simp only [Algebra.smul_def, ← C_eq_algebraMap] at h
  exact congrArg (X i * ·) h.symm

omit [Fintype ι] in
theorem slice_mul (u : R →ₗ[K] K) (f : Q) (a : R) (t : Q ⊗[K] R) :
    slice u (f ⊗ₜ[K] a * t) = f * slice (u.comp (LinearMap.mulLeft K a)) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | tmul x r => rw [tmul_mul_tmul, slice_simple, slice_simple, mul_smul_comm]; rfl

variable (p : MvPolynomial ι K →ₐ[K] MvPolynomial ι K ⊗[K] R)

omit [Fintype ι] in
theorem slice_scalar (u : R →ₗ[K] K) (c : K) :
    slice u (p (C c)) = C (u (algebraMap K R c)) := by
  rw [C_eq_algebraMap, p.commutes, Algebra.TensorProduct.algebraMap_apply', slice_simple,
    Algebra.smul_def, mul_one]

/-- It is enough to check compatibility on the linear forms in a basis
of the full dual of the augmentation ideal. -/
def MatrixCompatible : Prop :=
  ∀ j, p (∑ i, X i * C (b.coord j (v i))) = ∑ i, X i ⊗ₜ[K] q (v i) j

theorem diagonal_pull (h : MatrixCompatible b q v p) (u : R →ₗ[K] K) (f : Cochain K V) :
    diagonal v (pull b q u f) = slice u (p (diagonal v f)) := by
  obtain ⟨n, hn⟩ := f.bounded
  induction n generalizing u f with
  | zero =>
    have hf : f ∈ piece K V 0 := fun l hl => hn l (by omega)
    rw [of_mem_piece_zero (pull_degree b q u hf), AlgHom.commutes,
      ← C_eq_algebraMap, pull_apply, value_nil, of_mem_piece_zero hf,
      AlgHom.commutes, ← C_eq_algebraMap, slice_scalar]
    simp [Cochain.algebraMap_apply]
  | succ n ih =>
    rw [diagonal_rec, pull_apply, value_nil, diagonal_basis b v f, map_add, map_add, slice_scalar]
    congr 1
    have he (j : β) : slice u (p ((∑ i, X i * C (b.coord j (v i))) * diagonal v (shift (b j) f))) =
        ∑ i, X i * slice (u.comp (LinearMap.mulLeft K (q (v i) j))) (p (diagonal v (shift (b j) f))) := by
      rw [map_mul, h j, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun _ _ => slice_mul _ _ _ _
    simp only [pull_shift, map_sum, Finset.mul_sum, he]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congrArg (X i * ·) (ih _ _ (hn.shift (b j)))

end
end CharTwo.Bar.Relative
