import PhaseTwo.MultiplicityLocalPolynomial
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Crossing a rational germ with affine space

The same affine dimension can be used on both sides of the comparison.
No smoothness is required of the original varieties.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]
open Polynomial
variable {x : R →ₐ[K] K}

open CharTwo.AffineGroup.OrbitRank

theorem origin_C (x : R →ₐ[K] K) (n : ℕ) (r : R) :
    origin x n (MvPolynomial.C r) = x r := by
  change x (MvPolynomial.aeval (0 : Fin n → R) (MvPolynomial.C r)) = _
  rw [MvPolynomial.aeval_C,Algebra.algebraMap_self_apply]

theorem origin_X (x : R →ₐ[K] K) {n : ℕ} (i : Fin n) :
    origin x n (MvPolynomial.X i) = 0 := by
  change x (MvPolynomial.aeval (R := R) (0 : Fin n → R) (MvPolynomial.X i)) = _
  rw [MvPolynomial.aeval_X]
  exact map_zero x

theorem origin_zero (x : R →ₐ[K] K) :
    x.comp ((MvPolynomial.isEmptyAlgEquiv R (Fin 0)).restrictScalars K).toAlgHom =
      origin x 0 := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro r
    change x (MvPolynomial.isEmptyAlgEquiv R (Fin 0) (algebraMap R _ r)) =
      origin x 0 (MvPolynomial.C r)
    rw [AlgEquiv.commutes,Algebra.algebraMap_self_apply,origin_C]
  intro i
  exact Fin.elim0 i

theorem origin_succ (x : R →ₐ[K] K) (n : ℕ) :
    (line (origin x n)).comp ((MvPolynomial.finSuccEquiv R n).restrictScalars K).toAlgHom =
      origin x (n+1) := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro r
    change line (origin x n) (MvPolynomial.finSuccEquiv R n (MvPolynomial.C r)) =
      origin x (n+1) (MvPolynomial.C r)
    rw [MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,
      line_C,origin_C,origin_C]
  intro i
  change line (origin x n) (MvPolynomial.finSuccEquiv R n (MvPolynomial.X i)) =
    origin x (n+1) (MvPolynomial.X i)
  rw [origin_X]
  cases i using Fin.cases with
  | zero =>
    rw [MvPolynomial.finSuccEquiv_X_zero]
    exact line_X _
  | succ i => rw [MvPolynomial.finSuccEquiv_X_succ,line_C,origin_X]

variable [Algebra.FiniteType K R]

theorem affine_zero (x : R →ₐ[K] K) : EqualAt (origin x 0) x :=
  EqualAt.of_equiv _ (origin_zero x)

theorem affine_succ (x : R →ₐ[K] K) (n : ℕ) :
    EqualAt (origin x (n+1)) (line (origin x n)) :=
  EqualAt.of_equiv _ (origin_succ x n)

theorem affine_dimension (x : R →ₐ[K] K) (n : ℕ) :
    finrank K (tangentSpace (origin x n)) = finrank K (tangentSpace x) + n := by
  induction n with
  | zero => exact (affine_zero x).dimension
  | succ n ih => rw [(affine_succ x n).dimension,line_dimension,ih,Nat.add_assoc]

theorem affine_multiplicity (x : R →ₐ[K] K) (n : ℕ) :
    multiplicity K (RingHom.ker (origin x n)) = multiplicity K (RingHom.ker x) := by
  induction n with
  | zero => exact (affine_zero x).samuel
  | succ n ih => rw [(affine_succ x n).samuel,line_multiplicity,ih]

theorem affine_reduced (x : R →ₐ[K] K) (n : ℕ) :
    Nonempty (reducedAt (origin x n) ≃ₐ[K] MvPolynomial (Fin n) (reducedAt x)) := by
  induction n with
  | zero =>
    obtain ⟨e⟩ := (affine_zero x).cone
    exact ⟨e.trans ((MvPolynomial.isEmptyAlgEquiv _ _).restrictScalars K).symm⟩
  | succ n ih =>
    obtain ⟨e⟩ := (affine_succ x n).cone
    obtain ⟨g⟩ := ih
    exact ⟨(((e.trans (line_reduced _)).trans (Polynomial.mapAlgEquiv g))).trans
      ((MvPolynomial.finSuccEquiv _ n).restrictScalars K).symm⟩

theorem EqualAt.product [Algebra.FiniteType K B] {y : B →ₐ[K] K}
    (h : EqualAt x y) (n : ℕ) : EqualAt (origin x n) (origin y n) := by
  induction n with
  | zero => exact (affine_zero x).trans (h.trans (affine_zero y).symm)
  | succ n ih => exact (affine_succ x n).trans (ih.line.trans (affine_succ y n).symm)

theorem local_products [Algebra.FiniteType K B]
    {S T : Type} [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    [CommRing T] [Algebra K T] [Algebra.FiniteType K T]
    {y : B →ₐ[K] K} {u : S →ₐ[K] K} {v : T →ₐ[K] K} {n : ℕ}
    (hx : LocalIso x (origin u n)) (hy : LocalIso y (origin v n))
    (h : EqualAt u v) : EqualAt x y :=
  hx.equal.trans ((h.product n).trans hy.equal.symm)

end
end PhaseTwo.Multiplicity
