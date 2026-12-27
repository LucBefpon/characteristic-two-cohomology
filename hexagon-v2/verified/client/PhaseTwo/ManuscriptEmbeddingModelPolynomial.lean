import PhaseTwo.ManuscriptEmbeddingModelAmbient

/-!
# Dehomogenization commutes with a change of coordinates on a standard open
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open Polynomial

def weighted (u : R →ₐ[K] E) (a : E) : Polynomial R →ₐ[K] Polynomial E :=
  aevalTower (CAlgHom.comp u) (Polynomial.C a * Polynomial.X)

theorem weighted_monomial (u : R →ₐ[K] E) (a : E) (x : R) (n : ℕ) :
    weighted u a (Polynomial.C x * Polynomial.X ^ n) =
      Polynomial.C (u x * a^n) * Polynomial.X ^ n := by
  rw [weighted,map_mul,map_pow,aevalTower_C,aevalTower_X,mul_pow,AlgHom.comp_apply,
    map_mul,map_pow,mul_assoc]
  rfl

theorem weighted_coeff (u : R →ₐ[K] E) (a : E) (w : Polynomial R) (i : ℕ) :
    (weighted u a w).coeff i = u (w.coeff i) * a^i := by
  induction w using Polynomial.induction_on' with
  | add x y hx hy =>
    rw [map_add,Polynomial.coeff_add,Polynomial.coeff_add,hx,hy,
      map_add,add_mul]
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial,weighted_monomial,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst i; rfl
    · rw [map_zero,zero_mul]

def dehom (l : R →ₐ[K] Polynomial S) (i : ℕ) : R →ₗ[K] S :=
  ((Polynomial.lcoeff S i).restrictScalars K).comp l.toLinearMap

theorem dehom_apply (l : R →ₐ[K] Polynomial S) (i : ℕ) (x : R) :
    dehom l i x = (l x).coeff i := rfl

end
end PhaseTwo.ManuscriptEmbedding.Model
