import CharTwo.Linearization
import CharTwo.SymbolNaturality

/-!
# Test-algebra points of the Lie algebra and its restricted nullcone

An R-valued tangent vector is a derivation into R at the identity.
The restricted square is convolution, and the differential of a
homomorphism acts by precomposition. We use linear laws over every
test algebra, including in the finite base field case.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open MvPolynomial
set_option autoImplicit false
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {G : AffineGroup K A}

def DerivesAt (p : G.Point R) (v : A →ₗ[K] R) : Prop :=
  ∀ a b, v (a * b) = p.eval a * v b + p.eval b * v a

theorem DerivesAt.specialize {v : A →ₗ[K] R} (h : DerivesAt (1 : G.Point R) v)
    (u : R →ₗ[K] K) : (Dual.ofLin G (u.comp v)).Primitive := by
  intro a b
  rw [Dual.lin_ofLin, LinearMap.comp_apply, h, Point.one_eval, Point.one_eval,
    ← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] (G)

/-- The tangent vector represented by an algebra map from Sym. -/
def vector (p : G.Q →ₐ[K] R) : A →ₗ[K] R := p.toLinearMap.comp G.linearJet

theorem vector_apply (p : G.Q →ₐ[K] R) (a : A) :
    G.vector p a = p (G.linearJet a) := rfl

theorem vector_coordLift (p : G.Q →ₐ[K] R) (i : G.Index) :
    G.vector p (G.coordLift i) = p (X i) := by rw [vector_apply, linearJet_coordLift]

theorem vector_derives (p : G.Q →ₐ[K] R) : DerivesAt (1 : G.Point R) (G.vector p) := by
  intro a b
  rw [vector_apply, linearJet_product, map_add, map_smul, map_smul,
    vector_apply, vector_apply, Point.one_eval, Point.one_eval, Algebra.smul_def, Algebra.smul_def]

theorem vector_injective : Function.Injective (G.vector (R := R)) := by
  intro p q h
  apply MvPolynomial.algHom_ext
  intro i
  rw [← vector_coordLift, ← vector_coordLift, h]

def ofVector (v : A →ₗ[K] R) : G.Q →ₐ[K] R :=
  aeval fun i => v (G.coordLift i)

theorem ofVector_X (v : A →ₗ[K] R) (i : G.Index) :
    G.ofVector v (X i) = v (G.coordLift i) := aeval_X _ _

theorem vector_ofVector {v : A →ₗ[K] R} (h : DerivesAt (1 : G.Point R) v) :
    G.vector (G.ofVector v) = v := by
  apply LinearMap.ext
  intro a
  apply Representation.dual_ext (K := K)
  intro u
  let z : G.lie := ⟨Dual.ofLin G (u.comp v), DerivesAt.specialize h u⟩
  have hz (b : A) : u (v b) = z.val.lin b := rfl
  rw [vector_apply, linearJet_apply, Restricted.linear, map_sum, map_sum]
  calc
    _ = ∑ i, G.lieBasis.repr z i * (G.lieBasis i).val.lin a := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ofVector_X, C_eq_algebraMap, AlgHom.commutes, mul_comm, ← Algebra.smul_def,
        map_smul, hz, G.coordLift_apply, smul_eq_mul, mul_comm]
      rfl
    _ = u (v a) := by
      simpa only [map_sum, map_smul, smul_eq_mul, jetCovector_apply, hz]
        using congrArg (G.jetCovector a) (G.lieBasis.sum_repr z)

theorem ofVector_vector (p : G.Q →ₐ[K] R) : G.ofVector (G.vector p) = p :=
  G.vector_injective (G.vector_ofVector (G.vector_derives p))

def tangentPoints (R : Type) [CommRing R] [Algebra K R] :
    (G.Q →ₐ[K] R) ≃ {v : A →ₗ[K] R // DerivesAt (1 : G.Point R) v} where
  toFun p := ⟨G.vector p, G.vector_derives p⟩
  invFun v := G.ofVector v
  left_inv p := G.ofVector_vector p
  right_inv v := Subtype.ext (G.vector_ofVector v.property)

theorem linearJet_expand (a : A) :
    G.linearJet a = ∑ i, X i * algebraMap K G.Q ((G.lieBasis i).val.lin a) := by
  rw [linearJet_apply, Restricted.linear, C_eq_algebraMap]
  rfl

/-- The formula for the differential as an identity of polynomial laws. -/
theorem linearJet_square (a : A) :
    G.polyD.d (G.linearJet a) = G.conv G.linearJet G.linearJet a := by
  rw [G.linearJet_d, conv_apply, pair_expansion (fun i => (G.lieBasis i).val.lin) (fun i => X i)
    G.linearJet G.linearJet_expand, Restricted.quad]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [C_eq_algebraMap]
  exact congrArg (fun t => X i * X j * algebraMap K G.Q t)
    (G.evalAug_product a (G.lieBasis i) (G.lieBasis j))

theorem vector_square (p : G.Q →ₐ[K] R) (a : A) :
    p (G.polyD.d (G.linearJet a)) = G.conv (G.vector p) (G.vector p) a := by
  rw [G.linearJet_square, vector, ← G.conv_extend]
  rfl

theorem vector_equations (p : G.Q →ₐ[K] R) :
    G.polyD.equations ≤ RingHom.ker p ↔ G.conv (G.vector p) (G.vector p) = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro a
    rw [← vector_square]
    exact h (Ideal.subset_span ⟨_, rfl⟩)
  · intro h
    rw [Differential.equations_variables]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change p (G.polyD.d (X i)) = 0
    rw [← G.linearJet_coordLift, G.vector_square, h, LinearMap.zero_apply]

theorem vector_reduced_equations [IsReduced R] (p : G.Q →ₐ[K] R) :
    G.polyD.equations.radical ≤ RingHom.ker p ↔ G.conv (G.vector p) (G.vector p) = 0 := by
  rw [← G.vector_equations]
  exact ⟨Ideal.le_radical.trans, radical_le_ker _ _ inferInstance⟩

namespace Hom
variable {G} [Algebra.FiniteType K B] {H : AffineGroup K B} (f : G.Hom H)

theorem vector_pull (p : G.Q →ₐ[K] R) :
    H.vector (p.comp f.pullQ) = (G.vector p).comp f.pull.toLinearMap := by
  let v := (G.vector p).comp f.pull.toLinearMap
  have hv : DerivesAt (1 : H.Point R) v := by
    intro a b
    simp only [v, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      G.vector_derives p _ _, Point.one_eval, f.counit]
  change H.vector _ = v
  conv_rhs => rw [← H.vector_ofVector hv]
  apply congrArg H.vector
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, f.pullQ_coordinate, ofVector_X]
  rfl

theorem pullQ_linearJet (b : B) : f.pullQ (H.linearJet b) = G.linearJet (f.pull b) :=
  LinearMap.congr_fun (f.vector_pull (AlgHom.id K G.Q)) b

end Hom
end
end CharTwo.AffineGroup
