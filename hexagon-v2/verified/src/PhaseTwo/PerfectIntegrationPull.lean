import PhaseTwo.DIntegrationCover

/-!
# The ordinary additive-group homomorphism in a field fiber

This implication assumes only additivity on test points and the derivative.
Neither compatibility with the splitting nor the geometric answer is used.
-/
namespace PhaseTwo.PerfectIntegration
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
open LineRing
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)

def AdditiveLaw (q : G.Involutions →ₐ[K] R[X]) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (v : R →ₐ[K] S) (s t : S),
    value q v (s+t) = value q v s * value q v t

def Differential (p : G.Cone →ₐ[K] R) (q : G.Involutions →ₐ[K] R[X]) : Prop :=
  ∀ a : A, (q (Inversion.restrict G.σ a)).coeff 1 = G.vector (p.comp G.polyD.restrict) a

variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable (q : G.Involutions →ₐ[K] L[X])

def pull : L ⊗[K] A →ₐ[L] L[X] := Scalar.extend L (q.comp (Inversion.restrict G.σ))

omit [Algebra.FiniteType K A] [CharP K 2] [CharP L 2] in
theorem specialize [Algebra L S] [IsScalarTower K L S] (t : S) :
    G.restrictPoint L S ⟨(aeval t).comp (pull q)⟩ =
      value q (IsScalarTower.toAlgHom K L S) t := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [G.restrictPoint_eval,AlgHom.comp_apply,pull,Scalar.extend_one]
  rfl

def hom (h : AdditiveLaw q) : (additiveLine L).Hom (G.extendField L) where
  pull := pull q
  product := by
    intro S _ _ u v
    let := Algebra.compHom S (algebraMap K L)
    let := IsScalarTower.of_compHom K L S
    rw [← linePoint_eval u,← linePoint_eval v,← linePoint_add]
    apply (G.restrictPoint L S).injective
    rw [map_mul]
    exact (specialize q _).trans ((h S _ _ _).trans
      (congrArg₂ (· * ·) (specialize q _).symm (specialize q _).symm))

theorem tangent (h : AdditiveLaw q) (x : Null (G.extendField L))
    (hd : Differential (LineFamily.vectors red L x) q) :
    (hom q h).tangent (LineField.unit L) = x.val := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  induction a using TensorProduct.inductionOn with
  | add b c hb hc => rw [map_add,map_add,hb,hc]
  | tmul c b =>
    rw [← Scalar.smul_one,map_smul,map_smul,Hom.tangent_apply,LineField.unit_eval]
    change c • (pull q ((1:L) ⊗ₜ[K] b)).coeff 1 = _
    rw [pull,Scalar.extend_one,AlgHom.comp_apply,hd,field_vector]

end
end PhaseTwo.PerfectIntegration
