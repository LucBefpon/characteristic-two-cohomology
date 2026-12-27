import CanonicalOrbitDuality
import CharTwo.VertexFPolynomialDual

/-!
# Cartier operator of a perfect polynomial pairing

A perfect multiplication pairing over the homogeneous polynomial parameters
gives a generator of the full Frobenius dual. Only the polynomial ring uses
the squarefree monomial calculation. No freeness over it is required.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Vertex CharTwo.Vertex.Injective CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptVolume (Perfect)
open MvPolynomial
open scoped Classical
set_option autoImplicit false

variable {K R σ : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing R] [CharP R 2] [Fintype σ]
  [Algebra (MvPolynomial σ K) R] {f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}

theorem cartier_separates {p q : MvPolynomial σ K}
    (h : ∀ b, cartier K σ (p*b) = cartier K σ (q*b)) : p = q := by
  have hc : cartier K σ (squarefree K (Finset.univ : Finset σ)) = 1 := by
    have he : squarefree K (∅ : Finset σ) = 1 := by
      rw [squarefree,block_empty,monomial_zero',map_one]
    simpa only [Finset.sdiff_empty,he,mul_one,ite_true]
      using (complement_pair (K := K) (∅ : Finset σ) ∅)
  let b := (p-q)*squarefree K (Finset.univ : Finset σ)
  have he : cartier K σ ((p-q)*b) = 0 := by rw [sub_mul,map_sub,h b,sub_self]
  unfold b at he
  rw [← mul_assoc,← sq,cartier_mul,hc,mul_one] at he
  exact sub_eq_zero.mp he

omit [Fintype σ] [CharP R 2] [IsAlgClosed K] [CharP K 2] in
theorem separates (hf : Perfect f) {a b : R} (h : ∀ z, f (z*a) = f (z*b)) : a = b :=
  hf.equiv.injective (Coind.ext h)

def transfer (hf : Perfect f) (x : R) : R :=
  hf.equiv.symm (Coind.ofLin (transform (cartier_linear (K := K) (σ := σ)) (times f x)))

theorem transfer_spec (hf : Perfect f) (x z : R) :
    f (z * transfer hf x) = cartier K σ (f (x*z^2)) := by
  rw [← hf.equiv_apply,transfer,LinearEquiv.apply_symm_apply]
  rfl

def operator (hf : Perfect f) : R →+ R :=
  AddMonoidHom.mk' (transfer hf) (by
    intro x y
    apply separates hf
    intro z
    rw [mul_add,map_add,transfer_spec,transfer_spec,transfer_spec,add_mul,map_add,map_add])

theorem operator_spec (hf : Perfect f) (x z : R) :
    f (z * operator hf x) = cartier K σ (f (x*z^2)) := transfer_spec hf x z

theorem operator_eval (hf : Perfect f) (x : R) :
    f (operator hf x) = cartier K σ (f x) := by
  simpa only [one_mul,one_pow,mul_one] using operator_spec hf x 1

theorem operator_linear (hf : Perfect f) : FLinear 1 (operator hf) := by
  intro a x
  change operator hf (a^2*x) = a*operator hf x
  apply separates hf
  intro z
  rw [← mul_assoc,operator_spec,operator_spec,mul_pow]
  congr 2
  ring

theorem operator_faithful (hf : Perfect f) {a b : R}
    (h : ∀ x, operator hf (a*x) = operator hf (b*x)) : a = b := by
  apply separates hf
  intro z
  apply cartier_separates
  intro t
  have he := congrArg f (h (t • z))
  rw [operator_eval,operator_eval,mul_smul_comm,mul_smul_comm,map_smul f,map_smul f,
    smul_eq_mul,smul_eq_mul] at he
  rw [mul_comm z a,mul_comm z b,mul_comm (f (a*z)) t,mul_comm (f (b*z)) t]
  exact he

omit [CharP R 2] in
theorem lift_cartier {g : R →+ R} (hg : FLinear 1 g) (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) :
    ∃ u : R →ₗ[MvPolynomial σ K] MvPolynomial σ K, ∀ x, cartier K σ (u x) = f (g x) := by
  choose a ha using fun x => cartier_rep (component_linear hg f x)
  have ht (x : R) (t : MvPolynomial σ K) : cartier K σ (a x*t) = f (g (t • x)) := ha x t
  let l : R →ₗ[MvPolynomial σ K] MvPolynomial σ K :=
    { toFun := a
      map_add' := by
        intro x y
        apply cartier_separates
        intro t
        rw [add_mul,map_add,ht,ht,ht,smul_add,map_add,map_add]
      map_smul' := by
        intro t x
        change a (t • x) = t * a x
        apply cartier_separates
        intro b
        rw [ht,smul_smul,show t*a x*b = a x*(b*t) by ring,ht] }
  refine ⟨l,fun x => ?_⟩
  change cartier K σ (a x) = f (g x)
  simpa only [mul_one,one_smul] using ht x 1

theorem operator_generator (hf : Perfect f) (g : R →+ R) (hg : FLinear 1 g) :
    ∃! a : R, ∀ x, operator hf (a*x) = g x := by
  obtain ⟨u,hu⟩ := lift_cartier hg f
  obtain ⟨a,ha,_⟩ := hf u
  have he (x : R) : operator hf (a*x) = g x := by
    apply separates hf
    intro z
    rw [operator_spec,mul_assoc,ha,hu,mul_comm x,hg.square]
  exact ⟨a,he,fun b hb => operator_faithful hf fun x => (hb x).trans (he x).symm⟩

#print axioms CanonicalOrbit.operator_generator

end
end CanonicalOrbit
