import CharTwo.DegreeBasic
import CharTwo.StrongModule
import CharTwo.VertexFCartier

/-!
# Frobenius degree of a rational function field

Squarefree monomials span the first Frobenius module over a polynomial
ring. Extracting the odd monomials after multiplication by the complement
gives all coordinate functionals. Passing to fractions preserves rank.
-/
namespace CharTwo.Degree
noncomputable section
open Jacobson
set_option autoImplicit false

open Vertex Vertex.FRegular MvPolynomial

variable (K I : Type) [Field K] [IsAlgClosed K] [CharP K 2] [Fintype I]
    [CharP (MvPolynomial I K) 2]

def monomials (T : Finset I) : Push (MvPolynomial I K) 1 := Push.put 1 (squarefree K T)

omit [CharP K 2] in
theorem monomials_span : ⊤ ≤ Submodule.span (MvPolynomial I K) (Set.range (monomials K I)) := by
  classical
  intro x htop
  clear htop
  obtain ⟨p,rfl⟩ := (Push.put 1).surjective x
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    obtain ⟨z,T,h⟩ := squarefree_decomp a c
    rw [h]
    exact Submodule.smul_mem _ z (Submodule.subset_span
      (Set.mem_range_self (f := monomials K I) T))
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq

theorem monomials_independent : LinearIndependent (MvPolynomial I K) (monomials K I) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h T
  have hc : ∑ U : Finset I, (c U)^2 * squarefree K U = 0 := by
    apply (Push.put 1).injective
    rw [map_sum,map_zero]
    exact h
  have e := congrArg (fun x => cartier K I (squarefree K (Finset.univ \ T) * x)) hc
  have term (U : Finset I) :
      cartier K I (squarefree K (Finset.univ \ T) * (c U ^ 2 * squarefree K U)) =
        c U * (if T = U then 1 else 0) := by
    rw [mul_left_comm,cartier_mul,complement_pair]
  simpa only [Finset.mul_sum,map_sum,term,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,map_zero] using e

def monomialBasis : Module.Basis (Finset I) (MvPolynomial I K) (Push (MvPolynomial I K) 1) :=
  Module.Basis.mk (monomials_independent K I) (monomials_span K I)

theorem monomial_rank : rank (frobenius (MvPolynomial I K) 2) = 2^Fintype.card I := by
  change Module.finrank (MvPolynomial I K) (Push (MvPolynomial I K) 1) = _
  rw [Module.finrank_eq_card_basis (monomialBasis K I),Fintype.card_finset]

theorem rational_degree :
    degree (frobenius (MvPolynomial I K) 2) (frobenius_inj _ _) = 2^Fintype.card I := by
  rw [degree_eq_rank,monomial_rank]

end
end CharTwo.Degree

#print axioms CharTwo.Degree.rational_degree
