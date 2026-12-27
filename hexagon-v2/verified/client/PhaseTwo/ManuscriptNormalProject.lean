import PhaseTwo.ManuscriptNormalHaar

/-!
# A projector for the subgroup killed by two

Sum the characters in the image of doubling. This sum pulls back along
squaring. Extracting the constant coefficient of its product with an
arbitrary function gives the invariant integral over the two-torsion.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {D : AffineGroup K C}
    {F : G.Flag} {d : F.Data} {π : Y.Hom G}

open AddMonoidAlgebra
variable {M : Type} [AddCommGroup M]

def filterDouble (M : Type) [AddCommGroup M] [Finite M] : Finset M :=
  let := Fintype.ofFinite M
  Finset.univ.filter (· ∈ doubles M)

theorem filter_iff [Finite M] (u : M) :
    u ∈ filterDouble M ↔ u ∈ doubles M := by
  simp [filterDouble]

def mask (K M : Type) [Field K] [AddCommGroup M] [Finite M] : AddMonoidAlgebra K M :=
  ∑ u ∈ filterDouble M, single (-u) 1

theorem mask_monomial [Finite M] (u : M) :
    coeffZero K M (mask K M * single u 1) = if u ∈ doubles M then 1 else 0 := by
  rw [mask,Finset.sum_mul,map_sum]
  simp only [single_mul_single,mul_one,coeff_single_zero,neg_add_eq_zero]
  simp [filter_iff]

variable [IsAlgClosed K] [Finite (KernelChars d)]

theorem mask_square :
    mask K (KernelChars d) ∈ ((RootKernel.group d).generic ^ 2).eval.range := by
  apply Subalgebra.sum_mem
  intro v hv
  obtain ⟨u,hu⟩ := (mem_doubles (-v)).mp ((doubles _).neg_mem ((filter_iff _).mp hv))
  refine ⟨single u 1,?_⟩
  change ((RootKernel.group d).generic ^ 2).eval (single u 1) = _
  rw [sq,RootKernel.monomial_mul,generic_eval,single_mul_single,mul_one,hu]

theorem mask_apply (b : KernelAlgebra d) :
    coeffZero K _ (mask K _ * b) = coeffZero K _ ((twoPoint d).eval b) := by
  induction b using AddMonoidAlgebra.induction_on with
  | of u =>
    change coeffZero K _ (mask K _ * single u 1) = coeffZero K _ ((twoPoint d).eval (single u 1))
    rw [mask_monomial,twoPoint_monomial,coeff_single_zero,Submodule.Quotient.mk_eq_zero]
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,map_add]
  | smul k x hx => rw [mul_smul_comm,map_smul,hx,map_smul,map_smul]

theorem mask_scalar (b : KernelAlgebra d) (v w : K)
    (h : v • (twoPoint d).eval b = algebraMap K _ w) :
    v * coeffZero K _ (mask K _ * b) = w := by
  rw [mask_apply,← smul_eq_mul,← map_smul,h,Algebra.algebraMap_eq_smul_one,map_smul]
  have ht : coeffZero K (Half (KernelChars d)) 1 = 1 :=
    (coeff_single_zero (0 : Half (KernelChars d))).trans (ite_eq_left rfl)
  rw [ht,smul_eq_mul,mul_one]

end
end PhaseTwo.ManuscriptNormal
