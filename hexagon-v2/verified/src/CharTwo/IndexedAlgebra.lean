import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Algebras of finite sums with prescribed coefficient subspaces

Two applications are the Rees algebra of an increasing integer filtration
and the direct sum of the spaces of sections on a flag variety.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AddMonoidAlgebra

structure IndexedAlgebra (K B ι : Type) [Field K] [CommRing B] [Algebra K B]
    [AddCommMonoid ι] where
  space : ι → Submodule K B
  one : (1 : B) ∈ space 0
  mul : ∀ {i j : ι} {x y : B}, x ∈ space i → y ∈ space j → x*y ∈ space (i+j)

namespace IndexedAlgebra
variable {K B ι : Type} [Field K] [CommRing B] [Algebra K B] [AddCommMonoid ι]
  (E : IndexedAlgebra K B ι)

theorem mul_mem (U V W : ι → Submodule K B)
    (hm : ∀ {i j : ι} {x y : B}, x ∈ U i → y ∈ V j → x*y ∈ W (i+j))
    {a b : AddMonoidAlgebra B ι} (ha : ∀ i, a.coeff i ∈ U i) (hb : ∀ i, b.coeff i ∈ V i)
    (k : ι) : (a*b).coeff k ∈ W k := by
  classical
  rw [coeff_mul]
  refine (W k).sum_mem fun i _ => (W k).sum_mem fun j _ => ?_
  dsimp only
  split
  · next h => subst k; exact hm (ha i) (hb j)
  · exact (W k).zero_mem

theorem single_mem {i : ι} {x : B} (hx : x ∈ E.space i) (j : ι) :
    (single i x).coeff j ∈ E.space j := by
  classical
  rw [coeff_single, Finsupp.single_apply]
  split
  · next he => subst j; exact hx
  · exact (E.space j).zero_mem

/-- The direct sum with multiplication on homogeneous entries induced by B. -/
def sums : Subalgebra K (AddMonoidAlgebra B ι) where
  carrier := {a | ∀ i, a.coeff i ∈ E.space i}
  zero_mem' i := by rw [coeff_zero, Finsupp.zero_apply]; exact (E.space i).zero_mem
  one_mem' i := by rw [one_def]; exact E.single_mem E.one _
  add_mem' ha hb i := by rw [coeff_add, Finsupp.add_apply]; exact (E.space i).add_mem (ha i) (hb i)
  mul_mem' := fun ha hb => mul_mem _ _ _ E.mul ha hb
  algebraMap_mem' k i := by
    rw [Algebra.algebraMap_eq_smul_one, one_def, smul_single]
    exact E.single_mem ((E.space 0).smul_mem k E.one) _

theorem coeff_mem (a : E.sums) (i : ι) : a.val.coeff i ∈ E.space i := a.property i

/-- Inclusion of one summand. -/
def incl (i : ι) : E.space i →ₗ[K] E.sums where
  toFun x := ⟨single i x.val, E.single_mem x.property⟩
  map_add' _ _ := Subtype.ext (single_add _ _ _)
  map_smul' _ _ := Subtype.ext (smul_single _ _ _).symm

theorem incl_val (i : ι) (x : E.space i) : (E.incl i x).val = single i x.val := rfl

theorem incl_mul {i j : ι} (x : E.space i) (y : E.space j) :
    E.incl i x * E.incl j y = E.incl (i+j) ⟨x.val*y.val, E.mul x.property y.property⟩ :=
  Subtype.ext (single_mul_single _ _ _ _)

theorem incl_unit : E.incl 0 ⟨1,E.one⟩ = 1 := Subtype.ext one_def.symm

def component (i : ι) : E.sums →ₗ[K] E.space i where
  toFun a := ⟨a.val.coeff i, E.coeff_mem a i⟩
  map_add' x y := Subtype.ext (by change (x.val+y.val).coeff i = _; rw [coeff_add]; rfl)
  map_smul' c x := Subtype.ext (by change (c • x.val).coeff i = _; rw [coeff_smul]; rfl)

@[simp] theorem component_incl (i : ι) (x : E.space i) : E.component i (E.incl i x) = x :=
  Subtype.ext (by change (single i x.val).coeff i = _; rw [coeff_single, Finsupp.single_eq_same])

theorem component_other {i j : ι} (h : i ≠ j) (x : E.space j) : E.component i (E.incl j x) = 0 :=
  Subtype.ext (by change (single j x.val).coeff i = _; rw [coeff_single, Finsupp.single_eq_of_ne h]; rfl)

theorem total (a : E.sums) : ∑ i ∈ a.val.coeff.support, E.incl i (E.component i a) = a := by
  apply Subtype.ext
  change E.sums.val _ = a.val
  rw [map_sum]
  exact sum_coeff_single a.val

@[elab_as_elim] theorem induction {P : E.sums → Prop} (a : E.sums)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (hom : ∀ i x, P (E.incl i x)) : P a := by
  rw [← E.total a]
  exact Finset.sum_induction _ _ (fun _ _ => add _ _) zero fun i _ => hom _ _

end IndexedAlgebra
end
end CharTwo
