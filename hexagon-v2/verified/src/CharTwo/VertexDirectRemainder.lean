import CharTwo.VertexDirectProjection
import CharTwo.VertexDirectRelations

/-!
# Removing finitely many shifts from a Hom cochain

The remainder commutes with the differential. On a homogeneous relation
of degree q its value is computed by applying the same remainder with
shift q to the original value.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
    {U : IndexedAlgebra K R ℤ} (L : Internal U) {n : ℕ}

def remainder (n : ℕ) (S : Finset ℤ) (w : ℤ) : Module.End K (I K R n) :=
  LinearMap.id - ∑ j ∈ S, project L n (j+w)

theorem remainder_apply (S : Finset ℤ) (w : ℤ) (x : I K R n) :
    remainder L n S w x = x - ∑ j ∈ S, project L n (j+w) x := by
  rw [remainder,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply]

theorem remainder_d (S : Finset ℤ) (w : ℤ) (x : I K R n) :
    remainder L (n+1) S w (differential K R n x) = differential K R n (remainder L n S w x) := by
  rw [remainder_apply,remainder_apply,map_sub,map_sum]
  simp only [project_d]

theorem remainder_smul (S : Finset ℤ) {q w : ℤ} {a : R} (ha : a ∈ U.space (q-w))
    (x : I K R n) :
    remainder L n S q (a • x) = a • remainder L n S w x := by
  rw [remainder_apply,remainder_apply,smul_sub,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← project_smul L ha,show q-w+(j+w) = j+q by omega]

namespace Presentation
variable {L} (P : Presentation L M)

def cut (S : Finset ℤ) (y : P.index → I K R n) : (P.index → R) →ₗ[R] I K R n :=
  Fintype.linearCombination R fun i => remainder L n S (P.weight i) (y i)

theorem cut_single [DecidableEq P.index] (S : Finset ℤ) (y : P.index → I K R n) (i : P.index) :
    P.cut S y (Pi.single i 1) = remainder L n S (P.weight i) (y i) :=
  single _ i

theorem cut_pure (S : Finset ℤ) (y : P.index → I K R n) {q : ℤ} {r : P.relations}
    (hr : P.Pure q r) :
    P.cut S y r.val = remainder L n S q (Fintype.linearCombination R y r.val) := by
  rw [cut,Fintype.linearCombination_apply,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => (remainder_smul L S (hr i) (y i)).symm

theorem initial_remainder (x : P.index → R) :
    ∃ S, ∀ i, remainder L 0 S (P.weight i) (x i) = 0 := by
  let w (i : P.index) := -P.weight i
  refine ⟨support L w x,fun i => ?_⟩
  refine (remainder_apply L (n := 0) (support L w x) (P.weight i) (x i)).trans (sub_eq_zero.mpr ?_)
  have he := congrFun (parts_sum L w x) i
  rw [Finset.sum_apply] at he
  simp only [part,w,sub_neg_eq_add] at he
  exact he.symm

end Presentation
end
end CharTwo.Canonical.Direct
