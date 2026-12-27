import PhaseTwo.OrbitFieldStabilizerCriteria
import PhaseTwo.HeightConjugateSlice

/-! # Finite evaluations determining both single-representative tests -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
variable {L : Type} [Field L] [Algebra K L] [CharP L 2]

omit [CharP L 2] in
theorem coord_ext {v w : (G.extendField L).lie}
    (h : ∀ i : G.Index, v.val.lin (1 ⊗ₜ[K] G.coordLift i) =
      w.val.lin (1 ⊗ₜ[K] G.coordLift i)) : v = w := by
  apply vector_ext
  intro a
  apply Representation.dual_ext (K := K)
  intro f
  have e : HeightConjugate.slice f v = HeightConjugate.slice f w := by
    apply G.lieBasis.repr.injective
    apply Finsupp.ext
    intro i
    rw [← G.coordLift_apply,← G.coordLift_apply,HeightConjugate.slice_eval,h,
      HeightConjugate.slice_eval]
  rw [← HeightConjugate.slice_eval,← HeightConjugate.slice_eval,e]

variable {ι : Type}

omit [CharP L 2] in
theorem basis_test [Fintype ι] {N : Submodule K G.lie} (b : Basis ι K N)
    (f g : Module.End L (G.extendField L).lie)
    (h : ∀ j, f (KernelField.vector L (b j).val) = g (KernelField.vector L (b j).val))
    (v : G.lie) (hv : v ∈ N) :
    f (KernelField.vector L v) = g (KernelField.vector L v) := by
  let y : N := ⟨v,hv⟩
  have e : ∑ i, b.repr y i • (b i).val = v := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr y)
  rw [← e,KernelField.vector,TensorProduct.tmul_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul,lieEquiv_tmul,map_smul,map_smul,h]

/-- A finite matrix, with rows indexed by cotangent coordinates. -/
def coneMatrix (p : Null G) (b : Basis ι K (G.model.ad p.val).ker) :
    Matrix G.Index ι K := fun i j =>
  atNull p (SquarePair.forward red (adjCoeff (b j).val (G.coordLift i))) -
    (G.lieBasis.repr (b j).val i)^2

def groupMatrix (q : Invol G) (b : Basis ι K (diffOp q.val).ker) :
    Matrix G.Index ι K := fun i j =>
  involutionEval q.val q.property (SquarePair.backward red (bracketCoeff (b j).val (G.coordLift i)))

theorem cone_matrix [Fintype ι] (p : Null G) (b : Basis ι K (G.model.ad p.val).ker) :
    coneMatrix red p b = 0 ↔ ConeTest red p := by
  constructor
  · intro h v hv
    let E := AlgebraicClosure K
    let z := extendNull red E p
    let u := expPoint (red.extendField E) z
    have hp : Pair (red.extendField E) z u := SquarePair.exponential _ _
    apply (forward_test red hp v).mpr
    apply basis_test b (localAd u.val) LinearMap.id _ v hv
    intro j
    apply coord_ext
    intro i
    apply SquarePair.sq_injective E
    rw [LinearMap.id_apply,← forward_value red hp,vector_eval,← map_pow]
    apply congrArg (algebraMap K E)
    rw [G.coordLift_apply]
    exact sub_eq_zero.mp (congrFun (congrFun h i) j)
  intro h
  apply Matrix.ext
  intro i j
  unfold coneMatrix
  rw [h _ (b j).property,G.coordLift_apply,sub_self]
  rfl

theorem group_matrix [Fintype ι] (q : Invol G) (b : Basis ι K (diffOp q.val).ker) :
    groupMatrix red q b = 0 ↔ GroupTest red q := by
  constructor
  · intro h v hv
    let E := AlgebraicClosure K
    let u := extendGroup E q
    let z := psiPoint (red.extendField E) u
    have hp : Pair (red.extendField E) z u := SquarePair.logarithm _ _
    apply (backward_test red hp v).mpr
    apply basis_test b ((G.extendField E).model.ad z.val) 0 _ v ((Rep.mem_diff_kernel _ _).mpr hv)
    intro j
    apply coord_ext
    intro i
    apply SquarePair.sq_injective E
    have he : involutionEval q.val q.property
        (SquarePair.backward red (bracketCoeff (b j).val (G.coordLift i))) = 0 :=
      congrFun (congrFun h i) j
    rw [← backward_value red hp,he,map_zero]
    exact (zero_pow (show 2 ≠ (0:ℕ) by decide)).symm
  intro h
  apply Matrix.ext
  intro i j
  exact h _ ((Rep.mem_diff_kernel _ _).mp (b j).property) _

end
end PhaseTwo.OrbitFieldStabilizer
