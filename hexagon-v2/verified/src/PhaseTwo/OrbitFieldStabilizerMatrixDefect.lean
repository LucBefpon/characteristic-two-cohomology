import PhaseTwo.OrbitFieldStabilizerMatrixImage

/-! # Measuring the difference between the two infinitesimal stabilizers -/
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
variable {ι : Type} [Fintype ι]
variable {p : Null G} {q : Invol G} {x : Null (G.extendField L)} {y : Invol (G.extendField L)}

abbrev commonKernel (p : Null G) (q : Invol G) :=
  (G.model.ad p.val).ker ⊓ (diffOp q.val).ker

def coordRead (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    (G.extendField L).lie →ₗ[L] (G.Index → L) where
  toFun v i := v.val.lin (1 ⊗ₜ[K] G.coordLift i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharP L 2] in
theorem coordRead_injective : Function.Injective (coordRead G L) :=
  fun _ _ h => coord_ext (congrFun h)

omit [Fintype ι] [CharP L 2] in
theorem basis_span_over {N : Submodule K G.lie} (b : Basis ι K N) :
    Submodule.span L (Set.range fun i => KernelField.vector L (b i).val) =
      (N.baseChange L).map (lieEquiv G L).toLinearMap := by
  have h := scaled_span (lieEquiv G L) fun i => (b i).val
  rw [basis_span] at h
  exact h.symm

theorem cone_entry (hp : Pair (red.extendField L) (extendNull red L p) y)
    (v : G.lie) (i : G.Index) :
    algebraMap K L (atNull p (SquarePair.forward red (adjCoeff v (G.coordLift i))) -
      (G.lieBasis.repr v i)^2) = (coordRead G L (diffOp y.val (KernelField.vector L v)) i)^2 := by
  rw [map_sub,forward_value red hp,← G.coordLift_apply,map_pow,← vector_eval L,diffOp_apply]
  let w := KernelField.vector L v
  let a := (1:L) ⊗ₜ[K] G.coordLift i
  change ((localAd y.val w).val.lin a)^2 - (w.val.lin a)^2 =
    (w.val.lin a + (localAd y.val w).val.lin a)^2
  rw [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  exact (map_add (frobenius L 2) _ _).symm

theorem cone_defect (hp : Pair (red.extendField L) (extendNull red L p) y)
    (b : Basis ι K (G.model.ad p.val).ker) :
    (coneMatrix red p b).rank + finrank L (commonKernel (extendNull red L p) y) =
      finrank K (G.model.ad p.val).ker := by
  let := (G.extendField L).finite_lie
  have hs : Submodule.span L (Set.range fun i => KernelField.vector L (b i).val) =
      ((G.extendField L).model.ad (extendNull red L p).val).ker := by
    rw [basis_span_over,ad_kernel,vector_null]
  refine (matrix_image (coordRead G L) coordRead_injective (diffOp y.val) _ _ hs
    (coneMatrix red p b) (fun i j => cone_entry red hp (b j).val i)).trans ?_
  rw [vector_null,ad_dimension]

theorem group_defect (hp : Pair (red.extendField L) x (extendGroup L q))
    (b : Basis ι K (diffOp q.val).ker) :
    (groupMatrix red q b).rank + finrank L (commonKernel x (extendGroup L q)) =
      finrank K (diffOp q.val).ker := by
  let := (G.extendField L).finite_lie
  have hs : Submodule.span L (Set.range fun i => KernelField.vector L (b i).val) =
      (diffOp (extendGroup L q).val).ker := by
    rw [basis_span_over,Ad_kernel]
    rfl
  rw [commonKernel,inf_comm]
  exact (matrix_image (coordRead G L) coordRead_injective ((G.extendField L).model.ad x.val) _ _ hs
    (groupMatrix red q b) (fun i j => backward_value red hp (b j).val (G.coordLift i))).trans
      (Ad_dimension L q.val)

end
end PhaseTwo.OrbitFieldStabilizer
