import PhaseTwo.OrbitFieldStabilizerMatrixDefect

/-! # The two ground matrices give the same geometric codimension -/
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
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {p p' : Null G} {q q' : Invol G} {g : G.Point K}

theorem common_move (hp : localAd g p.val = p'.val) (hq : g * q.val * g⁻¹ = q'.val) :
    (commonKernel p q).map (localAd g) = commonKernel p' q' := by
  have h (v : G.lie) : G.model.ad p'.val (localAd g v) = localAd g (G.model.ad p.val v) := by
    rw [← hp,localAd_ad]
  have k (v : G.lie) : localAd q'.val (localAd g v) = localAd g (localAd q.val v) := by
    rw [← localAd_mul,← hq,inv_mul_cancel_right,localAd_mul]
  have i : Function.Injective (localAd g) := (localAdEquiv g).injective
  have he (v : G.lie) : v ∈ commonKernel p q ↔ localAd g v ∈ commonKernel p' q' := by
    rw [commonKernel,commonKernel,Submodule.mem_inf,Submodule.mem_inf,
      Rep.mem_diff_kernel,Rep.mem_diff_kernel,LinearMap.mem_ker,LinearMap.mem_ker,h,k,
      i.eq_iff,map_eq_zero_iff _ i]
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (he _).mp hv
  intro hw
  obtain ⟨v,hv⟩ := (localAdEquiv g).surjective w
  change localAd g v = w at hv
  exact ⟨v,(he _).mpr (hv.symm ▸ hw),hv⟩

theorem common_dimension (hp : localAd g p.val = p'.val) (hq : g * q.val * g⁻¹ = q'.val) :
    finrank K (commonKernel p' q') = finrank K (commonKernel p q) := by
  rw [← common_move hp hq]
  exact LinearEquiv.finrank_map_eq (localAdEquiv g) _

theorem matrix_compare (h : Match red p q) (b : Basis ι K (G.model.ad p.val).ker)
    (c : Basis κ K (diffOp q.val).ker) :
    (coneMatrix red p b).rank = (groupMatrix red q c).rank := by
  let L := AlgebraicClosure K
  let z := extendNull red L p
  let w := extendGroup L q
  let y := expPoint (red.extendField L) z
  obtain ⟨u,hq,_⟩ := conjugate_reductions red h L
  let x := tr z u⁻¹
  have hp : Pair (red.extendField L) z y := SquarePair.exponential _ _
  have hf : Pair (red.extendField L) x w := by
    apply (LineField.exp_iff _ _ _).mp
    apply Subtype.ext
    rw [show x = tr z u⁻¹ from rfl,LineField.exp_equivariant,LineField.exp_closed,inv_inv]
    exact hq
  have hd : finrank L (commonKernel x w) = finrank L (commonKernel z y) :=
    common_dimension (g := u⁻¹) rfl (by rw [inv_inv];exact hq)
  have he := group_defect red hf c
  rw [hd,← matched_kernels red h] at he
  exact Nat.add_right_cancel ((cone_defect red hp b).trans he.symm)

theorem matrix_zero (p : Null G) (b : Basis ι K (G.model.ad p.val).ker) :
    (coneMatrix red p b).rank = 0 ↔ ConeTest red p := by
  constructor
  · intro h
    let L := AlgebraicClosure K
    let z := extendNull red L p
    let y := expPoint (red.extendField L) z
    have hp : Pair (red.extendField L) z y := SquarePair.exponential _ _
    have he := cone_defect red hp b
    rw [h,zero_add] at he
    let := (G.extendField L).finite_lie
    have hd : finrank L ((G.extendField L).model.ad z.val).ker =
        finrank L (commonKernel z y) := by
      rw [he,vector_null,ad_dimension]
    have ht := Submodule.eq_of_le_of_finrank_le (show commonKernel z y ≤
      ((G.extendField L).model.ad z.val).ker from inf_le_left) hd.le
    exact (cone_test red hp).mpr ((fixes_iff_le _ _).mpr (ht.ge.trans inf_le_right))
  intro h
  rw [(cone_matrix red p b).mpr h,Matrix.rank_zero]

theorem group_zero (q : Invol G) (c : Basis κ K (diffOp q.val).ker) :
    (groupMatrix red q c).rank = 0 ↔ GroupTest red q := by
  constructor
  · intro h
    let L := AlgebraicClosure K
    let w := extendGroup L q
    let x := psiPoint (red.extendField L) w
    have hp : Pair (red.extendField L) x w := SquarePair.logarithm _ _
    have he := group_defect red hp c
    rw [h,zero_add] at he
    let := (G.extendField L).finite_lie
    have hd : finrank L (diffOp w.val).ker = finrank L (commonKernel x w) :=
      (Ad_dimension L q.val).trans he.symm
    have ht := Submodule.eq_of_le_of_finrank_le (show commonKernel x w ≤
      (diffOp w.val).ker from inf_le_right) hd.le
    exact (group_test red hp).mpr ((fixes_reverse _ hp).mpr (ht.ge.trans inf_le_left))
  intro h
  rw [(group_matrix red q c).mpr h,Matrix.rank_zero]

end
end PhaseTwo.OrbitFieldStabilizer
