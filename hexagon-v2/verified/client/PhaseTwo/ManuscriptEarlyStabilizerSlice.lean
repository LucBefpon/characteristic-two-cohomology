import PhaseTwo.ManuscriptEarlyStabilizerRows

/-! # Linear slices of the universal adjoint formula -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (r : d.CascadeParameters)

def phase (t : (Hull.scheme F.T.τ.range).Point R) (i : ↥d.cascade) : R :=
  t.eval (F.T.characterCoord (-i.val))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem slice_mul (ℓ : Module.Dual K R) (q : R) (k : K) :
    ℓ (q * algebraMap K R k) = ℓ q * k := by
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

include red

theorem row_slice (c : ↥d.cascade → R) (t : (Hull.scheme F.T.τ.range).Point R)
    (ℓ : Module.Dual K R) (a : A) :
    ℓ (action (upper r c * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i)) a -
       G.scalarLie R (∑ i, r.E i) a) =
      (row r (fun i => ℓ (phase (d := d) t i - 1)) (fun i => ℓ (phase (d := d) t i * c i))
        (fun i => ℓ (phase (d := d) t i * c i ^ 2))).val.lin a := by
  rw [upper_torus_action red,← G.jetCovector_apply a]
  change ℓ (_ - scalar R (∑ i, r.E i) a) = _
  rw [map_sum,LinearMap.sum_apply,LinearMap.sum_apply,← Finset.sum_sub_distrib,
    map_sum,row,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ℓ (_ - G.scalarLie R (r.E i) a) = _
  simp only [phase,LinearMap.smul_apply,LinearMap.add_apply,scalar_eval,smul_eq_mul,
    mul_add,← mul_assoc,G.jetCovector_apply,Submodule.coe_add,Dual.lin_add,Submodule.coe_smul,
    Dual.lin_smul]
  rw [add_sub_right_comm,add_sub_right_comm,← sub_one_mul]
  simp only [map_add,slice_mul]

end
end PhaseTwo.Manuscript.Stabilizer
