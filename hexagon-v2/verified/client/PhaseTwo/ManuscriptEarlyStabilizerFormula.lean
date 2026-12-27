import PhaseTwo.ManuscriptEarlyStabilizerAction

/-! # Universal adjoint formula along the two factors in Lemma 2.2 -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem torus_action {a : F.P} {v : G.lie} (hv : F.T.Weight a v)
    (t : (Hull.scheme F.T.τ.range).Point R) :
    action ((Hull.incl _).point t) (G.scalarLie R v) =
      t.eval (F.T.characterCoord a) • G.scalarLie R v := by
  ext b
  let S := Hull.Coord F.T.τ.range
  let y := (Hull.incl _).point (Hull.scheme F.T.τ.range).generic
  have h : action y (G.scalarLie S v) b = F.T.characterCoord a * algebraMap K S (v.val.lin b) := by
    apply F.T.coord_ext
    intro s
    rw [action_extend,map_mul,F.T.chartPoint_eval,AlgHom.commutes,Algebra.algebraMap_self_apply]
    change action (F.T.τ s) (G.scalarLie K v) b = _
    rw [action_field,hv,scalar_eval,Algebra.algebraMap_self_apply]
    rfl
  have ht := congrArg t.eval h
  rw [action_extend,map_mul,AlgHom.commutes] at ht
  exact ht

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (r : d.CascadeParameters)
include red

theorem upper_action (c : ↥d.cascade → R) (i : ↥d.cascade) :
    action (upper r c) (G.scalarLie R (r.E i)) =
      G.scalarLie R (r.E i) + c i • G.scalarLie R (r.root i).corootTangent +
        c i ^ 2 • G.scalarLie R (r.root i).plus.vector := by
  ext b
  let S := MvPolynomial (↥d.cascade) K
  let X : ↥d.cascade → S := MvPolynomial.X
  have h : action (upper r X) (G.scalarLie S (r.E i)) b =
      algebraMap K S ((r.E i).val.lin b) +
      X i * algebraMap K S ((r.root i).corootTangent.val.lin b) +
      X i ^ 2 * algebraMap K S ((r.root i).plus.vector.val.lin b) := by
    rw [← sub_eq_zero]
    apply Highest.mvPolynomial_eq_zero_of_aeval
    intro u
    rw [map_sub,sub_eq_zero,action_extend,upper_map,action_field,upper_field red]
    simp only [S,X,MvPolynomial.aeval_X,map_add,map_mul,map_pow,AlgHom.commutes,
      scalar_eval,Algebra.algebraMap_self_apply,Submodule.coe_add,Dual.lin_add,
      LinearMap.add_apply,Submodule.coe_smul,Dual.lin_smul,LinearMap.smul_apply,smul_eq_mul]
  have hc := congrArg (MvPolynomial.aeval c) h
  rw [action_extend,upper_map] at hc
  simp only [S,X,MvPolynomial.aeval_X,map_add,map_mul,map_pow,AlgHom.commutes] at hc
  exact hc

theorem upper_torus_action (c : ↥d.cascade → R) (t : (Hull.scheme F.T.τ.range).Point R) :
    action (upper r c * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i)) =
    ∑ i, t.eval (F.T.characterCoord (-i.val)) •
      (G.scalarLie R (r.E i) + c i • G.scalarLie R (r.root i).corootTangent +
        c i ^ 2 • G.scalarLie R (r.root i).plus.vector) := by
  change action _ (scalar R (∑ i, r.E i)) = _
  rw [action_mul,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change action _ (action _ (G.scalarLie R (r.E i))) = _
  rw [torus_action ((r.negative red i).2),map_smul,upper_action red]

end
end PhaseTwo.Manuscript.Stabilizer
