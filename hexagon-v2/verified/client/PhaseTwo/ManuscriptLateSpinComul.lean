import PhaseTwo.ManuscriptLateSpinModel

/-! # Corollaries 12.4 and 12.5, comultiplication and the square in vector coordinates -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}
open scoped TensorProduct
open Algebra.TensorProduct

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem shift (g : G.Point K) (u : Space n K) :
    quad (M.V.op g u) = quad u + (dot (g.eval ∘ M.w) u)^2 :=
  M.V.shift _ _ (fun i => by rw [← M.sq,map_pow];rfl) u

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem w_product (g h : G.Point K) (a : Slot n) :
    (g*h).eval (M.w a) = h.eval (M.w a) +
      ∑ i, g.eval (M.w i) * h.eval (M.V.mat a i) := by
  apply (frobenius K 2).injective
  rw [frobenius_def,frobenius_def,CharTwo.add_sq,← map_pow,M.sq,M.V.defect_eval,M.V.mul,
    M.shift,← map_pow,M.sq,M.V.defect_eval]
  simp only [dot,Function.comp_apply,M.V.matrix]

theorem w_comul (a : Slot n) :
    G.Δ (M.w a) = (1 : A) ⊗ₜ[K] M.w a + ∑ i, M.w i ⊗ₜ[K] M.V.mat a i := by
  apply M.sep.specialize_ext
  intro y
  apply M.sep
  intro x
  have ht (t : A ⊗[K] A) : x.eval (specialize A y t) = productMap x.eval y.eval t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add,map_add,hs,ht,map_add]
    | tmul a b => rw [specialize_simple,map_smul,smul_eq_mul,mul_comm,productMap_apply_tmul]
  rw [ht,← Point.mul_eval,ht,map_add,map_sum,M.w_product,productMap_apply_tmul,map_one,one_mul]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => (productMap_apply_tmul _ _ _ _).symm)

theorem P_square (x : G.lie) (a b : Slot n) :
    M.P (G.rsq x) a b = ∑ k : Slot n, M.P x a (mate k) * M.P x k b := by
  change (x.val*x.val).lin (M.V.mat (mate b) a) = _
  rw [G.dual_right,Sp.model_comul M.V M.sep]
  simp only [map_sum,CharTwo.slice_tmul,map_smul,smul_eq_mul,P,mate_mate,G.jetCovector_apply]

theorem v_square (x : G.lie) (a : Slot n) :
    M.v (G.rsq x) a = ∑ k : Slot n, M.v x (mate k) * M.P x k a := by
  change (x.val*x.val).lin (M.w (mate a)) = _
  rw [G.dual_right,M.w_comul]
  simp only [map_add,map_sum,CharTwo.slice_tmul,map_smul,smul_eq_mul,v,P,mate_mate,
    G.jetCovector_apply,((mem_lie _).mp x.property).one,zero_mul,zero_add]

omit [IsAlgClosed K] in
theorem ad_val (x y : G.lie) : (G.model.ad x y).val = x.val*y.val+y.val*x.val := by
  have h := G.model.squareMap_add x y
  simp only [G.model_rsq] at h
  apply add_left_cancel (a := x.val*x.val + y.val*y.val)
  have he := congrArg Subtype.val h.symm
  change x.val*x.val+y.val*y.val+(G.model.ad x y).val = (x.val+y.val)*(x.val+y.val) at he
  rw [he,add_mul,mul_add,mul_add]
  abel

theorem P_bracket (x y : G.lie) (a b : Slot n) :
    M.P (G.model.ad x y) a b = ∑ k : Slot n, (M.P x a (mate k) * M.P y k b +
      M.P y a (mate k) * M.P x k b) := by
  rw [P,G.jetCovector_apply,ad_val]
  change (x.val*y.val).lin _ + (y.val*x.val).lin _ = _
  rw [G.dual_right,G.dual_right,Sp.model_comul M.V M.sep]
  simp only [map_sum,CharTwo.slice_tmul,map_smul,smul_eq_mul,P,mate_mate,G.jetCovector_apply,
    Finset.sum_add_distrib]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem mat_one (a b : Slot n) : G.ε (M.V.mat a b) = vec K a b :=
  (M.V.matrix 1 a b).trans (congrFun (M.V.one _) b)

theorem polar_mat (a b : Slot n) :
    polar (M.V.mat a) (M.V.mat b) = algebraMap K A (polar (vec K a) (vec K b)) := by
  apply M.sep
  intro g
  rw [AlgHom.commutes,Algebra.algebraMap_self_apply]
  exact (show g.eval _ = polar (M.V.op g (vec K a)) (M.V.op g (vec K b)) by
    simp only [polar,map_sum,map_add,map_mul,M.V.matrix]).trans (M.V.symplectic g _ _)

theorem P_symm (x : G.lie) (a b : Slot n) : M.P x a b = M.P x b a := by
  have he := congrArg x.val.lin (M.polar_mat (mate b) (mate a))
  have h₀ (t : K) : x.val.lin (algebraMap K A t) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,((mem_lie _).mp x.property).one,smul_zero]
  have h : polar (vec K (mate b)) (jet M.V.mat x (mate a)) +
      polar (vec K (mate a)) (jet M.V.mat x (mate b)) = 0 := by
    rw [h₀] at he
    rw [polar_symm (vec _ (mate a))]
    simp only [polar,jet,← Finset.sum_add_distrib]
    simp only [polar,map_sum,map_add,x.property _ _,M.mat_one] at he
    refine (Finset.sum_congr rfl fun i _ => ?_).trans he
    ring
  rw [polar_vec,polar_vec,mate_mate,mate_mate,← CharTwo.sub_eq_add,sub_eq_zero] at h
  exact h.symm

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
