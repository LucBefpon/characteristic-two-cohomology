import CharTwo.SymbolPGLCoordinates

/-!
# The full scheme μ₂ detects exactly the even coordinate subalgebra

The linear coefficient of scaling by 1+ε extracts the odd summand.
The test algebra is the ring of dual numbers over the whole coordinate
ring of SL₂. This argument also detects infinitesimal central elements.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest Symbol.Jets Polynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] SL2.coord_char

def centerScale : A K →ₐ[K] Trunc (A K) 2 := by
  let t := 1 + epsilon (A K)
  let f := algebraMap (A K) (Trunc (A K) 2)
  have ht : t*t = 1 := by
    rw [← pow_two,show t=1+epsilon (A K) from rfl,AffineGroup.add_sq K,
      one_pow,pow_two (epsilon (A K)),epsilon_square,add_zero]
  refine SL2.evaluate K (SL2.matrix (t*f (SL2.a K)) (t*f (SL2.b K)) (t*f (SL2.c K))
    (t*f (SL2.e K)) ?_)
  rw [mul_mul_mul_comm t (f (SL2.a K)),mul_mul_mul_comm t (f (SL2.b K)),
    ht,one_mul,one_mul,←map_mul,←map_mul,←map_sub,SL2.det_relation,map_one]

theorem scale_entry (i : I) :
    centerScale K (x K i) = (1+epsilon (A K))*algebraMap (A K) (Trunc (A K) 2) (x K i) := by
  obtain ⟨i,j⟩ := i
  rw [centerScale,x,SL2.eval_entry]
  fin_cases i <;> fin_cases j <;> rfl

theorem scale_cut (i : I) :
    centerScale K (x K i) = cut K 2 (C (x K i) + X*C (x K i)) := by
  rw [scale_entry,add_mul,one_mul,map_add,map_mul]
  rfl

theorem scale_origin (z : A K) : origin K (A K) (centerScale K z) = z := by
  have he : (origin K (A K)).comp (centerScale K) = AlgHom.id K (A K) := by
    apply SL2.hom_ext
    intro i j
    change origin K (A K) (centerScale K (x K (i,j))) = x K (i,j)
    rw [scale_cut,DualTest.origin_cut,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
  exact DFunLike.congr_fun he z

def odd : A K →ₗ[K] A K := (DualTest.slope K (A K)).comp (centerScale K).toLinearMap

theorem odd_x (i : I) : odd K (x K i) = x K i := by
  change DualTest.slope K (A K) (centerScale K (x K i)) = _
  rw [scale_cut,slope_cut,coeff_add,coeff_X_mul,coeff_C_zero,coeff_C,ite_eq_right one_ne_zero,zero_add]

theorem odd_mul (z w : A K) : odd K (z*w) = z * odd K w + w * odd K z := by
  change DualTest.slope K (A K) (centerScale K (z*w)) = _
  rw [map_mul,DualTest.slope_mul,scale_origin,scale_origin]
  rfl

theorem odd_scalar (r : K) : odd K (algebraMap K (A K) r) = 0 := by
  have h : odd K 1 = 0 := by
    have h := odd_mul K 1 1
    rwa [one_mul,one_mul,twice K] at h
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h,smul_zero]

theorem odd_even (z : B K) : odd K (incl K z) = 0 := by
  induction z using q_induction K with
  | gen i j => rw [incl_q,odd_mul,odd_x,odd_x,mul_comm (x K j),twice K]
  | scalar r => rw [AlgHom.commutes,odd_scalar]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul a b ha hb => rw [map_mul,odd_mul,ha,hb,mul_zero,mul_zero,add_zero]

theorem decompose (z : A K) :
    z - odd K z ∈ even K ∧ ∀ i, odd K z * x K i ∈ even K := by
  induction z using x_induction K with
  | scalar r =>
    rw [odd_scalar,sub_zero]
    exact ⟨(even K).algebraMap_mem _,fun i => by rw [zero_mul]; exact (even K).zero_mem⟩
  | add z w hz hw =>
    rw [map_add,add_sub_add_comm]
    exact ⟨(even K).add_mem hz.1 hw.1,fun i => by
      rw [add_mul]; exact (even K).add_mem (hz.2 i) (hw.2 i)⟩
  | mul z i hz =>
    have h : odd K (z * x K i) = (z - odd K z) * x K i := by
      rw [odd_mul,odd_x,CharTwo.sub_eq_add,add_mul,mul_comm (odd K z)]
    rw [h,sub_mul,sub_sub_cancel]
    refine ⟨hz.2 i,fun j => ?_⟩
    rw [←sub_mul,mul_assoc]
    exact (even K).mul_mem hz.1 (q_mem K i j)

theorem mem_even (z : A K) : z ∈ even K ↔ odd K z = 0 := by
  refine ⟨fun hz => odd_even K ⟨z,hz⟩,fun hz => ?_⟩
  have h := (decompose K z).1
  rwa [hz,sub_zero] at h

/-- Invariance under scaling a determinant-one matrix by any scalar
whose square is one, over all test algebras. -/
def CentralInvariant (z : A K) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (f g : A K →ₐ[K] R) (t : R), t^2 = 1 →
    (∀ i, g (x K i) = t * f (x K i)) → g z = f z

theorem central_invariant_iff (z : A K) : CentralInvariant K z ↔ z ∈ even K := by
  constructor
  · intro hz
    apply (mem_even K z).mpr
    let f : A K →ₐ[K] Trunc (A K) 2 :=
      IsScalarTower.toAlgHom K (A K) (Trunc (A K) 2)
    have he := hz _ f (centerScale K) (1 + epsilon (A K))
      (by rw [AffineGroup.add_sq K,one_pow,pow_two (epsilon (A K)),epsilon_square,add_zero]) (scale_entry K)
    change DualTest.slope K (A K) (centerScale K z) = 0
    rw [he]
    change DualTest.slope K (A K) (cut K 2 (C z)) = 0
    rw [slope_cut,coeff_C,ite_eq_right one_ne_zero]
  · intro hz R _ _ f g t ht h
    have he : g.comp (incl K) = f.comp (incl K) := by
      apply hom_ext
      intro i j
      rw [AlgHom.comp_apply,AlgHom.comp_apply,incl_q,map_mul,map_mul,h,h,
        mul_mul_mul_comm,←pow_two,ht,one_mul]
    exact DFunLike.congr_fun he ⟨z,hz⟩

end
end CharTwo.PGL2
