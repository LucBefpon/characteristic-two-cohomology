import PhaseTwo.ResidualProductDegreeRank

/-!
# A single variable squaring has fraction field degree two
-/
namespace PhaseTwo.Residual.OpenProduct
noncomputable section
open CharTwo MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K ι : Type} [Field K] {C D : Type} [CommRing C] [CommRing D]
    [Algebra K C] [Algebra K D]

open _root_.PhaseTwo.Chart
variable (K C) [DecidableEq ι]

def squareAt (i : ι) : MvPolynomial ι C →ₐ[K] MvPolynomial ι C :=
  variablePower (AlgHom.id K C) (fun j => if i = j then 2 else 1)

theorem squareAt_C (i : ι) (c : C) :
    squareAt K C i (MvPolynomial.C c) = MvPolynomial.C c :=
  poly_C _ _ _

theorem squareAt_X (i : ι) : squareAt K C i (X i) = (X i)^2 := by
  rw [squareAt,variablePower,poly_X,ite_eq_left rfl]

theorem squareAt_other (i j : ι) (h : i ≠ j) :
    squareAt K C i (X j) = X j := by
  rw [squareAt,variablePower,poly_X,ite_eq_right h,pow_one]

theorem squareAt_span (i : ι) :
    Function.Surjective (fun z : MvPolynomial ι C × MvPolynomial ι C =>
      squareAt K C i z.1 + squareAt K C i z.2 * X i) := by
  intro u
  induction u using MvPolynomial.induction_on with
  | C c => exact ⟨(MvPolynomial.C c,0),by simp only [squareAt_C,map_zero,zero_mul,add_zero]⟩
  | add u v hu hv =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hu
    obtain ⟨⟨z,t⟩,rfl⟩ := hv
    refine ⟨(x+z,y+t),?_⟩
    simp only [map_add,add_mul]
    abel
  | mul_X u j hu =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hu
    by_cases h : i = j
    · subst j
      refine ⟨(y*X i,x),?_⟩
      simp only [map_mul,squareAt_X]
      ring
    refine ⟨(x*X j,y*X j),?_⟩
    simp only [map_mul,squareAt_other K C i j h]
    ring

variable [CharP K 2] [IsDomain C]

theorem squareAt_inj (i : ι) : Function.Injective (squareAt K C i) := by
  apply variablePower_inj (e := AlgHom.id K C) (fun _ _ h => h)
    (m := fun j => if i = j then 1 else 2)
  intro j
  split <;> rfl

theorem squareAt_derivative (i : ι) (u : MvPolynomial ι C) :
    pderiv i (squareAt K C i u) = 0 := by
  let : CharP C 2 := charP_of_injective_algebraMap (algebraMap K C).injective 2
  induction u using MvPolynomial.induction_on with
  | C c => rw [squareAt_C,pderiv_C]
  | add u v hu hv => rw [map_add,map_add,hu,hv,zero_add]
  | mul_X u j hu =>
    rw [map_mul,pderiv_mul,hu,zero_mul,zero_add]
    by_cases h : i = j
    · subst j
      rw [squareAt_X,sq,pderiv_mul,pderiv_X_self,one_mul,mul_one,
        CharTwo.add_self_eq_zero,mul_zero]
    rw [squareAt_other K C i j h,pderiv_X_of_ne (Ne.symm h),mul_zero]

theorem squareAt_two (i : ι) :
    Degree.degree (squareAt K C i).toRingHom (squareAt_inj K C i) = 2 := by
  rw [Degree.degree_eq_rank]
  refine rank_two _ (X i) ⟨?_,squareAt_span K C i⟩
  rintro ⟨x,y⟩ ⟨z,t⟩ h
  change squareAt K C i x + squareAt K C i y * X i =
    squareAt K C i z + squareAt K C i t * X i at h
  have hy := congrArg (pderiv i) h
  simp only [map_add,pderiv_mul,squareAt_derivative,pderiv_X_self,
    zero_mul,mul_one,zero_add] at hy
  have ht := squareAt_inj K C i hy
  subst t
  exact Prod.ext (squareAt_inj K C i (add_right_cancel h)) rfl

end
end PhaseTwo.Residual.OpenProduct

