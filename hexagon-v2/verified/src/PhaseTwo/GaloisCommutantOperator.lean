import PhaseTwo.GaloisCommutantDefinition

/-! # Diagonal operators for a possibly infinite set of summands -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

def combine (c : I → E) (x : E ⊗[K] R) : E ⊗[K] R :=
  ∑ i ∈ (s.finite x).toFinset, c i • s.pr i x

theorem pr_combine (c : I → E) (x : E ⊗[K] R) (i : I) :
    s.pr i (s.combine c x) = c i • s.pr i x := by
  unfold combine
  rw [map_sum,Finset.sum_eq_single i]
  · rw [map_smul,s.pr_square]
  · intro j _ hj
    rw [map_smul,s.pr_orth hj.symm,smul_zero]
  intro hi
  have hz : s.pr i x = 0 := Classical.byContradiction fun hn =>
    hi ((Set.Finite.mem_toFinset (s.finite x)).mpr hn)
  rw [hz,smul_zero,map_zero]

def operator (c : I → E) : Module.End E (E ⊗[K] R) where
  toFun := s.combine c
  map_add' x y := by
    apply s.separate
    intro i
    rw [s.pr_combine,map_add,map_add,s.pr_combine,s.pr_combine,smul_add]
  map_smul' a x := by
    apply s.separate
    intro i
    rw [s.pr_combine,map_smul,map_smul,s.pr_combine,RingHom.id_apply,smul_comm]

theorem pr_operator (c : I → E) (i : I) :
    (s.pr i).comp (s.operator c) = c i • s.pr i :=
  LinearMap.ext fun x => s.pr_combine c x i

theorem operator_apply (c : I → E) (i : I) (x : E ⊗[K] R) :
    s.pr i (s.operator c x) = c i • s.pr i x := s.pr_combine c x i

theorem operator_injective : Function.Injective s.operator := by
  intro c b h
  funext i
  apply smul_left_injective E (s.nonzero i)
  change c i • s.pr i = b i • s.pr i
  rw [← s.pr_operator,← s.pr_operator,h]

theorem operator_fixed (c : s.coefficients) (σ : E ≃ₐ[K] E) :
    conjugate σ (s.operator c.val) = s.operator c.val := by
  apply s.ext
  intro i
  obtain ⟨j,hj⟩ := (s.permutation σ).surjective i
  change s.move σ j = i at hj
  subst i
  rw [← s.conjugate_pr,← conjugate_comp,s.pr_operator,conjugate_smul,s.conjugate_pr,
    s.pr_operator,c.property]

end
end PhaseTwo.GaloisBlock.System
