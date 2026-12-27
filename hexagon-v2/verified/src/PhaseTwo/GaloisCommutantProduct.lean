import PhaseTwo.GaloisCommutantDegree

/-! # Compatible families as the unrestricted product of the label fields -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [FiniteDimensional K E]

def evaluateLabels : s.coefficients →ₐ[K] (∀ a : s.Index, s.field (s.choose a)) where
  toFun c a := s.labelValue c (s.choose a)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem evaluateLabels_apply (c : s.coefficients) (a : s.Index) :
    (s.evaluateLabels c a).val = c.val (s.choose a) := rfl

theorem evaluateLabels_injective : Function.Injective s.evaluateLabels := by
  intro c b h
  apply Subtype.ext
  funext i
  have he : c.val (s.choose (s.index i)) = b.val (s.choose (s.index i)) :=
    congrArg Subtype.val (congrFun h (s.index i))
  have hi := s.between_apply (s.index_choose (s.index i))
  exact (congrArg c.val hi.symm).trans (((c.property _ _).trans (congrArg _ he)).trans
    ((b.property _ _).symm.trans (congrArg b.val hi)))

def extendLabels (f : ∀ a : s.Index, s.field (s.choose a)) (i : I) : E :=
  s.between (s.index_choose (s.index i)) (f (s.index i)).val

theorem extendLabels_apply (f : ∀ a : s.Index, s.field (s.choose a))
    {a : s.Index} {i : I} {σ : E ≃ₐ[K] E} (h : s.move σ (s.choose a) = i) :
    s.extendLabels f i = σ (f a).val := by
  have ha : s.index i = a := by rw [← h,s.index_move,s.index_choose]
  subst a
  exact s.field_equal ((s.between_apply (s.index_choose (s.index i))).trans h.symm) _

theorem extendLabels_mem (f : ∀ a : s.Index, s.field (s.choose a)) :
    s.extendLabels f ∈ s.coefficients := by
  intro σ i
  let τ := s.between (s.index_choose (s.index i))
  have ht : s.move τ (s.choose (s.index i)) = i := s.between_apply _
  have h : s.move (σ * τ) (s.choose (s.index i)) = s.move σ i := by rw [s.move_mul,ht]
  rw [s.extendLabels_apply f h,s.extendLabels_apply f ht,AlgEquiv.mul_apply]

theorem evaluateLabels_surjective : Function.Surjective s.evaluateLabels := by
  intro f
  refine ⟨⟨s.extendLabels f,s.extendLabels_mem f⟩,funext fun a => Subtype.ext ?_⟩
  exact s.extendLabels_apply f (a := a) (s.move_one _)

def labelEquiv : s.coefficients ≃ₐ[K] (∀ a : s.Index, s.field (s.choose a)) :=
  AlgEquiv.ofBijective s.evaluateLabels ⟨s.evaluateLabels_injective,s.evaluateLabels_surjective⟩

theorem labelEquiv_apply (c : s.coefficients) (a : s.Index) :
    (s.labelEquiv c a).val = c.val (s.choose a) := rfl

theorem labelEquiv_symm (f : ∀ a : s.Index, s.field (s.choose a)) (i : I) :
    (s.labelEquiv.symm f).val i = s.extendLabels f i := by
  have h : s.labelEquiv ⟨s.extendLabels f,s.extendLabels_mem f⟩ = f :=
    funext fun a => Subtype.ext (s.extendLabels_apply f (a := a) (s.move_one _))
  exact congrArg (fun c => c.val i) ((s.labelEquiv.symm_apply_eq).mpr h.symm)

end
end PhaseTwo.GaloisBlock.System
