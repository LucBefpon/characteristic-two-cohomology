import PhaseTwo.ManuscriptVolumeKernel

/-!
# Computing the scaling weight on Jacobian multiples of squarefree products
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
variable {B R k : Type} [CommRing B] [CommRing R] [Algebra B R] [Field k]
    [Algebra k B] [Algebra k R] [IsScalarTower k B R]
    {α : R →ₐ[k] R} {β : B ≃ₐ[k] B}
    {J : (ι → R) → R} {x : ι → R} {t : R →ₗ[B] B}

def Compatible (α : R →ₐ[k] R) (β : B ≃ₐ[k] B) : Prop :=
  ∀ b : B, α (algebraMap B R b) = algebraMap B R (β b)

omit [IsScalarTower k B R] in
theorem Compatible.compare (h : Compatible α β) (t : R →ₗ[B] B)
    (c : k) : ∃ g : R →ₗ[B] B, ∀ a, g a = 0 ↔ t (α a) = c • β (t a) := by
  let g : R →ₗ[B] B :=
    { toFun := fun a => β.symm (t (α a))
      map_add' := fun _ _ => by rw [map_add,map_add,map_add]
      map_smul' := fun b a => by
        rw [Algebra.smul_def,map_mul,h,← Algebra.smul_def,map_smul,smul_eq_mul,map_mul,
          AlgEquiv.symm_apply_apply];rfl }
  refine ⟨g - c • t,fun a => ?_⟩
  rw [LinearMap.sub_apply,sub_eq_zero,LinearMap.smul_apply,← β.injective.eq_iff]
  change β (β.symm _) = _ ↔ _
  rw [AlgEquiv.apply_symm_apply,map_smul]

theorem scaled {p : k} (hs : ∀ i, α (x i) = p • x i) (I : Finset ι) :
    α (∏ i ∈ I, x i) = p ^ I.card • ∏ i ∈ I, x i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,map_mul,hs,ih,smul_mul_assoc,mul_smul_comm,smul_smul,
      Finset.card_insert_of_notMem hi,pow_succ']

variable [Fintype ι]

theorem scales_on_test [Algebra R E] [IsFractionRing R E] [Algebra B E]
    [IsScalarTower B R E] [Algebra B K] [IsScalarTower B K E] [IsFractionRing B K]
    {f : Frames K E J} (hs : Squares B R) (hx : J x ≠ 0)
    (he : ∀ a, algebraMap B E (t a) = f.localTrace x (algebraMap R E a))
    (h : Compatible α β) {p l c : k} (hu : ∀ i, α (x i) = p • x i)
    (hv : α (J x) = l • J x) (hc : c*l = p ^ Fintype.card ι) (I : Finset ι) :
    t (α (J x * ∏ i ∈ I, x i)) = c • β (t (J x * ∏ i ∈ I, x i)) := by
  have hi : Function.Injective (algebraMap B R) := by
    intro a b hab
    apply base_inj (K := K) (E := E)
    rw [IsScalarTower.algebraMap_apply B R E,IsScalarTower.algebraMap_apply B R E,hab]
  have hs' (z : k) (r : R) : t (z • r) = z • t r := by
    rw [←IsScalarTower.algebraMap_smul B z r,map_smul,IsScalarTower.algebraMap_smul]
  let i := IsScalarTower.toAlgHom k B R
  rw [map_mul,hv,scaled hu,smul_mul_assoc,mul_smul_comm,hs',hs']
  apply hi
  change i _ = i _
  rw [map_smul,map_smul,map_smul]
  change l • p ^ I.card • algebraMap B R (t _) = c • algebraMap B R (β (t _))
  rw [←h,top_test hs hx he]
  split
  next hh =>
    subst I
    rw [Finset.card_univ,←hc,map_pow,hv,smul_pow,smul_smul,smul_smul]
    congr 1
    ring
  rw [map_zero,smul_zero,smul_zero,smul_zero]

end
end PhaseTwo.ManuscriptVolume
