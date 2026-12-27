import CharTwo.SymbolFlip

/-!
# Self-dual and exchanged summands in one layer

The exchanged summands are grouped into two vector spaces exchanged
by inversion, with the second identified with the first by inversion
itself. Projection onto the individual self-dual factors gives the
explicit Tate equivalence used to test the highest vectors.
-/
namespace CharTwo.Symbol.Flip
open Frontier.Tate
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable (K : Type) [Field K] {I : Type} (M : I → Type)
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] (E : Type)

abbrev Blocks := (∀ i, M i ⊗[K] M i) × E × E

variable [AddCommGroup E] [Module K E]

/-- Flip on each self-dual block and exchange on the remainder. -/
def swap : Blocks K M E →ₗ[K] Blocks K M E where
  toFun x := (fun i => flip K (M i) (x.1 i),x.2.2,x.2.1)
  map_add' x y := Prod.ext (funext fun i => map_add _ (x.1 i) (y.1 i)) rfl
  map_smul' c x := Prod.ext (funext fun i => map_smul _ c (x.1 i)) rfl

theorem involutive : Function.Involutive (swap K M E) := by
  intro x
  refine Prod.ext (funext fun i => ?_) rfl
  change flip K (M i) (flip K (M i) (x.1 i)) = x.1 i
  exact (TensorProduct.comm K (M i) (M i)).symm_apply_apply _

def coordinate (i : I) : Blocks K M E →ₗ[K] M i ⊗[K] M i :=
  (LinearMap.proj i).comp (LinearMap.fst _ _ _)

def classes : H (swap K M E) →ₗ[K] ∀ i, H (flip K (M i)) :=
  LinearMap.pi fun i => push (coordinate K M E i) (t := flip K (M i)) (s := swap K M E)
    fun _ => rfl

theorem classes_apply (x : fixed (swap K M E)) (i : I)
    (y : fixed (flip K (M i))) (h : x.val.1 i = y.val) :
    classes K M E (cls _ x) i = cls _ y :=
  push_induces (coordinate K M E i) (fun _ => rfl) x y h

theorem classes_bijective : Function.Bijective (classes K M E) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨x,rfl⟩ := cls_surjective _ z
    intro h
    have hnorm : ∀ i, ∃ y, y + flip K (M i) y = x.val.1 i := by
      intro i
      let xi : fixed (flip K (M i)) := ⟨x.val.1 i,
        congrArg (fun a : Blocks K M E => a.1 i) (fixed_eq x)⟩
      apply (cls_zero _ xi).mp
      exact (classes_apply K M E x i xi rfl).symm.trans (congrFun h i)
    obtain ⟨y,hy⟩ := Classical.axiomOfChoice hnorm
    have he : x.val.2.1 = x.val.2.2 :=
      congrArg (fun a : Blocks K M E => a.2.2) (fixed_eq x)
    apply (cls_zero _ x).mpr
    exact ⟨(y,x.val.2.1,0),Prod.ext (funext hy)
      (Prod.ext (add_zero _) ((zero_add _).trans he))⟩
  · intro z
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice (fun i => cls_surjective (flip K (M i)) (z i))
    let y : fixed (swap K M E) :=
      ⟨(fun i => (x i).val,0,0),Prod.ext (funext fun i => fixed_eq (x i)) rfl⟩
    exact ⟨cls _ y, funext fun i => (classes_apply K M E y i (x i) rfl).trans (hx i)⟩

def classesEquiv : H (swap K M E) ≃ₗ[K] ∀ i, H (flip K (M i)) :=
  LinearEquiv.ofBijective (classes K M E) (classes_bijective K M E)

theorem size [Fintype I] [CharP K 2] [∀ i, Module.Finite K (M i)] :
    Module.Finite K (H (swap K M E)) ∧
      Module.finrank K (H (swap K M E)) = ∑ i, Module.finrank K (M i) := by
  let : ∀ i, Module.Finite K (H (flip K (M i))) := by
    intro i
    obtain ⟨D,_⟩ := diagonal_equiv (Module.finBasis K (M i))
    exact Module.Finite.of_injective D.toLinearMap D.injective
  let F := classesEquiv K M E
  refine ⟨Module.Finite.of_injective F.toLinearMap F.injective, ?_⟩
  rw [F.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => rank K (M i)

end
end CharTwo.Symbol.Flip
