import CharTwo.VertexStageDetection
import CharTwo.VertexStageEvaluate

/-!
# The inverse system over a commutative test algebra

The natural restriction map is injective after arbitrary base change
because a single finite stage detects the compatible family.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct
open scoped TensorProduct
set_option autoImplicit false
universe v
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {n : ℕ} {p : ℤ}
    (S : Type v) [CommRing S] [Algebra K S]

def system (U : IndexedAlgebra K R ℤ) (n : ℕ) (p : ℤ) :
    Submodule S (∀ m, S ⊗[K] Module.Dual K (Piece U m n (-p))) where
  carrier := {x | ∀ {m k} (b : m ≤ k), (transition U b n (-p)).dualMap.baseChange S (x k) = x m}
  zero_mem' := fun {_ _} _ => map_zero _
  add_mem' := fun {_ _} hx hy {_ _} b => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx b) (hy b))
  smul_mem' := fun c _ hx {_ _} b => (map_smul _ _ _).trans (congrArg (c • ·) (hx b))

theorem coordinate_change {m k : ℕ} (b : m ≤ k) (x : S ⊗[K] LimitDual U n p) :
    (transition U b n (-p)).dualMap.baseChange S ((coordinate U k n p).baseChange S x) =
      (coordinate U m n p).baseChange S x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul s f => simp only [LinearMap.baseChange_tmul,coordinate_map]

def compare (U : IndexedAlgebra K R ℤ) (n : ℕ) (p : ℤ) :
    S ⊗[K] LimitDual U n p →ₗ[S] system S U n p where
  toFun x := ⟨fun m => (coordinate U m n p).baseChange S x,fun {_ _} b => coordinate_change S b x⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)
  map_smul' c x := Subtype.ext (funext fun _ => map_smul _ c x)

theorem compare_apply (x : S ⊗[K] LimitDual U n p) (m : ℕ) :
    (compare S U n p x).val m = (coordinate U m n p).baseChange S x := rfl

theorem compare_injective (U : IndexedAlgebra K R ℤ) (n : ℕ) (p : ℤ)
    [Module.Finite K (LocalCohomology U n (-p))] : Function.Injective (compare S U n p) := by
  obtain ⟨k,hk⟩ := detection U n p
  let f := coordinate U k n p
  obtain ⟨t,ht⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hk k le_rfl))
  have h : Function.LeftInverse (t.baseChange S) (f.baseChange S) := by
    intro y
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,ht,LinearMap.baseChange_id,
      LinearMap.id_apply]
  exact fun _ _ e => h.injective (congrFun (congrArg Subtype.val e) k)

theorem compare_dual (x : S ⊗[K] Omega U n p) (m : ℕ) :
    (compare S U n p (LinearEquiv.baseChange K S _ _ (dualEquiv U n p) x)).val m =
      (inclusion U m n (-p)).dualMap.baseChange S x := by
  rw [compare_apply]
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul s w => rw [LinearEquiv.baseChange_tmul,LinearMap.baseChange_tmul,coordinate_dual,
      LinearMap.baseChange_tmul]

end
end CharTwo.Canonical.Stage
