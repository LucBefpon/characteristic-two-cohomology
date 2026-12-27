import CharTwo.VertexDirectAction
import CharTwo.SymbolCanonicalDual

/-!
# The graded dual as compatible families on Ext

The degree p part uses the inverse system of dual Ext groups of internal
degree -p. Multiplication and the contragredient action are defined at
each finite stage and agree with the canonical module operations.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m n : ℕ} {i j p : ℤ}

abbrev LimitDual (U : IndexedAlgebra K R ℤ) (n : ℕ) (p : ℤ) := Cocone U n (-p) K

def dualEquiv (U : IndexedAlgebra K R ℤ) (n : ℕ) (p : ℤ) :
    Omega U n p ≃ₗ[K] LimitDual U n p := universal U n (-p) K

theorem dualEquiv_apply (w : Omega U n p) (x : Piece U m n (-p)) :
    (dualEquiv U n p w).val m x = w (inclusion U m n (-p) x) := rfl

def limitMul (a : U.space i) (w : LimitDual U n p) : LimitDual U n (i+p) :=
  ⟨fun k => (w.val k).comp (multiply k n a (by omega : i + -(i+p) = -p)),
    fun {k l} h x => by
      rw [LinearMap.comp_apply,←transition_mul,w.property h,LinearMap.comp_apply]⟩

theorem dualEquiv_mul (a : U.space i) (w : Omega U n p) :
    dualEquiv U n (i+p) (omegaMul a w) = limitMul a (dualEquiv U n p w) := by
  apply Subtype.ext
  refine funext fun k => LinearMap.ext fun x => ?_
  let e : i + -(i+p) = -p := by omega
  exact congrArg w (inclusion_mul a e x).symm

def Cyclic (w : LimitDual U n p) : Prop :=
  ∀ i : ℤ, Function.Bijective (fun a : U.space i => limitMul a w)

theorem cyclic_iff (w : Omega U n p) : Cyclic (dualEquiv U n p w) ↔ Generates w := by
  have eq (i : ℤ) : (fun a : U.space i => limitMul a (dualEquiv U n p w)) =
      (dualEquiv U n (i+p)) ∘ (fun a : U.space i => omegaMul a w) :=
    funext fun a => (dualEquiv_mul a w).symm
  unfold Cyclic Generates
  apply forall_congr'
  intro i
  rw [eq]
  let e := dualEquiv U n (i+p)
  refine ⟨fun h => ⟨fun _ _ he => h.1 (congrArg e he),fun y => ?_⟩,fun h => e.bijective.comp h⟩
  obtain ⟨a,ha⟩ := h.2 (e y)
  exact ⟨a,e.injective ha⟩

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} (h : Graded U X)

def limitAction (n : ℕ) (p : ℤ) : G.Point K →* Module.End K (LimitDual U n p) where
  toFun g := {
    toFun w := ⟨fun k => (w.val k).comp (act h k n (-p) g⁻¹),fun {k l} e x => by
      rw [LinearMap.comp_apply,←transition_act,w.property e,LinearMap.comp_apply]⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun w => Subtype.ext (funext fun k => LinearMap.ext fun x => by
    change w.val k (act h k n (-p) (1 : G.Point K)⁻¹ x) = w.val k x
    rw [inv_one,map_one,one_apply_eq_self])
  map_mul' a b := LinearMap.ext fun w => Subtype.ext (funext fun k => LinearMap.ext fun x => by
    change w.val k (act h k n (-p) (a*b)⁻¹ x) =
      w.val k (act h k n (-p) b⁻¹ (act h k n (-p) a⁻¹ x))
    rw [mul_inv_rev,map_mul,mul_apply_eq_comp])

theorem dualEquiv_action (g : G.Point K) (w : Omega U n p) :
    dualEquiv U n p (h.omegaAction n p g w) = limitAction h n p g (dualEquiv U n p w) := by
  apply Subtype.ext
  refine funext fun k => LinearMap.ext fun x => ?_
  exact congrArg w (inclusion_act h g⁻¹ x).symm

def Shift (n : ℕ) (p : ℤ) : Prop :=
  ∃ w : LimitDual U n p, Cyclic w ∧ ∀ g, limitAction h n p g w = w

theorem shift_iff (n : ℕ) (p : ℤ) : Shift h n p ↔ h.FixedGenerator n p := by
  constructor
  · rintro ⟨w,hw,hg⟩
    obtain ⟨z,rfl⟩ := (dualEquiv U n p).surjective w
    refine ⟨z,(cyclic_iff z).mp hw,fun g => (dualEquiv U n p).injective ?_⟩
    rw [dualEquiv_action,hg]
  rintro ⟨z,hz,hg⟩
  refine ⟨dualEquiv U n p z,(cyclic_iff z).mpr hz,fun g => ?_⟩
  rw [← dualEquiv_action,hg]

end
end CharTwo.Canonical.Direct
