import CharTwo.CanonicalLocal
import CharTwo.AffineAction

/-!
# Group action on the canonical module

Apply the algebra automorphism to values of coinduced cochains and
its inverse to every argument. This preserves the resolution, internal
degree and torsion, hence descends to local cohomology. The action on
the graded dual is contragredient.
-/
namespace CharTwo.Canonical
open Bar
noncomputable section
set_option autoImplicit false
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} (X : G.AlgebraAction R)

theorem act_inv_apply (g : G.Point K) (a : R) : X.act g (X.act g⁻¹ a) = a := by
  rw [← AlgHom.comp_apply, ← X.act_mul, mul_inv_cancel, X.act_one]
  rfl

def action (g : G.Point K) : (n : ℕ) → Module.End K (I K R n)
  | 0 => (X.act g).toLinearMap
  | n+1 => {
      toFun x := Coind.ofLin ((action g n).comp ((atArg K R n x).comp (X.act g⁻¹).toLinearMap))
      map_add' := fun x y => by
        apply ext
        intro a
        exact map_add (action g n) (atArg K R n x (X.act g⁻¹ a)) (atArg K R n y (X.act g⁻¹ a))
      map_smul' := fun c x => by
        apply ext
        intro a
        exact map_smul (action g n) c (atArg K R n x (X.act g⁻¹ a)) }

theorem action_zero (g : G.Point K) (x : R) : action X g 0 x = X.act g x := rfl

theorem action_at (g : G.Point K) (n : ℕ) (x : I K R (n+1)) (a : R) :
    atArg K R n (action X g (n+1) x) a =
      action X g n (atArg K R n x (X.act g⁻¹ a)) := rfl

theorem action_one (n : ℕ) (x : I K R n) : action X 1 n x = x := by
  induction n with
  | zero => change (X.act 1) x = _; rw [X.act_one]; rfl
  | succ n ih =>
    apply ext
    intro a
    rw [action_at, ih, inv_one, X.act_one]
    rfl

theorem action_mul (g h : G.Point K) (n : ℕ) (x : I K R n) :
    action X (g*h) n x = action X g n (action X h n x) := by
  induction n with
  | zero => exact DFunLike.congr_fun (X.act_mul g h) x
  | succ n ih =>
    apply ext
    intro a
    rw [action_at, action_at, action_at, ih, mul_inv_rev, X.act_mul, AlgHom.comp_apply]

theorem action_smul (g : G.Point K) (n : ℕ) (a : R) (x : I K R n) :
    action X g n (a • x) = X.act g a • action X g n x := by
  cases n with
  | zero => exact map_mul (X.act g) _ _
  | succ n =>
    apply ext
    intro b
    rw [action_at, at_smul, at_smul, action_at, map_mul (X.act g⁻¹),
      show X.act g⁻¹ (X.act g a) = a by simpa only [inv_inv] using act_inv_apply X g⁻¹ a]

theorem action_d (g : G.Point K) (n : ℕ) (x : I K R n) :
    action X g (n+1) (differential K R n x) = differential K R n (action X g n x) := by
  induction n with
  | zero =>
    apply ext
    intro a
    let y : R := x
    change X.act g (X.act g⁻¹ a * y) = a * X.act g y
    rw [map_mul, act_inv_apply]
  | succ n ih =>
    apply ext
    intro a
    rw [action_at, step, step, map_add, ih, action_smul, act_inv_apply, action_at]

variable {X} {U : IndexedAlgebra K R ℤ}

/-- Invariance of the grading under the given action. -/
def Graded (U : IndexedAlgebra K R ℤ) (X : G.AlgebraAction R) : Prop :=
  ∀ g : G.Point K, ∀ j, ∀ a ∈ U.space j, X.act g a ∈ U.space j

namespace Graded
variable (h : Graded U X) (g : G.Point K)
include h

theorem irrelevant_le : Ideal.map (X.act g) (irrelevant U) ≤ irrelevant U := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro x ⟨j,hj,hx⟩
  exact Ideal.subset_span (s := {a | ∃ j : ℤ, 0 < j ∧ a ∈ U.space j}) ⟨j,hj,h g j x hx⟩

theorem torsion_act {n : ℕ} {x : I K R n} (hx : x ∈ torsion U n) :
    action X g n x ∈ torsion U n := by
  obtain ⟨m,hm⟩ := hx
  refine ⟨m, fun a ha => ?_⟩
  have hm' := Ideal.mem_map_of_mem (X.act g⁻¹) ha
  rw [Ideal.map_pow] at hm'
  have hz := hm _ (Ideal.pow_right_mono (h.irrelevant_le g⁻¹) m hm')
  have he := congrArg (action X g n) hz
  rwa [action_smul, act_inv_apply, map_zero] at he

theorem homogeneous_act {n : ℕ} {j : ℤ} {x : I K R n} (hx : x ∈ homogeneous U n j) :
    action X g n x ∈ homogeneous U n j := by
  induction n generalizing j with
  | zero => exact h g j x hx
  | succ n ih =>
    intro i a ha
    rw [action_at]
    exact ih ((homogeneous_succ U).mp hx i _ (h g⁻¹ i a ha))

theorem cycle_act {n : ℕ} {j : ℤ} {x : I K R (n+1)} (hx : x ∈ cycles U n j) :
    action X g (n+1) x ∈ cycles U n j := by
  refine (mem_cycles U).mpr ⟨⟨h.homogeneous_act g hx.1.1, h.torsion_act g hx.1.2⟩, ?_⟩
  rw [← action_d, ((mem_cycles U).mp hx).2, map_zero]

theorem incoming_act {n : ℕ} {j : ℤ} {x : I K R n} (hx : x ∈ incoming U n j) :
    action X g n x ∈ incoming U n j := by
  cases n with
  | zero =>
    rw [incoming_zero, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | succ n =>
    rw [incoming_succ] at hx ⊢
    exact ⟨h.homogeneous_act g hx.1, h.torsion_act g hx.2⟩

def cycleAction (h : Graded U X) (g : G.Point K) (n : ℕ) (j : ℤ) : Module.End K (cycles U n j) :=
  (action X g (n+1)).restrict (fun _ hx => h.cycle_act g hx)

def localAction (h : Graded U X) (g : G.Point K) (n : ℕ) (j : ℤ) :
    Module.End K (LocalCohomology U n j) :=
  (boundaries U n j).liftQ ((cls U n j).comp (h.cycleAction g n j)) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := (mem_boundaries U x).mp hx
    apply (cls_zero_iff U _).mpr
    exact ⟨action X g n y,h.incoming_act g hy,by rw [← action_d, he]; rfl⟩)

theorem localAction_cls (n : ℕ) (j : ℤ) (x : cycles U n j) :
    h.localAction g n j (cls U n j x) = cls U n j (h.cycleAction g n j x) := rfl

theorem localAction_one (n : ℕ) (j : ℤ) (x : LocalCohomology U n j) :
    h.localAction 1 n j x = x := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  exact congrArg (cls U n j) (Subtype.ext (action_one X (n+1) x.val))

theorem localAction_mul (k : G.Point K) (n : ℕ) (j : ℤ) (x : LocalCohomology U n j) :
    h.localAction (g*k) n j x = h.localAction g n j (h.localAction k n j x) := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  exact congrArg (cls U n j) (Subtype.ext (action_mul X g k (n+1) x.val))

/-- The induced action on the degree-j piece of the graded dual. -/
def omegaAction (h : Graded U X) (D : ℕ) (j : ℤ) : G.Point K →* Module.End K (Omega U D j) where
  toFun g := LinearMap.lcomp K K (h.localAction g⁻¹ D (-j))
  map_one' := LinearMap.ext fun w => LinearMap.ext fun z => by
    change w (h.localAction (1 : G.Point K)⁻¹ _ _ z) = w z
    rw [inv_one, h.localAction_one]
  map_mul' a b := LinearMap.ext fun w => LinearMap.ext fun z => by
    change w (h.localAction (a*b)⁻¹ _ _ z) =
      w (h.localAction b⁻¹ _ _ (h.localAction a⁻¹ _ _ z))
    rw [mul_inv_rev, h.localAction_mul]

end Graded
end
end CharTwo.Canonical
