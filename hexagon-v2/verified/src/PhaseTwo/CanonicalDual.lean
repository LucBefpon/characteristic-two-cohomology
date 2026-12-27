import PhaseTwo.CanonicalBaseChange
import CharTwo.CupCanonical

/-!
# Extension of the dual of a local cohomology piece

A functional extends uniquely. Its values on ground-field classes
specify it, and extending commutes with multiplication by the graded
ring. The construction makes sense without a finiteness hypothesis
on the dual.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} {h : Scalar.Extends K L e}
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}
variable (p : Compatible h U V)


def Compatible.element (a : U.space i) : V.space i := ⟨e a.val,p.base a.property⟩

theorem Compatible.up_localMul (a : U.space i) {q : ℤ} (eq : i+j = q)
    (x : LocalCohomology U n j) :
    p.localUp n q (localMul n a eq x) = localMul n (p.element a) eq (p.localUp n j x) := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  rw [localMul_cls,p.up_cls,p.up_cls,localMul_cls]
  exact congrArg (cls V n q) (Subtype.ext ((up h (n+1)).map_smulₛₗ a.val x.val))

variable [CharP L 2] [IsNoetherianRing R] (T : Internal V)

def Compatible.omegaUp (T : Internal V) (w : Omega U n j) : Omega V n j :=
  (LinearMap.liftBaseChange L ((Algebra.linearMap K L).comp w)).comp
    (p.localEquiv T n (-j)).symm.toLinearMap

theorem Compatible.omega_eval (w : Omega U n j) (x : LocalCohomology U n (-j)) :
    p.omegaUp T w (p.localUp n (-j) x) = algebraMap K L (w x) := by
  have he : p.localUp n (-j) x = p.localEquiv T n (-j) ((1 : L) ⊗ₜ[K] x) := by
    change _ = p.change n (-j) _
    rw [p.change_tmul,one_smul]
  rw [he]
  unfold Compatible.omegaUp
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    LinearMap.liftBaseChange_tmul,one_smul]
  rfl

include T in
theorem Compatible.dual_ext {w z : Omega V n j}
    (he : ∀ x : LocalCohomology U n (-j), w (p.localUp n _ x) = z (p.localUp n _ x)) :
    w = z := by
  apply LinearMap.ext
  intro x
  obtain ⟨t,ht⟩ := p.expansion T x
  rw [← ht,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,map_smul,he]

theorem Compatible.omega_injective (n : ℕ) (j : ℤ) :
    Function.Injective (p.omegaUp T (n := n) (j := j)) := by
  intro w z hw
  apply LinearMap.ext
  intro x
  apply (algebraMap K L).injective
  rw [← p.omega_eval T,← p.omega_eval T,hw]

theorem Compatible.omegaUp_mul (a : U.space i) (w : Omega U n j) :
    p.omegaUp T (omegaMul a w) = omegaMul (p.element a) (p.omegaUp T w) := by
  apply p.dual_ext T
  intro x
  rw [p.omega_eval]
  unfold omegaMul
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← p.up_localMul,p.omega_eval]

def Compatible.omegaAdd (T : Internal V) (n : ℕ) (j : ℤ) : Omega U n j →+ Omega V n j :=
  AddMonoidHom.mk' (p.omegaUp T) fun w z => by
    apply p.dual_ext T
    intro x
    rw [p.omega_eval,LinearMap.add_apply,LinearMap.add_apply,p.omega_eval,p.omega_eval,map_add]

theorem Compatible.omega_scale (c : K) (w : Omega U n j) :
    p.omegaUp T (c • w) = algebraMap K L c • p.omegaUp T w := by
  apply p.dual_ext T
  intro x
  rw [p.omega_eval,LinearMap.smul_apply,LinearMap.smul_apply,p.omega_eval,
    smul_eq_mul,smul_eq_mul,map_mul]

def Compatible.omegaChange (T : Internal V) (n : ℕ) (j : ℤ) :
    L ⊗[K] Omega U n j →ₗ[L] Omega V n j :=
  linearize L (p.omegaAdd T n j) (p.omega_scale T)

theorem Compatible.omegaChange_tmul (c : L) (w : Omega U n j) :
    p.omegaChange T n j (c ⊗ₜ[K] w) = c • p.omegaUp T w :=
  linearize_tmul _ _ _ _

end
end PhaseTwo.CanonicalField
