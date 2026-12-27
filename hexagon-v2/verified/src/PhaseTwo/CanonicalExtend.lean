import CharTwo.ScalarExtension
import CharTwo.CanonicalLocal

/-!
# Extension of the coinduced resolution

A cochain on the smaller algebra extends one argument at a time. The
resulting maps on resolution terms are semilinear for the ring map.
This does not assume that the spaces of all cochains commute with
extension of the base field.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e)

section
variable {M : Type} [AddCommGroup M] [Module L M]

def prolong (f : R →ₛₗ[algebraMap K L] M) : S →ₗ[L] M :=
  let : Module K M := Module.compHom M (algebraMap K L)
  let : IsScalarTower K L M := IsScalarTower.of_compHom K L M
  let v : R →ₗ[K] M := ⟨f.toAddMonoidHom,fun c x => f.map_smulₛₗ c x⟩
  (LinearMap.liftBaseChange L v).comp h.equiv.symm.toLinearMap

theorem prolong_base (f : R →ₛₗ[algebraMap K L] M) (a : R) :
    prolong h f (e a) = f a := by
  let : Module K M := Module.compHom M (algebraMap K L)
  let : IsScalarTower K L M := IsScalarTower.of_compHom K L M
  let v : R →ₗ[K] M := ⟨f.toAddMonoidHom,fun c x => f.map_smulₛₗ c x⟩
  change LinearMap.liftBaseChange L v (h.equiv.symm (e a)) = _
  rw [← h.equiv_one,AlgEquiv.symm_apply_apply,LinearMap.liftBaseChange_tmul,one_smul]
  rfl

include h in
theorem coind_ext {x y : Coind L S M} (he : ∀ a : R, x (e a) = y (e a)) : x = y := by
  apply Coind.ext
  intro s
  obtain ⟨t,ht⟩ := h.expand s
  rw [← ht]
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,show x.lin (e _) = y.lin (e _) from he _]

end

section
variable {n : ℕ} (f : I K R n →ₛₗ[e] I L S n)

def push (x : I K R (n+1)) : R →ₛₗ[algebraMap K L] I L S n where
  toFun a := f (atArg K R n x a)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' c a := by
    rw [map_smul,← IsScalarTower.algebraMap_smul R,f.map_smulₛₗ,h.scalar,
      IsScalarTower.algebraMap_smul S]

def upStep : I K R (n+1) →ₛₗ[e] I L S (n+1) where
  toFun x := Coind.ofLin (prolong h (push h f x))
  map_add' x y := by
    apply coind_ext h
    intro a
    change prolong h (push h f (x+y)) (e a) =
      prolong h (push h f x) (e a) + prolong h (push h f y) (e a)
    rw [prolong_base,prolong_base,prolong_base]
    exact map_add f (atArg K R n x a) (atArg K R n y a)
  map_smul' a x := by
    apply coind_ext h
    intro b
    rw [Coind.ofLin_apply,prolong_base]
    change _ = prolong h (push h f x) (e b * e a)
    rw [← map_mul,prolong_base]
    exact congrArg f (at_smul K R n x b a)

theorem upStep_at (x : I K R (n+1)) (a : R) :
    atArg L S n (upStep h f x) (e a) = f (atArg K R n x a) :=
  prolong_base h (push h f x) a

end

def up : (n : ℕ) → I K R n →ₛₗ[e] I L S n
  | 0 => e.toSemilinearMap
  | n+1 => upStep h (up n)

theorem up_zero (x : R) : up h 0 x = e x := rfl

theorem up_at (n : ℕ) (x : I K R (n+1)) (a : R) :
    atArg L S n (up h (n+1) x) (e a) = up h n (atArg K R n x a) :=
  upStep_at h (up h n) x a

theorem up_scale (n : ℕ) (c : K) (x : I K R n) :
    up h n (c • x) = algebraMap K L c • up h n x := by
  rw [← IsScalarTower.algebraMap_smul R,(up h n).map_smulₛₗ,h.scalar,
    IsScalarTower.algebraMap_smul S]

include h in
theorem up_ext (n : ℕ) {x y : I L S (n+1)}
    (he : ∀ a : R, atArg L S n x (e a) = atArg L S n y (e a)) : x = y :=
  coind_ext h (M := I L S n) he

theorem up_d (n : ℕ) (x : I K R n) :
    up h (n+1) (differential K R n x) = differential L S n (up h n x) := by
  induction n with
  | zero =>
    apply up_ext h
    intro a
    rw [up_at]
    exact map_mul e a x
  | succ n ih =>
    apply up_ext h
    intro a
    rw [up_at,step,step,up_at,map_add,ih,(up h (n+1)).map_smulₛₗ]

end
end PhaseTwo.CanonicalField
