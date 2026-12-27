import PhaseTwo.CanonicalExtend

/-!
# Coefficient extraction on the coinduced resolution

Restrict each argument to the ground algebra and extract one coefficient
from the value. Every coefficient map is linear over the ground algebra
and commutes with the differential. No finite-dimensionality assumption
is made on the terms of the resolution.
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

abbrev Down (e : R →+* S) (n : ℕ) :=
  let _ : Module R (I L S n) := Module.compHom _ e
  I L S n →ₗ[R] I K R n

section
variable {n : ℕ} (f : Down (K := K) (L := L) e n)

omit [Algebra K L] in
theorem down_mul (a : R) (x : I L S n) : f (e a • x) = a • f x := by
  let _ : Module R (I L S n) := Module.compHom _ e
  exact f.map_smul a x

include h in
theorem down_scale (c : K) (x : I L S n) :
    f (algebraMap K L c • x) = c • f x := by
  rw [← IsScalarTower.algebraMap_smul S,← h.scalar,down_mul,IsScalarTower.algebraMap_smul R]

def readArgs (x : I L S (n+1)) : R →ₗ[K] I K R n where
  toFun a := f (atArg L S n x (e a))
  map_add' _ _ := by rw [map_add,map_add,map_add]
  map_smul' c a := by
    rw [Algebra.smul_def,map_mul,h.scalar,← Algebra.smul_def,map_smul,down_scale h f,RingHom.id_apply]

def downStep : Down (K := K) (L := L) e (n+1) :=
  let _ : Module R (I L S (n+1)) := Module.compHom _ e
  { toFun := fun x => Coind.ofLin (readArgs h f x)
    map_add' := fun x y => by
      apply Canonical.ext
      intro a
      exact map_add f (atArg L S n x (e a)) (atArg L S n y (e a))
    map_smul' := fun a x => by
      apply Canonical.ext
      intro b
      change f (atArg L S n (e a • x) (e b)) = f (atArg L S n x (e (b*a)))
      rw [at_smul,map_mul e] }

end

def downBase (u : Module.Dual K L) : Down (K := K) (L := L) e 0 :=
  let _ : Module R (I L S 0) := Module.compHom _ e
  { toFun := h.part u
    map_add' := fun _ _ => map_add (h.part u) _ _
    map_smul' := fun a x => by
      change h.part u (e a * (show S from x)) = a * h.part u x
      rw [mul_comm,h.part_mul,mul_comm] }

def down (u : Module.Dual K L) : (n : ℕ) → Down (K := K) (L := L) e n
  | 0 => downBase h u
  | n+1 => downStep h (down u n)

variable (u : Module.Dual K L)

theorem down_zero (x : S) : down h u 0 x = h.part u x := rfl

theorem down_at (n : ℕ) (x : I L S (n+1)) (a : R) :
    atArg K R n (down h u (n+1) x) a = down h u n (atArg L S n x (e a)) := rfl

theorem down_d (n : ℕ) (x : I L S n) :
    down h u (n+1) (differential L S n x) = differential K R n (down h u n x) := by
  induction n with
  | zero =>
    apply Canonical.ext
    intro a
    rw [down_at]
    exact down_mul (down h u 0) a x
  | succ n ih =>
    apply Canonical.ext
    intro a
    rw [down_at,step,step,down_at,map_add,ih,down_mul]

theorem down_up (n : ℕ) (c : L) (x : I K R n) :
    down h u n (c • up h n x) = u c • x := by
  induction n with
  | zero => exact h.part_smul u c x
  | succ n ih =>
    apply Canonical.ext
    intro a
    rw [down_at,at_scalar,at_scalar,up_at,ih]

end
end PhaseTwo.CanonicalField
