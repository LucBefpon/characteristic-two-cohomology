import CharTwo.CanonicalAction

/-!
# Change of graded algebra in the coinduced resolution

An algebra equivalence acts covariantly on values and contravariantly on
each input. This gives a semilinear chain equivalence, natural for the
actions of an affine group.
-/
namespace CharTwo.Canonical
open Bar
noncomputable section
set_option autoImplicit false
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] (e : R ≃ₐ[K] S)

def transport : (n : ℕ) → I K R n →ₗ[K] I K S n
  | 0 => e.toLinearEquiv.toLinearMap
  | n+1 => {
      toFun x := Coind.ofLin ((transport n).comp ((atArg K R n x).comp
        e.symm.toLinearEquiv.toLinearMap))
      map_add' := fun x y => by
        apply ext
        intro a
        exact map_add (transport n) (atArg K R n x (e.symm a)) (atArg K R n y (e.symm a))
      map_smul' := fun c x => by
        apply ext
        intro a
        exact map_smul (transport n) c (atArg K R n x (e.symm a)) }

theorem transport_zero (x : R) : transport e 0 x = e x := rfl

theorem transport_at (n : ℕ) (x : I K R (n+1)) (a : S) :
    atArg K S n (transport e (n+1) x) a =
      transport e n (atArg K R n x (e.symm a)) := rfl

theorem transport_refl (n : ℕ) (x : I K R n) :
    transport (AlgEquiv.refl : R ≃ₐ[K] R) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply ext
    intro a
    rw [transport_at, ih]
    rfl

theorem transport_trans (f : S ≃ₐ[K] T) (n : ℕ) (x : I K R n) :
    transport (e.trans f) n x = transport f n (transport e n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply ext
    intro a
    rw [transport_at, transport_at, transport_at, ih]
    rfl

theorem transport_left_inv (n : ℕ) (x : I K R n) :
    transport e.symm n (transport e n x) = x := by
  induction n with
  | zero => exact e.symm_apply_apply x
  | succ n ih =>
    apply ext
    intro a
    rw [transport_at, transport_at, AlgEquiv.symm_symm, e.symm_apply_apply, ih]

theorem transport_smul (n : ℕ) (a : R) (x : I K R n) :
    transport e n (a • x) = e a • transport e n x := by
  cases n with
  | zero => exact map_mul e _ _
  | succ n =>
    apply ext
    intro b
    rw [transport_at, at_smul, at_smul, transport_at, map_mul e.symm, e.symm_apply_apply]

theorem transport_d (n : ℕ) (x : I K R n) :
    transport e (n+1) (differential K R n x) = differential K S n (transport e n x) := by
  induction n with
  | zero =>
    apply ext
    intro a
    let y : R := x
    change e (e.symm a * y) = a * e y
    rw [map_mul, e.apply_symm_apply]
  | succ n ih =>
    apply ext
    intro a
    rw [transport_at, step, step, map_add, ih, transport_smul, e.apply_symm_apply, transport_at]

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : G.AlgebraAction S}

theorem transport_action (h : ∀ g a, Y.act g (e a) = e (X.act g a))
    (g : G.Point K) (n : ℕ) (x : I K R n) :
    transport e n (action X g n x) = action Y g n (transport e n x) := by
  induction n with
  | zero => exact (h g x).symm
  | succ n ih =>
    apply ext
    intro a
    have hi : X.act g⁻¹ (e.symm a) = e.symm (Y.act g⁻¹ a) := by
      apply e.injective
      rw [← h, e.apply_symm_apply, e.apply_symm_apply]
    rw [transport_at, action_at, action_at, transport_at, hi, ih]

end
end CharTwo.Canonical
