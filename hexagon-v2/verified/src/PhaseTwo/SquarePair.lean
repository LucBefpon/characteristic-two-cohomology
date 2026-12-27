import PhaseTwo.Splitting
import Extension.TangentAndRees

/-!
# The two Frobenius-semilinear coordinate maps over an arbitrary field

On the common infinitesimal invariant quotient we use the unique
splitting of A. No extraction of square roots is needed in K.
-/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

def onCone : G.FirstExt →ₐ[K] G.Cone := evalExt red

def onGroup : G.FirstExt →ₐ[K] G.Involutions := G.evalT.comp (splitting red).toAlgHom

theorem cone_injective : Function.Injective (onCone red) := evalExt_injective red

theorem group_injective : Function.Injective (onGroup red) :=
  (evalT_injective red).comp (splitting red).injective

theorem cone_squares (x : G.Cone) : x^2 ∈ Set.range (onCone red) :=
  evalExt_sq_mem_range red x

theorem group_squares (x : G.Involutions) : x^2 ∈ Set.range (onGroup red) := by
  obtain ⟨t,ht⟩ := evalT_sq_mem_range red x
  obtain ⟨a,rfl⟩ := (splitting red).surjective t
  exact ⟨a,ht⟩

def fromCone : G.Cone →+* G.FirstExt :=
  squareLift (onCone red).toRingHom (two_eq_zero_of_algebra (K := K) G.Cone)
    (cone_injective red) (cone_squares red)

def fromGroup : G.Involutions →+* G.FirstExt :=
  squareLift (onGroup red).toRingHom (two_eq_zero_of_algebra (K := K) G.Involutions)
    (group_injective red) (group_squares red)

theorem cone_lift (x : G.Cone) : onCone red (fromCone red x) = x^2 :=
  (cone_squares red x).choose_spec

theorem group_lift (x : G.Involutions) : onGroup red (fromGroup red x) = x^2 :=
  (group_squares red x).choose_spec

theorem lift_cone (a : G.FirstExt) : fromCone red (onCone red a) = a^2 :=
  cone_injective red (by rw [cone_lift,map_pow])

theorem lift_group (a : G.FirstExt) : fromGroup red (onGroup red a) = a^2 :=
  group_injective red (by rw [group_lift,map_pow])

def forward : G.Involutions →+* G.Cone := (onCone red).toRingHom.comp (fromGroup red)

def backward : G.Cone →+* G.Involutions := (onGroup red).toRingHom.comp (fromCone red)

theorem forward_apply (b : G.Involutions) :
    forward red b = onCone red (fromGroup red b) := rfl

theorem backward_apply (a : G.Cone) :
    backward red a = onGroup red (fromCone red a) := rfl

theorem forward_group (a : G.FirstExt) : forward red (onGroup red a) = onCone red a ^ 2 := by
  rw [forward_apply,lift_group,map_pow]

theorem backward_cone (a : G.FirstExt) : backward red (onCone red a) = onGroup red a ^ 2 := by
  rw [backward_apply,lift_cone,map_pow]

theorem forward_backward (a : G.Cone) : forward red (backward red a) = a^4 := by
  rw [backward_apply,forward_group,cone_lift,← pow_mul]

theorem backward_forward (b : G.Involutions) : backward red (forward red b) = b^4 := by
  rw [forward_apply,backward_cone,group_lift,← pow_mul]

theorem forward_scalar (c : K) : forward red (algebraMap K _ c) = algebraMap K _ c ^ 2 := by
  simpa only [AlgHom.commutes] using forward_group red (algebraMap K G.FirstExt c)

theorem backward_scalar (c : K) : backward red (algebraMap K _ c) = algebraMap K _ c ^ 2 := by
  simpa only [AlgHom.commutes] using backward_cone red (algebraMap K G.FirstExt c)

end
end PhaseTwo.SquarePair
