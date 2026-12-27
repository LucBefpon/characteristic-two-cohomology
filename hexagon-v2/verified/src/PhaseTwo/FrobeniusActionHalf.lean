import PhaseTwo.HeightGradedRees
import PhaseTwo.HeightGradedTensor
import CharTwo.IncreasingMap

/-! # Restricting the height filtration to the even indices -/

namespace PhaseTwo.HeightField
noncomputable section
open CharTwo HeightGraded
set_option autoImplicit false

variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {J : Increasing K R}

def half (J : Increasing K R) : Increasing K R where
  space m := J.space (2*m)
  one := by rw [mul_zero]; exact J.one
  mul := by
    intro m n x y hx hy
    rw [mul_add]
    exact J.mul hx hy
  mono := fun _ _ h => J.mono (by omega)
  exhaustive x := by
    obtain ⟨m,hm⟩ := J.exhaustive x
    exact ⟨max m 0, J.mono (by omega) hm⟩

theorem half_space (J : Increasing K R) (m : ℤ) : (half J).space m = J.space (2*m) := rfl

theorem half_stable {X : G.AlgebraAction R} (h : Stable J X) : Stable (half J) X :=
  fun m => h (2*m)

theorem half_preserves {S : Type} [CommRing S] [Algebra K S]
    {P : Increasing K S} {f : R →ₐ[K] S} (h : J.Preserves P f) :
    (half J).Preserves (half P) f := fun m => h (2*m)

theorem half_base {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {P : Increasing L S} {e : R →+* S} (h : Base J P e) : Base (half J) (half P) e :=
  ⟨h.scalar,fun m => h.layers (2*m)⟩

end
end PhaseTwo.HeightField
