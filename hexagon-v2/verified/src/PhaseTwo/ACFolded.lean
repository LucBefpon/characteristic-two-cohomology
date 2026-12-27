import PhaseTwo.ACFoldedDescent
import PhaseTwo.ACFoldedTest

/-!
# The folded root word descends and has the prescribed last column
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {R U : Type} [CommRing R] [CommRing U]

variable [CharP R 2]

theorem play_shear {a b α β P Q Y Z : R} (hα : α^2 = a) (hβ : β^2 = b)
    (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2) (x : Vec R) :
    play (shearWord a b α β P Q Y Z) x = shearAt a b P Q Y Z x := by
  rw [shearWord,folded,play_append,play_append,twisting_action hα hβ,
    shear_twist hα hβ h,← twisting_action hα hβ,reverse_play]

theorem play_desc {a b α β α' β' P Q Y Z : R}
    (hα : α^2 = a) (hβ : β^2 = b) (hα' : α'^2 = a) (hβ' : β'^2 = b)
    (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2) (x : Vec R) :
    play (shearWord a b α β P Q Y Z) x = play (shearWord a b α' β' P Q Y Z) x :=
  (play_shear hα hβ h x).trans (play_shear hα' hβ' h x).symm

theorem play_column {a b α β P Q Y Z : R} (hα : α^2 = a) (hβ : β^2 = b)
    (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2) :
    play (shearWord a b α β P Q Y Z) (lastVector R) = testColumn a b P Q Y Z := by
  rw [play_shear hα hβ h]
  simp [shearAt,lastVector,testColumn,octShift,polar1,polar2,polar3,polar4]

end
end CharTwo.PhaseTwo.AC
