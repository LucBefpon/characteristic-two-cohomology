import PhaseTwo.ACFoldedAction

/-!
# The matrix independent of the choices of square roots

In the ordered frame E₁, E₂, E₃, c, the displacement factors through
the four polar functionals. Its entries over the original ring are
given explicitly below. This proves equality over the whole overlap,
including nilpotent elements.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {R U : Type} [CommRing R] [CommRing U]

def polar1 (a b : R) (x : Vec R) : R := x 7 + a*b*x 0

def polar2 (b : R) (x : Vec R) : R := x 6 + b*x 1

def polar3 (a : R) (x : Vec R) : R := x 5 + a*x 2

def polar4 (x : Vec R) : R := x 3 + x 4

def shearAt (a b P Q Y Z : R) (x : Vec R) : Vec R :=
  let i := polar1 a b x
  let j := polar2 b x
  let k := polar3 a x
  let l := polar4 x
  octShift a b (P*i+Q*j+Y*k+Z*l) (Q*i+a*P*j+Z*k+a*Y*l)
    (Y*i+Z*j+b*P*k+b*Q*l) (Z*i+a*Y*j+b*Q*k+a*b*P*l) x

variable [CharP R 2]

theorem twist_polar (a b α β : R) (x : Vec R) :
    polar1 a b (twist a b α β x) = x 7 + β*x 5 + α*x 6 + α*β*(x 3+x 4) ∧
    polar2 b (twist a b α β x) = x 6 + β*(x 3+x 4) ∧
    polar3 a (twist a b α β x) = x 5 + α*(x 3+x 4) ∧
    polar4 (twist a b α β x) = x 3 + x 4 := by
  simp [polar1,polar2,polar3,polar4,twist]
  ring_nf
  simp

theorem shear_squared {a b α β P Q Y Z : R} (hα : α^2 = a) (hβ : β^2 = b)
    (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2) :
    (Z+α*β*P+β*Q+α*Y)^2 = P := by
  calc
    _ = Z^2+a*b*P^2+b*Q^2+a*Y^2 := by
      subst a b
      ring_nf
      simp
    _ = P := h.symm

theorem shear_twist {a b α β P Q Y Z : R} (hα : α^2 = a) (hβ : β^2 = b)
    (h : P = Z^2+a*b*P^2+b*Q^2+a*Y^2) (x : Vec R) :
    twist a b α β
        (play (unipotentWord (Z+α*β*P+β*Q+α*Y) (Q+α*P) (Y+β*P)) x) =
      shearAt a b P Q Y Z (twist a b α β x) := by
  obtain ⟨hi,hj,hk,hl⟩ := twist_polar a b α β x
  rw [unipotent_action,shear_squared hα hβ h,twist_move]
  unfold shearAt
  simp only [hi,hj,hk,hl]
  subst a b
  congr 1 <;> ring_nf <;> simp

end
end CharTwo.PhaseTwo.AC
