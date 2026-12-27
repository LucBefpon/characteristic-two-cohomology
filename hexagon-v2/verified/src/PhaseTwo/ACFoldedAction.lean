import PhaseTwo.ACFoldedWeyl

/-!
# The unipotent word, its square and the twisting operator
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {R U : Type} [CommRing R] [CommRing U]

def move (p q y z : R) (x : Vec R) : Vec R :=
  ![x 0+p,x 1+q,x 2+y,x 3+z,x 4+z,x 5,x 6,x 7]

def octShift (a b p q y z : R) (x : Vec R) : Vec R :=
  ![x 0+p,x 1+q,x 2+y,x 3+z,x 4+z,x 5+a*y,x 6+b*q,x 7+a*b*p]

def twist (a b α β : R) (x : Vec R) : Vec R :=
  ![x 0,x 1+α*x 0,x 2+β*x 0,
    x 3+β*x 1+α*x 2+α*β*x 0,x 4+β*x 1+α*x 2+α*β*x 0,
    x 5+α*(x 3+x 4)+a*(x 2+β*x 0),x 6+β*(x 3+x 4)+b*(x 1+α*x 0),
    x 7+β*x 5+α*x 6+α*β*(x 3+x 4)+a*b*x 0]

variable [CharP R 2]

theorem unipotent_action (t u v : R) (x : Vec R) : play (unipotentWord t u v) x =
    move (t^2*x 7+u*x 6+v*x 5+t*(x 3+x 4)) (t*x 5+u*x 7)
      (t*x 6+v*x 7) (t*x 7) x := by
  rw [unipotentWord,play_append,play_append,long13_action,long12_action,short_action]
  funext i
  fin_cases i <;> simp [move] <;> ring

theorem unipotent_twice (t u v : R) (x : Vec R) :
    play (unipotentWord t u v) (play (unipotentWord t u v) x) = x := by
  rw [unipotent_action,unipotent_action]
  funext i
  fin_cases i <;> simp [move]
  ring_nf
  simp

theorem play_zero (a b α β : R) (x : Vec R) :
    play (folded a b α β 0 0 0) x = x := by
  have hz (y : Vec R) : play (unipotentWord 0 0 0) y = y := by
    rw [unipotent_action]
    funext i
    fin_cases i <;> simp [move]
  rw [folded,play_append,play_append,hz,reverse_play]

theorem play_twice (a b α β t u v : R) (x : Vec R) :
    play (folded a b α β t u v) (play (folded a b α β t u v) x) = x := by
  simp only [folded,play_append,play_reverse,unipotent_twice,reverse_play]

theorem twisting_action {a b α β : R} (hα : α^2 = a) (hβ : β^2 = b)
    (x : Vec R) : play (twistingWord b α β) x = twist a b α β x := by
  subst a b
  rw [twistingWord,play_append,play_append,play_append,play_append,long_reflection,
    play,play,long_reflection,play,play,negative12_action]
  funext i
  fin_cases i <;> simp [twist,Letter.act] <;> ring_nf <;> simp

theorem twist_move (a b α β p q y z : R) (x : Vec R) :
    twist a b α β (move p q y z x) =
      octShift a b p (q+α*p) (y+β*p) (z+β*q+α*y+α*β*p) (twist a b α β x) := by
  funext i
  fin_cases i <;> simp [twist,move,octShift] <;> ring_nf <;> simp

end
end CharTwo.PhaseTwo.AC
