import PhaseTwo.ParityTest

/-!
# Folded short and long root matrices

The eight coordinates are ordered as three positive weight vectors,
two middle vectors, then the three opposite weight vectors in reverse
order. The two middle coordinates agree on the trace-zero subspace.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000

inductive Letter where
  | sm | sp | lm | lp
  deriving DecidableEq

abbrev Vec (R : Type) := Fin 8 → R
abbrev Word (R : Type) := List (Letter × R)

variable {R U : Type} [CommRing R] [CommRing U]

def form (x : Vec R) : R :=
  x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4

def lastVector (R : Type) [CommRing R] : Vec R := ![0,0,0,0,0,0,0,1]

def Letter.act (l : Letter) (t : R) (x : Vec R) : Vec R :=
  match l with
  | .sm => ![x 0,x 1+t*x 0,x 2,x 3+t*x 2,x 4+t*x 2,
      x 5+t*(x 3+x 4)+t^2*x 2,x 6,x 7+t*x 6]
  | .sp => ![x 0+t*x 1,x 1,x 2+t*(x 3+x 4)+t^2*x 5,x 3+t*x 5,
      x 4+t*x 5,x 5,x 6+t*x 7,x 7]
  | .lm => ![x 0,x 1,x 2+t*x 1,x 3,x 4,x 5,x 6+t*x 5,x 7]
  | .lp => ![x 0,x 1+t*x 2,x 2,x 3,x 4,x 5+t*x 6,x 6,x 7]

def play : Word R → Vec R → Vec R
  | [],x => x
  | (l,t)::w,x => l.act t (play w x)

def mapWord (e : R →+* U) (w : Word R) : Word U := w.map fun p => (p.1,e p.2)

def testColumn (a b P Q Y Z : R) : Vec R :=
  ![P,Q,Y,Z,Z,a*Y,b*Q,1+a*b*P]

theorem play_append (w u : Word R) (x : Vec R) :
    play (w ++ u) x = play w (play u x) := by
  induction w with
  | nil => rfl
  | cons a l ih => rcases a with ⟨i,t⟩; rw [List.cons_append,play,play,ih]

theorem Letter.form [CharP R 2] (l : Letter) (t : R) (x : Vec R) :
    AC.form (l.act t x) = AC.form x := by
  cases l <;> simp [AC.form,Letter.act] <;> ring_nf <;> simp

end
end CharTwo.PhaseTwo.AC
