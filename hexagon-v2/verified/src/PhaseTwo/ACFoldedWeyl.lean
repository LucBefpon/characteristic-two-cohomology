import PhaseTwo.ACFoldedWord

/-!
# Weyl representatives and the high root subgroups

All calculations hold over arbitrary commutative rings of characteristic
two, including the nonreduced overlap of the two scalar extensions.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {R U : Type} [CommRing R] [CommRing U]

variable [CharP R 2]

theorem letter_squared (l : Letter) (t : R) (x : Vec R) :
    l.act t (l.act t x) = x := by
  cases l <;> funext i <;> fin_cases i <;> simp [Letter.act] <;> ring_nf <;> simp

theorem play_reverse (w : Word R) (x : Vec R) :
    play w.reverse (play w x) = x := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨l,t⟩ := p
    rw [List.reverse_cons,play_append,play,play,play,letter_squared,ih]

theorem reverse_play (w : Word R) (x : Vec R) :
    play w (play w.reverse x) = x := by
  simpa only [List.reverse_reverse] using play_reverse w.reverse x

theorem short_reflection (x : Vec R) : play (nShort R) x =
    ![x 1,x 0,x 5,x 4,x 3,x 2,x 7,x 6] := by
  funext i
  fin_cases i <;> simp [nShort,play,Letter.act] <;> ring_nf <;> simp

theorem long_reflection (x : Vec R) : play (nLong R) x =
    ![x 0,x 2,x 1,x 3,x 4,x 6,x 5,x 7] := by
  funext i
  fin_cases i <;> simp [nLong,play,Letter.act] <;> ring_nf <;> simp

theorem short_action (t : R) (x : Vec R) : play (rootShort t) x =
    ![x 0+t*(x 3+x 4)+t^2*x 7,x 1+t*x 5,x 2+t*x 6,x 3+t*x 7,
      x 4+t*x 7,x 5,x 6,x 7] := by
  rw [rootShort,play_append,play_append,play_append,play_append,short_reflection,
    long_reflection,play,play,long_reflection,short_reflection]
  simp [Letter.act,add_comm]

theorem long13_action (v : R) (x : Vec R) : play (root13 v) x =
    ![x 0+v*x 5,x 1,x 2+v*x 7,x 3,x 4,x 5,x 6,x 7] := by
  rw [root13,play_append,play_append,short_reflection,play,play,short_reflection]
  rfl

theorem long12_action (u : R) (x : Vec R) : play (root12 u) x =
    ![x 0+u*x 6,x 1+u*x 7,x 2,x 3,x 4,x 5,x 6,x 7] := by
  rw [root12,play_append,play_append,long_reflection,long13_action,long_reflection]
  rfl

theorem negative12_action (u : R) (x : Vec R) : play (rootNeg12 u) x =
    ![x 0,x 1,x 2,x 3,x 4,x 5,x 6+u*x 0,x 7+u*x 1] := by
  rw [rootNeg12,play_append,play_append,play_append,play_append,long_reflection,
    short_reflection,play,play,short_reflection,long_reflection]
  rfl

end
end CharTwo.PhaseTwo.AC
