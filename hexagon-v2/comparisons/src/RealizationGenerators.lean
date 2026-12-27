import RealizationPinActions
import CharTwo.PerpProjection

/-! # One alphabet for any two realizations of the source datum

The torus is parametrized contravariantly by the whole lattice.
Simple positive and negative letters use the given Gauss pins.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E) (P : Pins E)
open Construction (Node)

def torusMap : TorusPoints L F.rank ≃* TorusPoints L D.rank where
  toFun := pullPoints L e.wt.symm.toLinearMap
  invFun := pullPoints L e.wt.toLinearMap
  left_inv t := by
    funext i
    change character (e.wt (unitVector i)) (pullPoints L e.wt.symm.toLinearMap t) = t i
    rw [character_pull,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,character_unit]
  right_inv t := by
    funext i
    change character (e.wt.symm (unitVector i)) (pullPoints L e.wt.toLinearMap t) = t i
    rw [character_pull,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,character_unit]
  map_mul' := map_mul (pullPoints L e.wt.symm.toLinearMap)

theorem transported_char (a : F.P) (t : TorusPoints L F.rank) :
    character (e.wt a) (torusMap e t) = character a t := by
  change character (e.wt a) (pullPoints L e.wt.symm.toLinearMap t) = _
  rw [character_pull,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

inductive Letter (d : F.Data) (L : Type) [Field L] where
  | torus (t : TorusPoints L F.rank)
  | pos (i : Node d) (z : L)
  | neg (i : Node d) (z : L)

def letter : Letter d L → H.Point L
  | .torus t => D.T.τ (torusMap e t)
  | .pos i z => (pinAt e P i).plus.u z
  | .neg i z => (pinAt e P i).minus.u z

def Letter.undo : Letter d L → Letter d L
  | .torus t => .torus t⁻¹
  | .pos i z => .pos i (-z)
  | .neg i z => .neg i (-z)

theorem undo_letter (i : Letter d L) : letter e P i.undo = (letter e P i)⁻¹ := by
  cases i with
  | torus t => rw [Letter.undo,letter,letter,map_inv,map_inv]
  | pos i z => exact (Forms.Parameter.inv _ _).symm
  | neg i z => exact (Forms.Parameter.inv _ _).symm

def word : List (Letter d L) → H.Point L
  | [] => 1
  | i::w => letter e P i * word w

theorem word_append (u v : List (Letter d L)) :
    word e P (u++v) = word e P u * word e P v := by
  induction u with
  | nil => rw [List.nil_append,word,one_mul]
  | cons i u ih => rw [List.cons_append,word,word,ih,mul_assoc]

theorem singleton (i : Letter d L) : word e P [i] = letter e P i := by
  rw [word,word,mul_one]

def reverseWord (w : List (Letter d L)) : List (Letter d L) := w.reverse.map Letter.undo

theorem word_inv (w : List (Letter d L)) : word e P (reverseWord w) = (word e P w)⁻¹ := by
  induction w with
  | nil => rw [show reverseWord ([] : List (Letter d L)) = [] from rfl,word,inv_one]
  | cons i w ih =>
    rw [show reverseWord (i::w) = reverseWord w ++ [i.undo] by
      simp only [reverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil],
      word_append,ih,singleton,undo_letter,word,mul_inv_rev]

def generated : Subgroup (H.Point L) where
  carrier := Set.range (word e P)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩;exact ⟨_,word_append e P u v⟩
  inv_mem' := by rintro _ ⟨u,rfl⟩;exact ⟨_,word_inv e P u⟩

theorem letter_mem (l : Letter d L) : letter e P l ∈ generated e P := ⟨[l],singleton _ _ _⟩

theorem torus_mem : D.T.τ.range ≤ generated e P := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,rfl⟩ := (torusMap e).surjective t
  exact letter_mem e P (.torus u)

theorem rep_mem (i : Node d) : (pinAt e P i).n ∈ generated e P := by
  rw [(pinAt e P i).word]
  exact (generated e P).mul_mem ((generated e P).mul_mem (letter_mem e P (.pos i (-1)))
    (letter_mem e P (.neg i 1))) (letter_mem e P (.pos i (-1)))

#print axioms transported_char
#print axioms word_inv
#print axioms rep_mem
end PhaseTwo.Manuscript.Forms.Comparison
