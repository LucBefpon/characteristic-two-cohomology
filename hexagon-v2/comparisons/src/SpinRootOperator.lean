import SpinCliffordAction

/-!
# Elementary even Clifford operators in two distinct slots
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford
variable {i j : Fin n} {b c : Bool}

def nil (R : Type) [CommRing R] (i j : Fin n) (b c : Bool) : Mat n R :=
  gamma R i b * gamma R j c

def root (i j : Fin n) (b c : Bool) (s : R) : Mat n R :=
  1 + s • nil R i j b c

theorem cross_comm (h : i ≠ j) : gamma R i b * gamma R j c = gamma R j c * gamma R i b :=
  ((operators n R).distant _ _ h b c).eq

theorem gamma_sq (i : Fin n) (b : Bool) : gamma R i b * gamma R i b = 0 :=
  (operators n R).nil i b

theorem nil_left : gamma R i b * nil R i j b c = 0 := by
  rw [nil,← mul_assoc,gamma_sq,zero_mul]

theorem nil_right (h : i ≠ j) : gamma R j c * nil R i j b c = 0 := by
  rw [nil,← mul_assoc,cross_comm h.symm,mul_assoc,gamma_sq,mul_zero]

theorem nil_square (h : i ≠ j) : nil R i j b c * nil R i j b c = 0 := by
  conv => lhs; lhs; rw [nil]
  rw [mul_assoc,nil_right h,mul_zero]

theorem root_add (h : i ≠ j) (b c : Bool) (r s : R) :
    root i j b c r * root i j b c s = root i j b c (r+s) := by
  rw [root,root,root,mul_add,mul_one,mul_smul_comm,add_mul,one_mul,smul_mul_assoc,
    nil_square h,smul_zero,add_zero,add_smul,add_assoc]

theorem root_member (alt : Bool) (i j : Fin n) (b c : Bool) (s : R) :
    root i j b c s ∈ pairs n alt R := by
  apply (pairs n alt R).add_mem (pairs n alt R).one_mem
  apply (pairs n alt R).smul_mem
  rw [nil,← phi_slot (alt := alt),← phi_slot (alt := alt)]
  exact pair_mem _ _

variable [CharP R 2]

theorem gamma_move (i : Fin n) (b : Bool) (x : Space n alt R) :
    gamma R i b * phi x = phi x * gamma R i b + B (slot R alt i b) x • (1 : Mat n R) := by
  have he := polar_relation phi phi_square (slot R alt i b) x
  rw [phi_slot] at he
  rw [← he,add_left_comm,twice R,add_zero]

theorem nil_move (i j : Fin n) (b c : Bool) (x : Space n alt R) :
    nil R i j b c * phi x = phi x * nil R i j b c +
      (B (slot R alt i b) x • gamma R j c + B (slot R alt j c) x • gamma R i b) := by
  rw [nil,mul_assoc,gamma_move,mul_add,← mul_assoc,gamma_move,add_mul,smul_mul_assoc,
    one_mul,mul_smul_comm,mul_one,mul_assoc,add_assoc]

def addRoot (i j : Fin n) (b c : Bool) (s : R) (x : Space n alt R) :=
  x + s • (B (slot R alt i b) x • slot R alt j c + B (slot R alt j c) x • slot R alt i b)

theorem root_move (h : i ≠ j) (b c : Bool) (s : R) (x : Space n alt R) :
    root i j b c s * phi x = phi (addRoot i j b c s x) * root i j b c s := by
  rw [root,add_mul,one_mul,smul_mul_assoc,nil_move,addRoot,map_add,map_smul,map_add,
    map_smul,map_smul,phi_slot,phi_slot,add_mul,mul_add,mul_one,mul_smul_comm,smul_mul_assoc,
    mul_add,mul_one,mul_smul_comm,add_mul,smul_mul_assoc,smul_mul_assoc,nil_left,nil_right h,
    smul_zero,smul_zero,add_zero,smul_zero,add_zero,smul_add,add_assoc]

theorem root_realizes (alt : Bool) (h : i ≠ j) (b c : Bool) (s : R) :
    ∃ g : End n alt R, Realizes (root i j b c s) g := by
  let g : End n alt R := Matrix.of fun a d => addRoot i j b c s (Pi.single d 1 : Space n alt R) a
  have he : rev (root i j b c s) = root i j b c s := by
    rw [root,map_add,rev_one,map_smul,nil,rev_mul,rev_gamma,rev_gamma,cross_comm h.symm]
  have hk : rev (root i j b c s) * root i j b c s = 1 := by
    rw [he,root_add h,twice R,root,zero_smul,add_zero]
  exact ⟨g,hk,by rw [he] at hk ⊢; exact hk,acts_basis (fun _ => root_move h _ _ _ _)⟩

#print axioms root_realizes

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
