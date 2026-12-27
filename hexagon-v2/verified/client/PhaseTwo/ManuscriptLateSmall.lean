import PhaseTwo.ManuscriptLateSOOrdinary
import PhaseTwo.ManuscriptLateMixed

/-! # Corollary 12.4, the three exceptional isomorphisms in dimensions three to five

Use the matrix models of the vector representations. They are
symmetric two by two matrices, arbitrary two by two matrices, and
primitive alternating four by four matrices, in this order. The
actions are by left and transposed right multiplication. -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

def three (x : Space 1 false R) : M 1 R :=
  !![x (.inl 0), x (.inr ⟨0,by decide⟩); x (.inr ⟨0,by decide⟩), x (.inl 1)]

def four (x : Space 2 true R) : M 1 R :=
  !![x (.inl 0), x (.inl 2); x (.inl 3), x (.inl 1)]

def primitive (t a b c d : R) : M 2 R :=
  !![0,t,a,c; t,0,d,b; a,d,0,t; c,b,t,0]

def five (x : Space 2 false R) : M 2 R :=
  primitive (x (.inr ⟨0,by decide⟩)) (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inl 3))

def tri (Z : M 1 R) : Vec 1 R := ![Z 0 0,Z 1 1]

def body (t a b c d : R) : M 2 R := primitive t a b c d

def p₄ (Z W : M 1 R) : M 2 R :=
  body (Z 0 1 + W 0 1) (Z 0 0) (Z 1 1) (W 0 0) (W 1 1)

def p₅ (Z : M 2 R) : M 2 R :=
  body (Z 0 1 + Z 2 3) (Z 0 0) (Z 1 1) (Z 2 2) (Z 3 3)

def v₅ (Z : M 2 R) : Vec 2 R := ![Z 0 2,Z 1 3,Z 0 3,Z 1 2]

theorem alternating (t a b c d : R) : Pf.Alternating (body t a b c d) := by
  constructor
  · intro i j
    change Fin 4 at i j
    fin_cases i <;> fin_cases j <;> rfl
  intro i
  change Fin 4 at i
  fin_cases i <;> rfl

theorem left (P : M n R) (v : Vec n R) (x : Space n alt R) (i : Letter n) :
    (operator alt P v).mulVec x (.inl i) =
      P.mulVec ((sympJ R n).mulVec (x ∘ Sum.inl)) i :=
  congrFun (SO.operator_left P v x) i

theorem three_zero (x : Space 1 false R) (h : three x = 0) : x = 0 := by
  have he (i j) := congrArg (fun m : M 1 R => m i j) h
  funext i
  cases i with
  | inl i => change Fin 2 at i; fin_cases i
             · exact he 0 0
             · exact he 1 1
  | inr i => change Fin 1 at i; fin_cases i; exact he 0 1

theorem four_zero (x : Space 2 true R) (h : four x = 0) : x = 0 := by
  have he (i j) := congrArg (fun m : M 1 R => m i j) h
  funext i
  cases i with
  | inl i =>
    change Fin 4 at i
    fin_cases i
    · exact he 0 0
    · exact he 1 1
    · exact he 0 1
    · exact he 1 0
  | inr i => exact Fin.elim0 i

theorem five_zero (x : Space 2 false R) (h : five x = 0) : x = 0 := by
  have he (i j) := congrArg (fun m : M 2 R => m i j) h
  funext i
  cases i with
  | inl i =>
    change Fin 4 at i
    fin_cases i
    · exact he 0 2
    · exact he 1 3
    · exact he 0 3
    · exact he 1 2
  | inr i => change Fin 1 at i; fin_cases i; exact he 0 1

theorem matrix_square [CharP R 2] (T : SO.End n alt R) (e : Space n alt R → M s R)
    (he : ∀ x, e x = 0 → x = 0) (X Y : M s R) (hx : X * X = 0) (hy : Y * Y = 0)
    (h : ∀ x, e (T.mulVec x) = X * e x + e x * Y.transpose) : T^2 = 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [pow_two,← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
  apply he
  rw [h,h,mul_add,add_mul,← mul_assoc,hx,zero_mul,mul_assoc (e x),← Matrix.transpose_mul,
    hy,Matrix.transpose_zero,mul_zero,zero_add,add_zero,mul_assoc]
  ext
  exact CharTwo.add_self_eq_zero _

end
end PhaseTwo.ManuscriptLate.Small
