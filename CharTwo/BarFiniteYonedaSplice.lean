import CharTwo.BarFiniteYonedaDiagrams

/-!
# Splicing and Baer constructions for finite rational sequences

Splice concatenates rows. The operations on individual rows use the
direct sum, the fiber product at the right endpoint, and the quotient by
the signed graph at the left endpoint, with their rational actions.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable {X Y U W Z : Rep G}
variable [Module.Finite K A]

namespace Rep

def pair (X Y : Rep G) : Rep G := ofObj G (X.obj.pair Y.obj) (Obj.finite_pair X.finite Y.finite)

def diagonal (X : Rep G) : Arrow X (X.pair X) := Arrow.ofLinear X.obj.diagonal

def fold (X : Rep G) : Arrow (X.pair X) X := Arrow.ofLinear X.obj.fold

theorem diagonal_apply (X : Rep G) (x : X.V) :
    X.diagonal.val x = (show X.V × X.V from (x,x)) := rfl

theorem fold_apply (X : Rep G) (x y : X.V) : X.fold.val (x,y) = x + y := rfl

end Rep

namespace Row

def pair (s : Row X Y) (t : Row U W) : Row (X.pair U) (Y.pair W) :=
  ofShort (s.toShort.pair t.toShort) (Obj.finite_pair s.M.finite t.M.finite)

def pushout (s : Row X Y) (a : Arrow X U) : Row U Y :=
  ofShort (s.toShort.pushout a.linear) ((s.toShort.pushout a.linear).finite_of_ends U.finite Y.finite)

def pullback (s : Row X Y) (b : Arrow W Y) : Row X W :=
  ofShort (s.toShort.pullback b.linear) ((s.toShort.pullback b.linear).finite_of_ends X.finite W.finite)

theorem toShort_pair (s : Row X Y) (t : Row U W) :
    (s.pair t).toShort = s.toShort.pair t.toShort := rfl

theorem toShort_pushout (s : Row X Y) (a : Arrow X U) :
    (s.pushout a).toShort = s.toShort.pushout a.linear := rfl

theorem toShort_pullback (s : Row X Y) (b : Arrow W Y) :
    (s.pullback b).toShort = s.toShort.pullback b.linear := rfl

end Row

namespace Seq

def splice {X : Rep G} {p : ℕ} (e : Seq X Y p) (d : Seq Y Z q) : Seq X Z (q+p+1) :=
  match e with
  | .one s => .cons s d
  | .cons s t => .cons s (splice t d)

theorem toSeq_splice (e : Seq X Y p) (d : Seq Y Z q) :
    (e.splice d).toSeq = e.toSeq.splice d.toSeq := by
  induction e with
  | one s => rfl
  | cons s t ih => exact congrArg (Yoneda.Seq.cons s.toShort) (ih d)

def pair {X U : Rep G} {n : ℕ} (e : Seq X Y n) (d : Seq U W n) :
    Seq (X.pair U) (Y.pair W) n :=
  match e,d with
  | .one s,.one t => .one (s.pair t)
  | .cons s r,.cons t l => .cons (s.pair t) (pair r l)

theorem toSeq_pair (e : Seq X Y n) (d : Seq U W n) :
    (e.pair d).toSeq = e.toSeq.pair d.toSeq := by
  induction e generalizing U with
  | one s => cases d; rfl
  | cons s r ih =>
    cases d with
    | cons t l => exact congrArg (Yoneda.Seq.cons (s.toShort.pair t.toShort)) (ih l)

def pushout (e : Seq X Y n) (a : Arrow X U) : Seq U Y n :=
  match e with
  | .one s => .one (s.pushout a)
  | .cons s d => .cons (s.pushout a) d

theorem toSeq_pushout (e : Seq X Y n) (a : Arrow X U) :
    (e.pushout a).toSeq = e.toSeq.pushout a.linear := by cases e <;> rfl

def pullback {X : Rep G} {n : ℕ} (e : Seq X Y n) (b : Arrow W Y) : Seq X W n :=
  match e with
  | .one s => .one (s.pullback b)
  | .cons s d => .cons s (pullback d b)

theorem toSeq_pullback (e : Seq X Y n) (b : Arrow W Y) :
    (e.pullback b).toSeq = e.toSeq.pullback b.linear := by
  induction e with
  | one s => rfl
  | cons s r ih => exact congrArg (Yoneda.Seq.cons s.toShort) (ih b)

def common (e d : Seq X Y n) : Seq (X.pair X) Y n := (e.pair d).pullback Y.diagonal

def baer (e d : Seq X Y n) : Seq X Y n := (e.common d).pushout X.fold

theorem toSeq_common (e d : Seq X Y n) : (e.common d).toSeq = e.toSeq.common d.toSeq := by
  rw [common,toSeq_pullback,toSeq_pair]
  rfl

theorem toSeq_baer (e d : Seq X Y n) : (e.baer d).toSeq = e.toSeq.baer d.toSeq := by
  rw [baer,toSeq_pushout,toSeq_common]
  rfl

end Seq

end
end CharTwo.Bar.Yoneda.Rational
