import CharTwo.BarFiniteYonedaClasses

/-!
# Finite representatives for splicing and Baer addition

Finiteness is verified at every intermediate step, including the
termwise sum and pullback in the construction of the Baer sum.
The degree-zero operations are the ordinary composition of maps,
pullback on the right and pushout on the left.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
    {ε : A →ₐ[K] K} {X Y X' Y' Z : Obj A} {p q n : ℕ}

namespace Seq.FiniteTerms

theorem splice {e : Seq X Y p} {d : Seq Y Z q} (h : e.FiniteTerms) (k : d.FiniteTerms) :
    (e.splice d).FiniteTerms := by
  induction e with
  | one s => exact ⟨h,k⟩
  | cons s e ih => exact ⟨h.1,ih h.2 k⟩

theorem pushout {e : Seq X Y p} (h : e.FiniteTerms) (a : Hom X X') (ha : X'.Finite) :
    (e.pushout a).FiniteTerms := by
  cases e with
  | one s => exact (s.pushout a).finite_of_ends ha (s.finite_right h)
  | cons s e => exact ⟨(s.pushout a).finite_of_ends ha (s.finite_right h.1),h.2⟩

theorem pullback {e : Seq X Y p} (h : e.FiniteTerms) (b : Hom Y' Y)
    (hx : X.Finite) (hb : Y'.Finite) : (e.pullback b).FiniteTerms := by
  induction e with
  | one s => exact (s.pullback b).finite_of_ends hx hb
  | cons s e ih => exact ⟨h.1,ih h.2 b (s.finite_right h.1)⟩

theorem pair {e : Seq X Y p} {d : Seq X' Y' p} (h : e.FiniteTerms) (k : d.FiniteTerms) :
    (e.pair d).FiniteTerms := by
  induction e generalizing X' with
  | one s =>
    cases d with
    | one t => exact Obj.finite_pair h k
  | cons s e ih =>
    cases d with
    | cons t d => exact ⟨Obj.finite_pair h.1 k.1,ih h.2 k.2⟩

theorem common {e d : Seq X Y p} (h : e.FiniteTerms) (k : d.FiniteTerms)
    (hx : X.Finite) (hy : Y.Finite) : (e.common d).FiniteTerms :=
  (h.pair k).pullback _ (Obj.finite_pair hx hx) hy

theorem baer {e d : Seq X Y p} (h : e.FiniteTerms) (k : d.FiniteTerms)
    (hx : X.Finite) (hy : Y.Finite) : (e.baer d).FiniteTerms :=
  (h.common k hx hy).pushout _ hx

theorem splitSeq_finite (hx : X.Finite) (n : ℕ) : (splitSeq X n).FiniteTerms := by
  induction n with
  | zero => exact (split X).finite_of_ends hx hx
  | succ _ ih => exact ⟨(split X).finite_of_ends hx hx,ih⟩

end Seq.FiniteTerms

namespace FiniteSelf

def splice (x : FiniteSelf ε p) (y : FiniteSelf ε q) : FiniteSelf ε (q+p+1) :=
  ⟨x.val.splice y.val,x.property.splice y.property⟩

def baer (x y : FiniteSelf ε p) : FiniteSelf ε p :=
  ⟨x.val.baer y.val,x.property.baer y.property (unit_finite ε) (unit_finite ε)⟩

def pushout (x : FiniteSelf ε p) (a : End ε) : FiniteSelf ε p :=
  ⟨x.val.pushout a,x.property.pushout a (unit_finite ε)⟩

def pullback (x : FiniteSelf ε p) (b : End ε) : FiniteSelf ε p :=
  ⟨x.val.pullback b,x.property.pullback b (unit_finite ε) (unit_finite ε)⟩

end FiniteSelf

namespace Extension.FiniteTerms

theorem reindex {x : Extension ε p} (h : x.FiniteTerms) (e : p = q) :
    (x.reindex e).FiniteTerms := by subst q; exact h

theorem product {x : Extension ε p} {y : Extension ε q} (h : x.FiniteTerms) (k : y.FiniteTerms) :
    (x.product y).FiniteTerms := by
  cases x with
  | zero a =>
    cases y with
    | zero b => exact True.intro
    | positive d =>
      rw [Extension.product]
      apply reindex
      exact Seq.FiniteTerms.pushout (e := d) k a (unit_finite ε)
  | positive e =>
    cases y with
    | zero b => exact Seq.FiniteTerms.pullback (e := e) h b (unit_finite ε) (unit_finite ε)
    | positive d =>
      rw [Extension.product]
      apply reindex
      exact Seq.FiniteTerms.splice (e := e) (d := d) h k

theorem sum {x y : Extension ε p} (h : x.FiniteTerms) (k : y.FiniteTerms) :
    (x.sum y).FiniteTerms := by
  cases x with
  | zero a => cases y; exact True.intro
  | positive e =>
    cases y with
    | positive d => exact Seq.FiniteTerms.baer (e := e) (d := d) h k (unit_finite ε) (unit_finite ε)

theorem trivial_finite (ε : A →ₐ[K] K) (n : ℕ) : (trivial ε n).FiniteTerms := by
  cases n with
  | zero => exact True.intro
  | succ n => exact Seq.FiniteTerms.splitSeq_finite (unit_finite ε) n

end Extension.FiniteTerms

end
end CharTwo.Bar.Yoneda
