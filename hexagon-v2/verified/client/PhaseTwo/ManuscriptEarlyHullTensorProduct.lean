import PhaseTwo.ManuscriptEarlyHullEvaluate

/-! # Section multiplication and the given multiplication on highest vectors -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

open AddMonoidAlgebra
variable {B : Type} [CommRing B] [Algebra K B] {X : G.AlgebraAction B}

/-- An elementary row. -/
def pure (i : Label d m) (f : d.nabla i.val) (v : Highest d X.rep i.val) : Row d X.rep m :=
  DirectSum.lof K _ (Factor d X.rep) i (f ⊗ₜ[K] v)

@[elab_as_elim] theorem row_induction {C : Row d X.rep m → Prop} (z : Row d X.rep m)
    (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    (elementary : ∀ (i : Label d m) (f : d.nabla i.val) (v : Highest d X.rep i.val),
      C (pure i f v)) : C z := by
  induction z using DirectSum.induction_on with
  | zero => exact zero
  | add x y hx hy => exact add _ _ hx hy
  | of i t =>
    rw [← DirectSum.lof_eq_of K]
    induction t using TensorProduct.inductionOn with
    | tmul f v => exact elementary i f v
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy

abbrev sumLabel (i : Label d m) (j : Label d n) : Label d (m+n) :=
  ⟨i.val+j.val,by rw [height_add,i.property,j.property]⟩

def sectionProduct (f : d.nabla a) (h : d.nabla b) : d.nabla (a+b) :=
  ⟨f.val*h.val,d.nabla_mul f.property h.property⟩

def highestProduct (v : Highest d X.rep a) (w : Highest d X.rep b) :
    Highest d X.rep (a+b) :=
  ⟨v.val*w.val,⟨Submodule.mem_top,by
    rw [height_add]
    exact d.W_mul X v.property.1.2 w.property.1.2⟩,d.weight_mul X v.property.2 w.property.2⟩

theorem pure_mul (i : Label d m) (j : Label d n) (f : d.nabla i.val) (h : d.nabla j.val)
    (v : Highest d X.rep i.val) (w : Highest d X.rep j.val) (g : G.Point K) :
    evaluate d X (m+n) g (pure (sumLabel i j) (sectionProduct f h) (highestProduct v w)) =
      evaluate d X m g (pure i f v) * evaluate d X n g (pure j h w) := by
  unfold pure
  rw [evaluate_pure,evaluate_pure,evaluate_pure,single_mul_single]
  apply congrArg (single (i.val+j.val))
  change (f.val g * h.val g) • (v.val*w.val) = (f.val g • v.val) * (h.val g • w.val)
  rw [mul_smul,smul_mul_assoc,mul_smul_comm]

theorem product_exists (x : Row d X.rep m) (y : Row d X.rep n) :
    ∃ z : Row d X.rep (m+n), ∀ g, evaluate d X (m+n) g z =
      evaluate d X m g x * evaluate d X n g y := by
  induction x using row_induction with
  | zero => exact ⟨0,fun g => by rw [map_zero,map_zero,zero_mul]⟩
  | add x z hx hz =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hz
    exact ⟨a+b,fun g => by rw [map_add,ha,hb,map_add,add_mul]⟩
  | elementary i f v =>
    induction y using row_induction with
    | zero => exact ⟨0,fun g => by rw [map_zero,map_zero,mul_zero]⟩
    | add y z hy hz =>
      obtain ⟨a,ha⟩ := hy
      obtain ⟨b,hb⟩ := hz
      exact ⟨a+b,fun g => by rw [map_add,ha,hb,map_add,mul_add]⟩
    | elementary j h w => exact ⟨_,pure_mul i j f h v w⟩

/-- Section multiplication in the first factor and multiplication in the
original algebra in the second factor, added over all pairs of labels. -/
def product (x : Row d X.rep m) (y : Row d X.rep n) : Row d X.rep (m+n) :=
  (product_exists x y).choose

theorem evaluate_product (g : G.Point K) (x : Row d X.rep m) (y : Row d X.rep n) :
    evaluate d X (m+n) g (product x y) = evaluate d X m g x * evaluate d X n g y :=
  (product_exists x y).choose_spec g

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem product_pure (i : Label d m) (j : Label d n) (f : d.nabla i.val) (h : d.nabla j.val)
    (v : Highest d X.rep i.val) (w : Highest d X.rep j.val) :
    product (pure i f v) (pure j h w) =
      pure (sumLabel i j) (sectionProduct f h) (highestProduct v w) := by
  apply evaluate_ext red
  intro g
  rw [evaluate_product,pure_mul]

theorem product_add (x : Row d X.rep m) (y z : Row d X.rep n) :
    product x (y+z) = product x y + product x z := by
  apply evaluate_ext red
  intro g
  rw [evaluate_product,map_add,map_add,mul_add,evaluate_product,evaluate_product]

theorem add_product (x y : Row d X.rep m) (z : Row d X.rep n) :
    product (x+y) z = product x z + product y z := by
  apply evaluate_ext red
  intro g
  rw [evaluate_product,map_add,map_add,add_mul,evaluate_product,evaluate_product]

end
end PhaseTwo.Manuscript.Hull
