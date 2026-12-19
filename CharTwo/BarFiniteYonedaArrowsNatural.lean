import CharTwo.BarFiniteYonedaArrowsClasses
import CharTwo.BarFiniteYonedaRationalNatural

/-!
# Restriction of unsegmented rational sequences

Every interior linear map is unchanged while each coaction is pulled
back on the coordinate factor. This operation agrees with cutting into
short rows, restricting the rows and composing the arrows at the joins.
The same comparison gives the Baer sum in the long presentation.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}


variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}
    [Module.Finite K A] [Module.Finite K B] (f : G.Hom H)
    {X Y : Rep H} {U W : Rep G}
attribute [local instance] FiniteGroup.dualFinite


namespace Long

namespace Tail

def restrict {M : Rep H} {n : ℕ} (t : Tail M Y n) (k : Ident f.dual W.obj Y.obj) :
    Tail (M.restrict f) W n :=
  match t with
  | .last π => .last (Arrow.ofLinear (k.symm.toLinearMap.comp (restrictHom f.dual π.linear)))
  | .more d r => .more (Arrow.ofLinear (restrictHom f.dual d.linear)) (restrict r k)

theorem kernel_restrict (t : Tail X Y n) (k : Ident f.dual W.obj Y.obj) :
    (t.restrict f k).kernel = t.kernel := by
  cases t with
  | last π =>
    apply Submodule.ext
    intro x
    change k.symm (π.val x) = 0 ↔ π.val x = 0
    exact map_eq_zero_iff _ k.symm.injective
  | more => rfl

theorem exact_restrict (t : Tail X Y n) (k : Ident f.dual W.obj Y.obj)
    (h : t.Exact) : (t.restrict f k).Exact := by
  induction t with
  | last π =>
    intro y
    obtain ⟨x,hx⟩ := (show Function.Surjective π.val from h) (k y)
    exact ⟨x,(congrArg k.symm hx).trans (k.symm_apply_apply y)⟩
  | more d r ih => exact ⟨h.1.trans (r.kernel_restrict f k).symm,ih k h.2⟩

end Tail

def restrict (e : Long X Y n) (r : Ident f.dual U.obj X.obj) (k : Ident f.dual W.obj Y.obj) :
    Long U W n where
  M := e.M.restrict f
  i := Arrow.ofLinear ((restrictHom f.dual e.i.linear).comp r.toLinearMap)
  tail := e.tail.restrict f k
  inj := fun _ _ h => r.injective (e.inj h)
  exact := by
    rw [Tail.kernel_restrict,← e.exact]
    apply Submodule.ext
    intro m
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨r x,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨r.symm x,congrArg e.i.val (r.apply_symm_apply x)⟩
  rest := e.tail.exact_restrict f k e.rest

end Long

theorem Seq.flatten_restrict (e : Seq X Y n) (r : Ident f.dual U.obj X.obj)
    (k : Ident f.dual W.obj Y.obj) :
    (e.restrict f r k).flatten = e.flatten.restrict f r k := by
  induction e generalizing U W with
  | one => rfl
  | @cons X Z Y n s e ih =>
    erw [restrict,flatten,ih]
    rfl

namespace Long
open _root_.CharTwo.Bar.Yoneda.Rational.Extension

local notation "ι" => unitIdent f.dual f.dual_aug

def pull (e : LongSelf H p) : LongSelf G p := e.restrict f ι ι

theorem pull_flatten (x : Extension H (p+1)) :
    x.flatten.pull f = (x.restrict f).flatten := by
  cases x with
  | positive e => exact (e.flatten_restrict (U := Rep.unit G) (W := Rep.unit G) f ι ι).symm

theorem Step.pull {e d : LongSelf H p} (h : e.Step d) : (e.pull f).Step (d.pull f) := by
  obtain ⟨e,rfl⟩ := Extension.flatten_surjective e
  obtain ⟨d,rfl⟩ := Extension.flatten_surjective d
  rw [pull_flatten,pull_flatten,Extension.flatten_step]
  exact Extension.Step.restrict _ ((e.flatten_step d).mp h)

theorem Same.pull {e d : LongSelf H p} (h : e.Same d) : (e.pull f).Same (d.pull f) :=
  diagramMap (Long.pull f) (fun _ _ => Step.pull f) h

def baer (e d : LongSelf G p) : LongSelf G p := (e.cut.baer d.cut).flatten

variable [CharP K 2]

theorem incl_pull (e : LongSelf H p) : Graded.restrict f (incl e.project) = incl (e.pull f).project := by
  obtain ⟨x,rfl⟩ := Extension.flatten_surjective e
  rw [pull_flatten]
  cases x with
  | positive d =>
    rw [Extension.restrict,Extension.flatten,Extension.flatten,incl_project,incl_project,
      Graded.restrict_project]
    rfl

theorem incl_baer (e d : LongSelf G p) : incl (e.baer d).project = incl e.project + incl d.project := by
  rw [baer,incl_project,Graded.incl_baer,← incl_project,← incl_project,e.flatten_cut,d.flatten_cut]

end Long

end
end CharTwo.Bar.Yoneda.Rational
