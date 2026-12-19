import CharTwo.BarFiniteYonedaRationalProduct

/-!
# Restriction on finite rational sequences

Each middle vector space is unchanged and its coaction is obtained by
applying the coordinate pullback on the second tensor factor. Only the
trivial endpoints require the canonical identifications of the ground
field actions.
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

namespace Rep

def restrict (X : Rep H) : Rep G where
  V := X.V
  ρ := pullRep f X.ρ
  dual := Module.compHom X.V f.dual.toRingHom
  acts u x := by rw [pullRep_action]; exact X.acts (f.dual u) x

omit [Module.Finite K B] in
theorem restrict_coact (X : Rep H) (x : X.V) :
    (X.restrict f).ρ.coact x = TensorProduct.map LinearMap.id f.pull.toLinearMap (X.ρ.coact x) :=
  pullRep_coact f X.ρ x

omit [Module.Finite K B] in
theorem restrict_obj (X : Rep H) : (X.restrict f).obj = restrictObj f.dual X.obj := rfl

end Rep

namespace Row

def restrict (s : Row X Y) (r : Ident f.dual U.obj X.obj) (t : Ident f.dual W.obj Y.obj) :
    Row U W where
  M := s.M.restrict f
  i := Arrow.ofLinear (s.toShort.restrict f.dual r t).i
  p := Arrow.ofLinear (s.toShort.restrict f.dual r t).p
  mono := (s.toShort.restrict f.dual r t).inj
  epi := (s.toShort.restrict f.dual r t).surj
  exact := by
    apply Submodule.ext
    intro m
    exact SetLike.ext_iff.mp (s.toShort.restrict f.dual r t).exact m

theorem toShort_restrict (s : Row X Y) (r : Ident f.dual U.obj X.obj) (t : Ident f.dual W.obj Y.obj) :
    (s.restrict f r t).toShort = s.toShort.restrict f.dual r t := rfl

end Row

namespace Seq

def restrict {X : Rep H} {U : Rep G} {n : ℕ} (e : Seq X Y n)
    (r : Ident f.dual U.obj X.obj) (t : Ident f.dual W.obj Y.obj) : Seq U W n :=
  match e with
  | .one s => .one (s.restrict f r t)
  | .cons (Z := Z) s d => .cons
      (s.restrict (W := Z.restrict f) f r (LinearEquiv.refl _ _))
      (restrict (U := Z.restrict f) d (LinearEquiv.refl _ _) t)

theorem toSeq_restrict (e : Seq X Y n) (r : Ident f.dual U.obj X.obj)
    (t : Ident f.dual W.obj Y.obj) :
    (e.restrict f r t).toSeq = e.toSeq.restrict f.dual r t := by
  induction e generalizing U W with
  | one s => rfl
  | @cons X Z Y n s d ih =>
    exact congrArg (Yoneda.Seq.cons (s.toShort.restrict f.dual r (LinearEquiv.refl _ _)))
      (ih (U := Z.restrict f) (LinearEquiv.refl _ _) t)

end Seq

namespace Extension
local notation "ι" => unitIdent f.dual f.dual_aug

def restrict : {n : ℕ} → Extension H n → Extension G n
  | _,.zero a => .zero (Arrow.ofLinear (restrictEndpoint f.dual ι ι a.linear))
  | _,.positive e => .positive (e.restrict f ι ι)

theorem toAll_restrict (x : Extension H n) :
    (x.restrict f).toAll = x.toAll.restrict f.dual f.dual_aug := by
  cases x with
  | zero => rfl
  | positive e =>
    exact congrArg (Yoneda.Extension.positive (ε := Dual.augmentation G))
      (Seq.toSeq_restrict (U := Rep.unit G) (W := Rep.unit G) f e ι ι)

theorem toFinite_restrict (x : Extension H n) :
    (x.restrict f).toFinite = x.toFinite.restrict f.dual f.dual_aug :=
  FiniteExtension.ext (toAll_restrict f x)

theorem Step.restrict {x y : Extension H n} (h : x.Step y) :
    (x.restrict f).Step (y.restrict f) := by
  rw [step_iff,toFinite_restrict,toFinite_restrict]
  exact FiniteExtension.Step.restrict _ _ ((step_iff _ _).mp h)

theorem Same.restrict {x y : Extension H n} (h : x.Same y) :
    (x.restrict f).Same (y.restrict f) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact Relation.EqvGen.trans _ _ _ ih ik
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (Step.restrict f h)

def restrictDegree : Classes H n → Classes G n :=
  Quotient.lift (fun x => (x.restrict f).project)
    (fun _ _ h => project_eq.mpr (Same.restrict f h))

theorem restrictDegree_project (x : Extension H n) :
    restrictDegree f x.project = (x.restrict f).project := rfl

theorem forget_restrictDegree (x : Classes H n) :
    forget (restrictDegree f x) = FiniteExtension.restrictDegree f.dual f.dual_aug (forget x) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  exact congrArg FiniteExtension.project (toFinite_restrict f x)

end Extension

end
end CharTwo.Bar.Yoneda.Rational
