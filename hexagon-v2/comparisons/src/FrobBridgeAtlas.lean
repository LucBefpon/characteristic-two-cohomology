import FrobBridgeArrow
import Char2AtlasSheafOperator

/-! The two models used in the extension theorem, with their original
sections and stalks.  These comparison maps forget only the base algebra. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas Space
noncomputable section
set_option autoImplicit false

variable {K E Q Y Z ι : Type} [Field K] [CharP K 2] [Field E] [Algebra K E]
  [Field Q] [Algebra K Q] [TopologicalSpace Y] [TopologicalSpace Z]
  {L : Y → Subalgebra K E} {M : Z → Subalgebra K Q}

theorem two_zero (K R : Type) [Field K] [CharP K 2] [CommRing R] [Algebra K R] :
    (2 : R) = 0 := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [← map_ofNat (algebraMap K R) 2, h, map_zero]

def atlas (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (rep : Representatives L) :
    Space where
  pts := Y
  top := inferInstance
  obj := Sec L
  ring _ := inferInstance
  res i := (restrict i).toRingHom
  res_id _ := restrict_id
  res_comp i j := restrict_comp i j
  glue W i h := sheaf W i h
  two U := two_zero K (Sec L U)
  stalk y := L y
  stalkRing _ := inferInstance
  isLocal _ := inferInstance
  germ {U} {x} h := (germ L (⟨x,h⟩ : U)).toRingHom
  germ_res := by intro U V i x hx s; rfl
  rep := rep
  eq_germ h k s t e := (germ_eq_iff s t h k).mp (congrArg Subtype.val e)

/-- A genuine equivalence, in particular covering every competing module map. -/
def operatorEquiv [∀ y, IsLocalRing (L y)] (rep : Representatives L) :
    Operator L 1 ≃ (atlas L rep).FromFrob where
  toFun σ := ofSections _ σ.app (fun i s => σ.natural i s) σ.linear
  invFun σ := ⟨sectionsOf σ, fun i s => σ.natural i s, sectionsOf_linear σ⟩
  left_inv _ := rfl
  right_inv _ := rfl

def forgetMap [∀ y, IsLocalRing (L y)] [∀ z, IsLocalRing (M z)]
    (r : Representatives L) (s : Representatives M) (f : RingedMap L M) :
    atlas M s ⟶ atlas L r where
  pt := f.pt
  cont := f.cont
  app U := (f.app U).toRingHom
  natural i t := f.natural i t
  localOnGerms U x h t k := f.localOnGerms U x h t k

variable {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

/-- Keep P.obj and P.res literally. The cover proves the asserted stalk description. -/
def supplied (a : P.Cover T) : Space where
  pts := Y
  top := inferInstance
  obj := P.obj
  ring _ := inferInstance
  res i := (P.res i).toRingHom
  res_id := P.id
  res_comp := P.comp
  glue W i h := P.glue W i h
  two U := two_zero K (P.obj U)
  stalk y := P.stalks y
  stalkRing _ := inferInstance
  isLocal := local_of_cover a.charts a.cover
  germ {U} {x} h := ((germ P.stalks (⟨x,h⟩ : U)).comp (a.equiv U).toAlgHom).toRingHom
  germ_res := by
    intro U V i x hx s
    exact congrArg (germ P.stalks (⟨x,hx⟩ : V)) (a.natural i s)
  rep := by
    intro x b
    obtain ⟨U,h,t,he⟩ := representatives a.charts a.cover x b
    obtain ⟨s,rfl⟩ := (a.equiv U).surjective t
    exact ⟨U,h,s,he⟩
  eq_germ := by
    intro U V x h k s t e
    obtain ⟨W,hw,i,j,he⟩ := (germ_eq_iff (a.equiv U s) (a.equiv V t) h k).mp
      (congrArg Subtype.val e)
    refine ⟨W,hw,i,j,(a.equiv W).injective ?_⟩
    exact (a.natural i s).trans (he.trans (a.natural j t).symm)

def givenEquiv : P.FMap ≃ (supplied a).FromFrob where
  toFun ψ := ofSections _ ψ.app (fun i s => ψ.natural i s) ψ.linear
  invFun ψ := ⟨sectionsOf ψ, fun i s => ψ.natural i s, sectionsOf_linear ψ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exact map from the source of a RingedMap to the supplied sheaf. -/
def intoSupplied [∀ z, IsLocalRing (M z)] (s : Representatives M)
    (f : RingedMap P.stalks M) : atlas M s ⟶ supplied a where
  pt := f.pt
  cont := f.cont
  app := fun (U : Opens Y) => ((f.app U).comp (a.equiv U).toAlgHom).toRingHom
  natural i t := (f.natural i _).trans (congrArg (f.app _) (a.natural i t).symm)
  localOnGerms U x h t k := f.localOnGerms U x h (a.equiv U t) k

theorem given_apply (ψ : P.FMap) (U : Opens Y) (s : P.obj U) :
    sectionsOf (givenEquiv a ψ) U s = ψ.app U s := rfl

theorem operator_apply [∀ y, IsLocalRing (L y)] (r : Representatives L)
    (σ : Operator L 1) (U : Opens Y) (s : Sec L U) :
    sectionsOf (operatorEquiv r σ) U s = σ.app U s := rfl

#print axioms atlas
#print axioms supplied
#print axioms givenEquiv
#print axioms operatorEquiv
#print axioms intoSupplied
#print axioms given_apply
#print axioms operator_apply

end
end FrobBridge
