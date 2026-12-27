import TargetBridgeOpenRinged
import FrobBridgeImmersion
import FrobBridgeStalk

/-! Compare the original locally ringed arrow over K with the absolute
one used by the marked splitting theorem. Both comparison isomorphisms
are over the identity of points. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 140000

variable {K Y Z R : Type} [Field K] [CharP K 2] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : LRS K Y} {S : LRS K Z} [CommRing R] [Algebra K R]

/-- Forget the structural K-algebras, retaining all the original stalks. -/
abbrev absoluteSpace (P : LRS K Y) : Space where
  pts := Y
  obj := P.obj
  res i := (P.res i).toRingHom
  res_id := P.id
  res_comp := P.comp
  glue := P.glue
  two U := two_zero K (P.obj U)
  stalk := P.stalk
  germ h := (P.germ h).toRingHom
  germ_res := by intro U V i x m s; exact P.germ_res i m s
  rep := P.rep
  eq_germ := P.eq

def arrow (f : LRS.Hom P S) : absoluteSpace P ⟶ absoluteSpace S where
  pt := f.pt
  cont := f.cont
  app U := (f.pull U).toRingHom
  natural i s := f.natural i s
  localOnGerms _ x m s hu := (f.unit x _).mp ((congrArg IsUnit (f.pull_germ x m s)).mp hu)

theorem arrow_stalk (f : LRS.Hom P S) (x : Y) :
    stalkMap (arrow f) x = (f.map x).toRingHom :=
  (stalk_exists _ _).unique (stalk_exists _ _).exists.choose_spec
    (fun _ m s => (f.pull_germ x m s).symm)

variable (K) (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q]
    [IsFractionRing R Q] (U : Set R)

def sourceIso : FrobBridge.source K Q U ≅ absoluteSpace (openSpec K (zariski U)) where
  hom := {
    pt := id
    cont := continuous_id
    app := fun (W : Opens (zariski U)) => (openCompare K Q (U := U) W).toRingEquiv.toRingHom
    natural _ _ := rfl
    localOnGerms W x m s hu :=
      (isUnit_map_iff (Fractions.atBase K Q x.val) (s.val ⟨x,m⟩)).mp hu }
  inv := {
    pt := id
    cont := continuous_id
    app := fun (W : Opens (zariski U)) => (openCompare K Q (U := U) W).symm.toRingEquiv.toRingHom
    natural := by
      intro W V i s
      change Opens (zariski U) at W V
      apply (openCompare K Q (U := U) V).injective
      change restrict i (openCompare K Q (U := U) W ((openCompare K Q (U := U) W).symm s)) =
        openCompare K Q (U := U) V ((openCompare K Q (U := U) V).symm (restrict i s))
      erw [AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
    localOnGerms := by
      intro W x m s hu
      change Opens (zariski U) at W
      have h := hu.map (Fractions.atBase K Q x.val)
      have e := congrArg (germ (openRings K Q U) (⟨x,m⟩ : W)) ((openCompare K Q (U := U) W).apply_symm_apply s)
      exact (congrArg IsUnit e).mp h }
  hom_inv_id := hom_ext rfl (heq_of_eq (funext fun (W : Opens (zariski U)) =>
    RingHom.ext fun s => (openCompare K Q (U := U) W).apply_symm_apply s))
  inv_hom_id := hom_ext rfl (heq_of_eq (funext fun (W : Opens (zariski U)) =>
    RingHom.ext fun s => (openCompare K Q (U := U) W).symm_apply_apply s))

variable {K U} [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)]
    (g : Generic P) (h : LocallyFT P)

def targetIso : supplied (g.cover h) ≅ absoluteSpace P where
  hom := {
    pt := id
    cont := continuous_id
    app := fun (W : Opens Y) => RingHom.id (P.obj W)
    natural _ _ := rfl
    localOnGerms := by
      intro W x m s hu
      change Y at x
      change x ∈ W at m
      exact (isUnit_map_iff (g.stalkIso h x) (P.germ m s)).mp
        ((congrArg IsUnit (g.germ_commutes h m s)).mpr hu) }
  inv := {
    pt := id
    cont := continuous_id
    app := fun (W : Opens Y) => RingHom.id (P.obj W)
    natural _ _ := rfl
    localOnGerms _ x m s hu :=
      (congrArg IsUnit (g.germ_commutes h m s)).mp (hu.map (g.stalkIso h x)) }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem immersion_square (i : LRS.Hom (openSpec K (zariski U)) P) :
    (sourceIso K Q U).hom ≫ arrow i =
      immersion (g.cover h) (i.toRinged Q g h) ≫ (targetIso g h).hom := by
  refine hom_ext rfl ?_
  exact heq_of_eq (funext fun W => RingHom.ext fun s => (i.toRinged_app Q g h W s).symm)

#print axioms arrow_stalk
#print axioms sourceIso
#print axioms targetIso
#print axioms immersion_square
end JointEight
end
