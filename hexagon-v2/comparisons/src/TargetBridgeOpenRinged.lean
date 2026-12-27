import TargetBridgeCoordinates

/-! Transport the actual maps of open spectra to the quotient's
RingedMap and compute the result on all opens and on coordinates. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Char2Atlas QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {U : Set R} {V : Set S} (E Q : Type)
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]

abbrev openCompare (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] (W : Opens (zariski U)) :
    (openSpec K (zariski U)).obj W ≃ₐ[K] Sec (openRings K E U) W :=
  Fractions.compare (Subtype.val : zariski U → PrimeSpectrum R) continuous_subtype_val K E W

variable (f : Hom (openSpec K (zariski V)) (openSpec K (zariski U)))

def openRinged : RingedMap (openRings K E U) (openRings K Q V) where
  pt := f.pt
  cont := f.cont
  app W := (f.onSections Q W).comp (openCompare K E W).symm.toAlgHom
  natural := by
    intro W B i s
    obtain ⟨r,rfl⟩ := (openCompare K E W).surjective s
    have e : restrict i (openCompare K E W r) =
        openCompare K E B ((openSpec K (zariski U)).res i r) := rfl
    change restrict _ (f.onSections Q W ((openCompare K E W).symm (openCompare K E W r))) =
      f.onSections Q B ((openCompare K E B).symm (restrict i (openCompare K E W r)))
    rw [e,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply]
    exact f.onSections_natural Q i r
  localOnGerms := by
    intro W z m s h
    let r := (openCompare K E W).symm s
    obtain ⟨B,n,i,hr⟩ := f.onSections_local Q W z m r h
    have hu := hr.map ((openSpec K (zariski U)).germ n)
    rw [LRS.germ_res] at hu
    have e : germ (openRings K E U) ⟨f.pt z,m⟩ s =
        Fractions.atBase K E (f.pt z).val ((openSpec K (zariski U)).germ m r) :=
      congrArg (germ (openRings K E U) ⟨f.pt z,m⟩) ((openCompare K E W).apply_symm_apply s).symm
    exact (congrArg IsUnit e).mpr (hu.map _)

theorem openRinged_app (W : Opens (zariski U)) (s : (openSpec K (zariski U)).obj W) :
    (openRinged E Q f).app W (openCompare K E W s) =
      openCompare K Q (preimage f.cont W) (f.pull W s) :=
  congrArg (f.onSections Q W) ((openCompare K E W).symm_apply_apply s)

theorem openMap_gives (u : R →ₐ[K] S)
    (m : ∀ q : zariski V, comap u.toRingHom q.val ∈ zariski U) :
    Gives (openRinged E Q (openMap u m)) ((IsScalarTower.toAlgHom K S Q).comp u) := by
  let k := openMap u m
  intro x r
  have e : openCompare K E (U := U) ⊤ (openSection K ⊤ r) = openCoord K E U r :=
    sec_ext fun y => Fractions.toSec_coord _ K E _ r y
  have h := (congrArg ((openRinged E Q k).app ⊤) e.symm).trans
    (openRinged_app E Q k ⊤ (openSection K ⊤ r))
  have l : k.map x ((openSpec K (zariski U)).germ (U := ⊤) (y := k.pt x) trivial
      (openSection K ⊤ r)) = Chart.atCoord K x.val (u r) := Spec.map_coord u x.val r
  have he := (k.onSections_germ Q x (U := ⊤) trivial (openSection K ⊤ r)).trans
    ((congrArg (Fractions.atBase K Q x.val) l).trans (Fractions.on_base K Q x.val (u r)))
  exact (congrFun (congrArg Subtype.val h) ⟨x,trivial⟩).trans (congrArg Subtype.val he)

#print axioms openCompare
#print axioms openRinged
#print axioms openRinged_app
#print axioms openMap_gives

end
end TargetBridge
