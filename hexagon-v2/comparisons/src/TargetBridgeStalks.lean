import TargetBridgePullback
import TargetBridgeImmersion
import QuotAtlasStalkIso

/-! For an open immersion the induced RingedMap has the same points,
and its stalk isomorphisms are the original ones in the two models. -/
namespace TargetBridge.LRS.Hom
open TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {Y Z R : Type} [TopologicalSpace Y] [TopologicalSpace Z] [CommRing R]
    {p : Z → PrimeSpectrum R} {hp : Continuous p}
    {K : Type} [Field K] [Algebra K R] {P : LRS K Y}
    {f : Hom (Fractions.space p hp K) P}
    (hf : f.IsOpenImmersion) (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q]
    [IsScalarTower K R Q] [IsFractionRing R Q] (g : Generic P)
    [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P)

include hf in
theorem IsOpenImmersion.stalks : StalkIso (f.toRinged Q g h) := by
  intro z
  let e := AlgEquiv.ofBijective (f.map z) (hf.iso z)
  refine ⟨((g.stalkIso h (f.pt z)).symm.trans e).trans (Fractions.atBase K Q (p z)), ?_⟩
  intro W m t
  obtain ⟨s,rfl⟩ := ((g.cover h).equiv W).surjective t
  rw [f.toRinged_app]
  refine Eq.trans ?_ (f.onSections_germ Q z m s).symm
  have k := (g.stalkIso h (f.pt z)).symm_apply_apply (P.germ m s)
  have l := congrArg (g.stalkIso h (f.pt z)).symm (g.germ_commutes h m s).symm
  exact congrArg (Fractions.atBase K Q (p z)) (congrArg (f.map z) (l.trans k))

#print axioms IsOpenImmersion.stalks

end
end TargetBridge.LRS.Hom
