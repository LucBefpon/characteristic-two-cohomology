import TargetBridgeEquivalence
import TargetBridgeCover
import TargetBridgeHom
import Char2AtlasQuasiDescent

/-! A locally ringed map from a spectrum, or any open of it, supplies
the atlas pullback on all opens. The formula uses the original map. -/
namespace TargetBridge.LRS.Hom
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {Y Z R : Type} [TopologicalSpace Y] [TopologicalSpace Z] [CommRing R]
    {p : Z → PrimeSpectrum R} {hp : Continuous p}
    {K : Type} [Field K] [Algebra K R] {P : LRS K Y}
    (f : Hom (Fractions.space p hp K) P)
    (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    (g : Generic P) {U V : Opens Y}

def onSections (U : Opens Y) :
    P.obj U →ₐ[K] Sec (Fractions.model p K Q) (preimage f.cont U) :=
  (Fractions.compare p hp K Q _).toAlgHom.comp (f.pull U)

theorem onSections_natural (i : V ≤ U) (s : P.obj U) :
    restrict (preimage_le f.cont i) (f.onSections Q U s) = f.onSections Q V (P.res i s) :=
  (Fractions.compare_natural p hp K Q (preimage_le f.cont i) (f.pull U s)).trans
    (congrArg (Fractions.compare p hp K Q (preimage f.cont V)) (f.natural i s))

theorem onSections_germ (z : Z) (m : f.pt z ∈ U) (s : P.obj U) :
    Char2Atlas.germ (Fractions.model p K Q) ⟨z,m⟩ (f.onSections Q U s) =
      Fractions.atBase K Q (p z) (f.map z (P.germ m s)) :=
  (Fractions.compare_germ p hp K Q (U := preimage f.cont U) (f.pull U s) ⟨z,m⟩).trans
    (congrArg (Fractions.atBase K Q (p z)) (f.pull_germ z m s))

theorem onSections_local (U : Opens Y) (z : Z) (m : f.pt z ∈ U) (s : P.obj U)
    (hu : IsUnit (Char2Atlas.germ (Fractions.model p K Q) ⟨z,m⟩ (f.onSections Q U s))) :
    ∃ (W : Opens Y) (_ : f.pt z ∈ W) (i : W ≤ U), IsUnit (P.res i s) := by
  rw [f.onSections_germ] at hu
  apply P.unit_near m s
  apply (f.unit z _).mp
  have e := hu.map (Fractions.atBase K Q (p z)).symm
  exact (congrArg IsUnit ((Fractions.atBase K Q (p z)).symm_apply_apply
    (f.map z (P.germ m s)))).mp e

theorem hasPullback : g.sheaf.HasPullback (Fractions.model p K Q) f.pt :=
  ⟨f.cont, f.onSections Q, fun i s => f.onSections_natural Q i s, f.onSections_local Q⟩

variable [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P)

def toRinged : RingedMap g.sheaf.stalks (Fractions.model p K Q) :=
  (g.cover h).morphism (f := f.pt) f.cont (f.onSections Q)
    (fun i s => f.onSections_natural Q i s) (f.onSections_local Q)

theorem toRinged_app (U : Opens Y) (s : P.obj U) :
    (f.toRinged Q g h).app U ((g.cover h).equiv U s) = f.onSections Q U s := by
  exact congrArg (f.onSections Q U) (((g.cover h).equiv U).symm_apply_apply s)

#print axioms onSections_germ
#print axioms onSections_natural
#print axioms hasPullback
#print axioms toRinged
#print axioms toRinged_app

end
end TargetBridge.LRS.Hom
