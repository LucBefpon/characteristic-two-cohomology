import TargetBridgeExtension

/-! Recover coordinates on the given immersion in the original
localization sheaf. This equality is independent of a fraction field. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Char2Atlas QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R Y : Type} [Field K] [CommRing R] [Algebra K R] [TopologicalSpace Y]
    {P : LRS K Y} {U : Set R} (i : Hom (openSpec K (zariski U)) P)
    (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]

abbrev openSection (K : Type) [Field K] [Algebra K R] (W : Opens (zariski U)) :
    R →ₐ[K] (openSpec K (zariski U)).obj W :=
  Fractions.coord (Subtype.val : zariski U → PrimeSpectrum R) K W

theorem coord_iff {V : Opens Y} (s : P.obj V) (r : R) :
    i.onSections Q V s = restrict le_top (openCoord K Q U r) ↔
      i.pull V s = openSection K (preimage i.cont V) r := by
  let W := preimage i.cont V
  let e := Fractions.compare (Subtype.val : zariski U → PrimeSpectrum R)
    continuous_subtype_val K Q W
  have h : e (openSection K W r) = restrict le_top (openCoord K Q U r) :=
    sec_ext fun x => Fractions.toSec_coord _ K Q W r x
  exact Iff.intro (fun u => e.injective (u.trans h.symm)) (fun u => (congrArg e u).trans h)

variable [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)]
    (g : Generic P) (h : LocallyFT P)

theorem ringed_coord_iff {V : Opens Y} (s : P.obj V) (r : R) :
    (i.toRinged Q g h).app V ((g.cover h).equiv V s) = restrict le_top (openCoord K Q U r) ↔
      i.pull V s = openSection K (preimage i.cont V) r :=
  (congrArg (· = restrict le_top (openCoord K Q U r)) (i.toRinged_app Q g h V s)).to_iff.trans
    (coord_iff i Q s r)

variable {i} [IsDomain R]

theorem coordinates (hi : i.IsOpenImmersion) (hu : (zariski U : Set (PrimeSpectrum R)).Nonempty) :
    ∃ k : PieceMaps g.sheaf hi.param.symm,
      letI := (k.scalar hu).toRingHom.toAlgebra
      ∀ r : R, i.pull hi.image ((k.targetPatch hu (g.cover h)).coord r) =
        openSection K (preimage i.cont hi.image) r := by
  let F := i.toRinged (FractionRing R) g h
  obtain ⟨k,e⟩ := coordinates_of_immersion (g.cover h) F hi.emb (hi.stalks _ g h) hu
  refine ⟨k,?_⟩
  let := (k.scalar hu).toRingHom.toAlgebra
  exact fun r => (ringed_coord_iff i (FractionRing R) g h _ r).mp (e r)

#print axioms coord_iff
#print axioms ringed_coord_iff
#print axioms coordinates

end
end TargetBridge
