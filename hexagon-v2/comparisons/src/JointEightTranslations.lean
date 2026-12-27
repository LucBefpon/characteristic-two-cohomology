import JointEightArrow
import TargetBridgeTranslations
import FrobBridgeFactor

/-! The translations in the canonical identities are precisely the
given product specializations, as locally ringed maps. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K R Y A D : Type} [Field K] [CharP K 2] [TopologicalSpace Y] {P : LRS K Y}
    [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (g : Generic P) (h : LocallyFT P)
    {ψ : g.sheaf.FMap}

variable [CommRing R] [Algebra K R] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {B : G.Flag} {d : B.Data} {X : G.AlgebraAction R}
    [Algebra R g.E] [IsScalarTower K R g.E] [IsFractionRing R g.E]
    [∀ y, IsLocalRing (g.sheaf.stalks y)] (α : Action X g.sheaf.stalks)

def translationOn (v : G.Point K) : absoluteSpace P ≅ absoluteSpace P :=
  (targetIso g h).symm ≪≫ givenTranslation (g.cover h) α v ≪≫ targetIso g h

theorem actual_canonical
    (k : FrobBridge.Canonical d (givenTranslation (g.cover h) α)
      (algebraMap K (P.obj ⊤)) (givenEquiv (g.cover h) ψ)) :
    FrobBridge.Canonical d (translationOn g h α) (algebraMap K (P.obj ⊤)) (actual g ψ) := by
  refine ⟨(retract_iff _).mpr ?_,?_,?_⟩
  · intro U s
    exact (retract_iff (givenEquiv (g.cover h) ψ)).mp k.retract U s
  · intro t
    apply (along_iff _ _ _).mpr
    intro U s
    have e := (along_iff _ _ _).mp (k.torus t)
    exact e U s
  · intro β hb u
    obtain ⟨ν,hν⟩ := k.root β hb u
    refine ⟨actual g ((givenEquiv (g.cover h)).symm ν),fun t => ?_⟩
    apply (along_iff _ _ _).mpr
    intro U s
    have e := (along_iff _ _ _).mp (hν t)
    exact e U s

variable [TopologicalSpace D] {M : LRS K D} {b : Binary P (Spec K A) M} {a : LRS.Hom M P}
    {U : Set R} {i : LRS.Hom (openSpec K (zariski U)) P}
    (mv : ∀ v y, atGroup b a v y = α.move v y)
    (hi : i.IsOpenImmersion) (o : g.sheaf.Patch R hi.image)
    (hc : ∀ r, i.pull hi.image (o.coord r) = openSection K (preimage i.cont hi.image) r)
    (ho : (hi.image : Set Y).Nonempty) (he : Equivariant X b a i)

include mv hc ho he in
theorem translation_slice (v : G.Point K) (t : Y) :
    arrow (g.slice h b a t v) = arrow (g.chartMap h t) ≫ (translationOn g h α v).hom := by
  apply ext_res
  · exact funext fun q => (g.slice_pt h b a t v q).trans (mv _ _)
  · intro V _ s
    exact (g.slice_pull h α mv hi o hc ho he t v (V := V) (W := α.pre v V)
      (fun _ m => m) s).symm

#print axioms actual_canonical
#print axioms translation_slice
end JointEight
end
