import JointEightSourceAction
import JointEightTranslations

/-! The equivariance square for the actual two translations and the
actual immersion. It is enough to compare values in the generic stalk
of P using the R-algebra structure produced by this immersion. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptEmbedding (translate)
set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 145000

variable {K R Y A D : Type} [Field K] [CommRing R] [Algebra K R] [TopologicalSpace Y]
    {P : LRS K Y} (g : Generic P) {U : Set R} {i : LRS.Hom (openSpec K (zariski U)) P}
    (hi : i.IsOpenImmersion) [Algebra R g.E] [IsScalarTower K R g.E] [IsFractionRing R g.E]
    (o : g.sheaf.Patch R hi.image)
    (hc : ∀ r, i.pull hi.image (o.coord r) = openSection K (preimage i.cont hi.image) r)
    (ho : (hi.image : Set Y).Nonempty)

include hc ho in
theorem immersion_value {V : Opens Y} (s : P.obj V) (x : preimage i.cont V) :
    (i.onSections g.E V s).val x = g.sheaf.gen ⟨i.pt x.val,x.property⟩ s := by
  let : IsDomain R := Function.Injective.isDomain (algebraMap R g.E) (IsFractionRing.injective R g.E)
  let := (zariski U).isOpenEmbedding'.preirreducibleSpace
  obtain ⟨t,e,ht⟩ := g.test_lift hi o hc ho (AlgHom.id K g.E)
  let z : PrimeSpectrum g.E := ⊥
  let q := (asMap t).pt z
  have pt : i.pt q = g.η := congrArg (fun f => LRS.Hom.pt f z) e
  have m := generic_mem g.point (U := V) ⟨i.pt x.val,x.property⟩
  have n : i.pt q ∈ V := pt.symm ▸ m
  let y : preimage i.cont V := ⟨q,n⟩
  have eq : (i.onSections g.E V s).val y = (Fractions.atBase K g.E q.val
      (i.map q (P.germ n s)) : g.E) :=
    congrArg Subtype.val (i.onSections_germ g.E q n s)
  rw [constant_field (i.onSections g.E V s) x y,eq]
  apply (TargetBridge.Chart.atCoord K z).injective
  exact (Fractions.eval_field t.val (RingHom.id g.E) (fun r => DFunLike.congr_fun ht.symm r)
    z (i.map q (P.germ n s))).symm.trans (LRS.Hom.of_eq e z n m s)

variable [CharP K 2] [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P)
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    [∀ y, IsLocalRing (g.sheaf.stalks y)] (α : Action X g.sheaf.stalks)
    [TopologicalSpace D] {M : LRS K D} {b : Binary P (Spec K A) M} {a : LRS.Hom M P}
    (mv : ∀ v y, atGroup b a v y = α.move v y) (he : Equivariant X b a i)

include hc ho mv he in
theorem action_square (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q]
    [IsFractionRing R Q] (w : (Base.action X Q).Invariant ⊤ (zariski U : Set (PrimeSpectrum R)))
    (v : G.Point K) :
    arrow i ≫ (translationOn g h α v).hom = (translatedOpen Q w v).hom ≫ arrow i := by
  have w' : (Base.action X g.E).Invariant ⊤ (zariski U : Set (PrimeSpectrum R)) := w
  have same : (translatedOpen Q w v).hom = (translatedOpen g.E w' v).hom := by
    rw [open_translation,open_translation]
  rw [same]
  let β := (Base.action X g.E).onOpen w'
  apply ext_res
  · funext x
    obtain ⟨z,ez,hz⟩ := he.translate hi x v
    exact (mv v (i.pt x)).symm.trans (ez.trans (congrArg i.pt (Subtype.ext hz)))
  intro V k s
  change Opens Y at V
  change P.obj V at s
  let W := α.pre v V
  let L := β.pre v (preimage i.cont V)
  let r := (g.cover h).pullTo α v (U := V) (V := W) (fun _ m => m) s
  change L ≤ preimage i.cont W at k
  apply (openCompare K g.E (U := U) L).injective
  change openCompare K g.E (U := U) L ((openSpec K (zariski U)).res k (i.pull W r)) =
    openCompare K g.E (U := U) L ((openCompare K g.E (U := U) L).symm
      (β.pullSection v (preimage i.cont V) (i.onSections g.E V s)))
  rw [AlgEquiv.apply_symm_apply]
  apply sec_ext
  intro x
  let x' : preimage i.cont W := ⟨x.val,k x.property⟩
  let y : preimage i.cont V := ⟨β.move v x.val,x.property⟩
  let z : W := ⟨i.pt x.val,x'.property⟩
  have e := congrArg (fun u : Sec g.sheaf.stalks W => u.val z)
    ((g.cover h).pullTo_apply α v (U := V) (V := W) (fun _ m => m) s)
  exact (immersion_value g hi o hc ho r x').trans
    (e.trans (congrArg (translate X g.E v) (immersion_value g hi o hc ho s y).symm))

#print axioms immersion_value
#print axioms action_square
end JointEight
end
