import FrobBridgeSupportResult
import TargetBridgeCoordinates

/-! Retain the preselected marked source and affine operators. Start at
the all-target clause of that selection, using the actual product and
the actual open immersion. No second application at the mark. -/
noncomputable section
namespace JointEight
open TopologicalSpace Char2Atlas QuotAtlas TargetBridge TargetBridge.LRS FrobBridge
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 175000

variable {K A R Y D : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {red : G.Reductive} {B : G.Flag} {d : B.Data} {X : G.AlgebraAction R}
    {j : R →ₐ[K] A} {C : R →+ R} {H : Further X}
    (base : Base.Splits d X C) (m : SourceAndTargets red d X j C H)
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
    {b : Binary P (Spec K A) M} {a : Hom M P} {i : Hom (openSpec K (zariski (charts j))) P}
    (aff : AffineOpens P) (sep : Separated P) (hi : i.IsOpenImmersion) (he : Equivariant X b a i)

include sep he in
theorem at_embedding :
    let h := aff.locally
    let g := h.generic
    let c := g.cover h
    letI := local_of_cover c.charts c.cover
    ∃ (_ : Algebra R g.E) (_ : IsScalarTower K R g.E) (_ : IsFractionRing R g.E)
      (o : g.sheaf.Patch R hi.image) (α : Action X g.sheaf.stalks) (ψ : g.sheaf.FMap),
      (∀ r, i.pull hi.image (o.coord r) = openSection K (preimage i.cont hi.image) r) ∧
      (∀ v y, atGroup b a v y = α.move v y) ∧ H g.E Y g.sheaf.stalks α ∧
      ∀ (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q],
        AtTarget c (i.toRinged Q g h) (onSource m Q) o d α C (base g.E).choose (onSpec base g.E) ψ := by
  intro h g c
  let := local_of_cover c.charts c.cover
  let := m.choose
  let := productDomain red g.E
  let : ∀ t, IsDomain (g.T h t ⊗[K] A) := fun t => Product.chartDomain (g.T h t) A
  obtain ⟨_,_,_,_,_,_,_,targets⟩ := onSource_spec m (FractionRing R)
  obtain ⟨emb,iso,_,diagonal,pull,pts⟩ := aff.inputs (FractionRing R) red sep hi he
  obtain ⟨k,coord,α,_,move,_,extra,_,_,_,_,_,δ,τ,ψ,ext,_,ht⟩ :=
    targets g.E Y Y g.sheaf (g.T h) c (i.toRinged (FractionRing R) g h) emb iso diagonal
      (fun t => (g.onProduct h b a t).pt) pull pts
  let hu := m.choose_spec.choose
  let := (k.scalar hu).toRingHom.toAlgebra
  let := k.tower hu
  let := k.fraction c hu
  let o : g.sheaf.Patch R hi.image := k.targetPatch hu c
  have original (r : R) :
      i.pull hi.image (o.coord r) = openSection K (preimage i.cont hi.image) r :=
    (ringed_coord_iff i (FractionRing R) g h _ r).mp (coord r)
  have uniform := (ht.uniform ext base).2
  refine ⟨inferInstance,inferInstance,inferInstance,o,α,ψ,original,g.move_eq h move,extra,?_⟩
  intro Q _ _ _ _ _
  exact atTarget c (i.toRinged Q g h) (hi.stalks Q g h) (O := hi.image)
    (Set.ext fun _ => Iff.rfl) (o := o)
    (fun r => (ringed_coord_iff i Q g h _ r).mpr (original r))
    (onSource m Q) (onSource_coords m Q) uniform.result

#print axioms at_embedding
end JointEight
end
