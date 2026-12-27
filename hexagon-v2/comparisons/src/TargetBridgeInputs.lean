import TargetBridgeAction
import TargetBridgeStalks
import TargetBridgeSeparated
import TargetBridgeNeighborhood

/-! Put the inputs of QuotAtlas together, starting from an integral
normal locally finite type space with affine open immersions. No generic
point, field, choice of target charts or map on chart products is supplied. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo Char2Atlas QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 150000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {G : AffineGroup K A} {U : Set R} {X : G.AlgebraAction R}
    [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (aff : AffineOpens P)

theorem Generic.section_range (g : Generic P) (h : LocallyFT P) (t : Y)
    (m : ((h.nb t).dom : Set Y).Nonempty) : (g.sheaf.gen m).range = g.T h t := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    have hs : Function.Bijective (g.chart h t).coord := (g.cover h).coord_bijective t
    obtain ⟨u,rfl⟩ := hs.2 s
    change g.sheaf.gen m ((g.chart h t).coord u) ∈ g.T h t
    rw [g.value h t m u]
    exact u.property
  · intro hz
    exact ⟨(g.chart h t).coord ⟨z,hz⟩,g.value h t m ⟨z,hz⟩⟩

variable [∀ y, IsIntegrallyClosed (P.stalk y)]

theorem AffineOpens.charts :
    let h := aff.locally
    let g := h.generic
    ∀ t : Y, IsDomain (g.T h t) ∧ Algebra.FiniteType K (g.T h t) ∧
      IsIntegrallyClosed (g.T h t) ∧ IsFractionRing (g.T h t) g.E ∧
      Function.Bijective (g.chart h t).coord ∧ t ∈ (g.cover h).dom t ∧
      ∀ m : ((g.cover h).dom t : Set Y).Nonempty, (g.sheaf.gen m).range = g.T h t := by
  intro h g t
  exact ⟨inferInstance,g.finite h t,g.normal h t,g.frac h t,(g.cover h).coord_bijective t,
    (h.nb t).mem,g.section_range h t⟩

variable {b : Binary P (Spec K A) M} {a : Hom M P} {i : Hom (openSpec K (zariski U)) P}
    [CharP K 2] [Algebra.FiniteType K A]
    (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]

omit [∀ y, IsIntegrallyClosed (P.stalk y)] in
theorem AffineOpens.inputs (red : G.Reductive) (hs : Separated P)
    (hi : i.IsOpenImmersion) (he : Equivariant X b a i) :
    let h := aff.locally
    let g := h.generic
    let c := g.cover h
    let F : RingedMap g.sheaf.stalks (openRings K Q U) := i.toRinged Q g h
    letI := local_of_cover c.charts c.cover
    letI := productDomain red g.E
    letI : ∀ t, IsDomain (g.T h t ⊗[K] A) := fun t => Product.chartDomain (g.T h t) A
    Topology.IsOpenEmbedding F.pt ∧ StalkIso F ∧
      (∀ (V : Opens Y) (s : P.obj V), F.app V (c.equiv V s) = i.onSections Q V s) ∧
      ClosedDiagonal c.charts ∧
      (∀ t, g.sheaf.HasPullback (Product.source (g.T h t) A) (g.onProduct h b a t).pt) ∧
      ∀ t, OnClosed X c hi.param.symm t (g.onProduct h b a t).pt := by
  intro h g c F
  let := local_of_cover c.charts c.cover
  let := productDomain red g.E
  let : ∀ t, IsDomain (g.T h t ⊗[K] A) := fun t => Product.chartDomain (g.T h t) A
  exact ⟨hi.emb,hi.stalks Q g h,i.toRinged_app Q g h,g.closed h hs,
    fun t => g.product_pull h b a t,g.onClosed h hi he⟩

#print axioms Generic.section_range
#print axioms AffineOpens.charts
#print axioms AffineOpens.inputs

end
end TargetBridge
