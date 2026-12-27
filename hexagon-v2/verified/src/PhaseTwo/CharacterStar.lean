import PhaseTwo.CharacterStarOrbit
import PhaseTwo.CharacterStarSections

/-! # The characters of Theorem B, in every chart and for every Levi realization -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000
open GroundCharacter GroundFiltration
open CharTwo.AstraSprint.Levi (IsLevi)
open CartanStar
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {H : AffineGroup K A} (redH : H.Reductive)
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP L 2] [IsAlgClosed L] {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)
variable (d : F.Data)

structure Invariants (redH : H.Reductive) (hs : UpperField.Matches F ρ) (d : F.Data) :
    Prop where
  descend : ∀ [Normal K E], ∃! a : (E ≃ₐ[K] E) →* (F.P ≃ₗ[ℤ] F.P),
    CartanStar.action redH F = a.comp (AlgEquiv.restrictNormalHom E)
  rings : ∀ τ, Rings redH ρ ρ (onLattice redH hs τ)
  series : ∀ τ, mapSeries (onLattice redH hs τ) (sectionSeries (redH.extendField E) d ρ) =
    sectionSeries (redH.extendField E) d ρ
  summands : ∀ τ (i : d.Λ), ∃ j : d.Λ, j.val = onLattice redH hs τ i.val ∧
    d.charDegree j = d.charDegree i ∧
    reindex (onLattice redH hs τ) (sectionChar (σ := ρ) (redH.extendField E) d i) =
      sectionChar (σ := ρ) (redH.extendField E) d j
  ambient : ∀ {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K B} (ι : H.Hom G) (red : G.Reductive),
    IsLevi (ι.scalarExtension (AlgebraicClosure K)) →
    ∀ τ, Restriction redH ι red ρ ρ (onLattice redH hs τ)

theorem invariants : Invariants redH hs d := by
  refine ⟨fun [_] => ⟨onLattice redH hs,factor redH hs,unique redH hs⟩,
    fun τ => invariant_rings redH hs (liftTo L τ),fun τ => ?_,fun τ i => ?_,
    fun ι r h τ => invariant_levi redH ι r hs h (liftTo L τ)⟩
  · exact (invariant_rings redH hs (liftTo L τ)).sections redH hs hs d d
  let σ := liftTo L τ
  refine ⟨basedLabel redH d σ i,rfl,?_,section_star redH hs d σ i⟩
  change (d.degree (based redH F σ i.val)).toNat = (d.degree i.val).toNat
  rw [based_degree]

variable {D : Type} [Field D] [Algebra K D] [CharP D 2] [Algebra D L] [IsScalarTower K D L]
    {F' : ((H.extendField D).extendField L).Flag}
    {τ : (splitTorus D F'.rank).Hom (H.extendField D).frobeniusTwist}
    (ht : UpperField.Matches F' τ)
variable (d' : F'.Data)

structure Comparison (redH : H.Reductive) (d : F.Data) (d' : F'.Data)
    (ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist)
    (τ : (splitTorus D F'.rank).Hom (H.extendField D).frobeniusTwist) : Prop where
  rings : Rings redH ρ τ (compareWeights redH F F')
  series : mapSeries (compareWeights redH F F') (sectionSeries (redH.extendField D) d' τ) =
    sectionSeries (redH.extendField E) d ρ
  summands : ∀ j : d'.Λ, d.charDegree (compareLabels redH d d' j) = d'.charDegree j ∧
    reindex (compareWeights redH F F') (sectionChar (σ := τ) (redH.extendField D) d' j) =
      sectionChar (σ := ρ) (redH.extendField E) d (compareLabels redH d d' j)
  equivariant : ∀ (σ : L ≃ₐ[K] L) (a : F'.P),
    compareWeights redH F F' (based redH F' σ a) =
      based redH F σ (compareWeights redH F F' a)
  ambient : ∀ {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K B} (ι : H.Hom G) (red : G.Reductive),
    IsLevi (ι.scalarExtension (AlgebraicClosure K)) →
    Restriction redH ι red ρ τ (compareWeights redH F F')

include hs ht in
theorem comparison_full : Comparison redH d d' ρ τ := by
  let s := (redH.extendField D).extendField L
  have h := compare_rings redH hs ht
  exact ⟨h,h.sections redH hs ht d d',fun j =>
    ⟨((bridge H E D L).matching s F F').char_degree d d' s j,section_compare redH hs d ht d' j⟩,
    fun σ a => compare_based redH σ a,fun ι r he => compare_levi redH ι r hs he ht⟩

end
end PhaseTwo.CharacterStar
