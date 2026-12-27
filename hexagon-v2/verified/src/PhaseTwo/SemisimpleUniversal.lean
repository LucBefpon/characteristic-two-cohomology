import PhaseTwo.SemisimpleCover
import PhaseTwo.CoverAscent
import PhaseTwo.CoverUniversalFieldMaps

/-!
# The universal property over the original field

Simple connectivity for a semisimple group is invariant under arbitrary
extension of the ground field. The simply connected cover is initial among
connected reductive central covers. The existence part of this universal
property also characterizes it.
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
open _root_.PhaseTwo.CoverField

theorem simplyConnected_extension_iff (L : Type) [Field L] [Algebra K L] (hs : Semisimple G) :
    SimplyConnected (G.extendField L) ↔ SimplyConnected G :=
  ⟨SimplyConnected.descend,fun h => SimplyConnected.ascend L hs (h.geometric hs)⟩

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : AffineGroup K B} {Z : AffineGroup K C} {π : Y.Hom G} {ρ : Z.Hom G}
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]

omit [Algebra.FiniteType K C] in
theorem SchemeCover.scalar (L : Type) [Field L] [Algebra K L]
    (h : SchemeCover π) (hs : Semisimple G) : SchemeCover (π.scalarExtension L) := by
  have hy := (semisimple_isogeny_iff hs.reductive h.reductive h.isogeny).mpr hs
  exact h.extend ((simplyConnected_extension_iff L hy).mpr h.simply)

omit [Algebra.FiniteType K A] in
theorem SimplyConnected.lift (hs : Semisimple Y) (h : SimplyConnected Y)
    (π : Y.Hom G) (hρ : CentralIsogeny ρ) : ∃! f : Y.Hom Z, ρ.comp f = π :=
  lift_map π hs (h.geometric hs) hρ

theorem SchemeCover.universal (h : SchemeCover π) (hs : Semisimple G)
    (hz : Z.Reductive) (hρ : CentralIsogeny ρ) : ∃! f : Y.Hom Z, ρ.comp f = π :=
  universal_semisimple (h.scalar (AlgebraicClosure K) hs) hs hz hρ

theorem SchemeCover.lift_is_cover (h : SchemeCover π) (hs : Semisimple G)
    (hz : Z.Reductive) (hρ : CentralIsogeny ρ) {f : Y.Hom Z} (hf : ρ.comp f = π) :
    SchemeCover f :=
  lift_ground_cover h (h.scalar (AlgebraicClosure K) hs).simply hz hρ hf

theorem SchemeCover.compare (h : SchemeCover π) (hs : Semisimple G) (q : SchemeCover ρ) :
    ∃! e : Y.Isomorphism Z, ρ.comp e.hom = π :=
  compare_semisimple (h.scalar (AlgebraicClosure K) hs) hs (q.scalar (AlgebraicClosure K) hs)

omit [Algebra.FiniteType K A] [Algebra.FiniteType K C] in
theorem reductive_cancel (hy : Y.Reductive) (hρ : CentralIsogeny ρ)
    {f g : Y.Hom Z} (he : ρ.comp f = ρ.comp g) : f = g := by
  let L := AlgebraicClosure K
  apply field_hom_injective L
  apply Cover.hom_ext (hy.extendField L) ((centralIsogeny_extension_iff L ρ).mpr hρ)
  rw [← field_comp,← field_comp,he]

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem central_composite (hz : Z.Reductive) (hπ : CentralIsogeny π)
    {f : Z.Hom Y} (hf : CentralIsogeny f) : CentralIsogeny (π.comp f) := by
  let L := AlgebraicClosure K
  apply centralIsogeny_of_extension L
  rw [field_comp]
  exact central_comp (hz.extendField L) ((centralIsogeny_extension_iff L π).mpr hπ)
    ((centralIsogeny_extension_iff L f).mpr hf)

omit [Algebra.FiniteType K C] in
theorem schemeCover_iff_initial (hs : Semisimple G) (hy : Y.Reductive) (hπ : CentralIsogeny π) :
    SchemeCover π ↔
      ∀ ⦃U : Type⦄ [CommRing U] [Algebra K U] [Algebra.FiniteType K U]
        ⦃X : AffineGroup K U⦄ (q : X.Hom G),
        X.Reductive → CentralIsogeny q → ∃ f : Y.Hom X, q.comp f = π := by
  refine ⟨fun h _ _ _ _ _ _ hx hq => (h.universal hs hx hq).exists,?_⟩
  intro hall
  refine ⟨hy,hπ,?_⟩
  intro U _ _ _ X ρ hx hρ
  obtain ⟨f,hf⟩ := hall (π.comp ρ) hx (central_composite hx hπ hρ)
  have hr : ρ.comp f = Hom.id Y := reductive_cancel hy hπ hf
  have hl : f.comp ρ = Hom.id X := by
    apply reductive_cancel hx hρ
    change (ρ.comp f).comp ρ = _
    rw [hr]
    rfl
  exact ⟨⟨ρ,f,hl,hr⟩,rfl⟩

end
end PhaseTwo.DerivedCover
