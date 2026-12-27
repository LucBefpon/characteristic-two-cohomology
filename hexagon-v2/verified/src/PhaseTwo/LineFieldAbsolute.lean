import PhaseTwo.LineFieldJoin
import PhaseTwo.DLineField
import PhaseTwo.DRationalField

/-! # The universal line criterion and the minimal generic extensions -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open PointField
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)

theorem rational_lines :
    (∀ v : Null G, ∃! φ, Canonical red v φ) ↔
      ∀ p : G.Cone →ₐ[K] K, ∃! y, Paired red p y := by
  constructor
  · intro h p
    obtain ⟨v,rfl⟩ := (nullPoints G).surjective p
    exact (forward_trivial red (atNull v)).mp (le_bot_iff.mp
      ((single_point_le red v).trans_eq ((trivial_iff red v).mpr (h v))))
  exact fun h v => (all_points_iff red v).mp fun _ => h _

def LinesEverywhere : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [CharP F 2] (v : Null (G.extendField F)),
    ∃! φ, Canonical (red.extendField F) v φ

theorem lines_iff : LinesEverywhere red ↔ DerivedCover.Absolute red := by
  rw [← fields_forward_iff]
  constructor
  · intro h F _ _ p
    let := charP_of_injective_algebraMap (algebraMap K F).injective 2
    obtain ⟨hc,hi⟩ := Geometric.reductions (R := F) red
    obtain ⟨x,rfl⟩ := (FieldTest.points (G.scalarCone_extends F red.smooth) (R := F)).symm.surjective p
    obtain ⟨y,hy,_⟩ := (rational_lines _).mp (h F) x
    exact ⟨_,(paired_base red F x y).mp hy⟩
  intro h F _ _ _
  apply (rational_lines _).mpr
  intro p
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := F) red
  obtain ⟨y,hy⟩ := h F ((G.scalarCone_extends F red.smooth).point p)
  obtain ⟨q,rfl⟩ := (FieldTest.points (G.scalarI_extends F) (R := F)).symm.surjective y
  have hp := (paired_base red F p q).mpr hy
  exact ⟨q,hp,fun _ e => e.right hp⟩

theorem generic_field_forward [IsDomain G.Cone] [CharP (FractionRing G.Cone) 2] :
    forwardField red (generic K G.Cone) = ⊥ ↔ DerivedCover.Absolute red :=
  (forward_trivial red _).trans (forward_generic_iff red)

theorem generic_field_backward [IsDomain G.Involutions] [CharP (FractionRing G.Involutions) 2] :
    backwardField red (generic K G.Involutions) = ⊥ ↔ DerivedCover.Absolute red :=
  (backward_trivial red _).trans (backward_generic_iff red)

end
end PhaseTwo.LineField
