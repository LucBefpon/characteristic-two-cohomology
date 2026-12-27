import PhaseTwo.GaloisVectorEmbed
import PhaseTwo.GaloisVectorAction
import CharTwo.VertexGradedRational

/-! # Rational split summands over the intermediate and geometric fields -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction
open Label CharTwo.AffineGroup HeightField TensorProduct.AlgebraTensorModule
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {i : I}
    (h : (HeightField.action E X).rep.Intertwines (HeightField.action E X).rep (s.pr i))
include h

theorem geometric_stable (u : (G.extendField E).Dual) (x : LinearMap.range (s.pr i)) :
    (HeightField.action E X).rep.action u x.val ∈ LinearMap.range (s.pr i) := by
  obtain ⟨y,hy⟩ := x.property
  rw [← hy,(Bar.FiniteGroup.intertwines_all _ _ _).mp h]
  exact ⟨_,rfl⟩

theorem geometric_induce :
    ∃ V : (G.extendField E).Representation (LinearMap.range (s.pr i)),
      V.Intertwines (HeightField.action E X).rep (LinearMap.range (s.pr i)).subtype := by
  apply (HeightField.action E X).rep.induce _ (Submodule.subtype_injective _)
  intro u x
  rw [Submodule.range_subtype]
  exact s.geometric_stable h u x

def geometricRep : (G.extendField E).Representation (LinearMap.range (s.pr i)) :=
  (s.geometric_induce h).choose

theorem geometricRep_intertwines :
    (s.geometricRep h).Intertwines (HeightField.action E X).rep (LinearMap.range (s.pr i)).subtype :=
  (s.geometric_induce h).choose_spec

variable [FiniteDimensional K E] [IsGalois K E]

theorem fixedEmbed_stable (u : (G.extendField (s.field i)).Dual) (x : s.fixedSpace i) :
    (HeightField.action (s.field i) X).rep.action u (s.fixedEmbed i x) ∈ (s.fixedEmbed i).range := by
  rw [s.fixedEmbed_range,← rise_action,s.rise_fixedEmbed,← (Bar.FiniteGroup.intertwines_all _ _ _).mp h,
    x.property.1]

theorem fixed_induce :
    ∃ V : (G.extendField (s.field i)).Representation (s.fixedSpace i),
      V.Intertwines (HeightField.action (s.field i) X).rep (s.fixedEmbed i) :=
  (HeightField.action (s.field i) X).rep.induce _ (s.fixedEmbed_injective i) (s.fixedEmbed_stable h)

/-- The actual rational representation over the field of a geometric label. -/
def fixedRep : (G.extendField (s.field i)).Representation (s.fixedSpace i) :=
  (s.fixed_induce h).choose

theorem fixedEmbed_intertwines :
    (s.fixedRep h).Intertwines (HeightField.action (s.field i) X).rep (s.fixedEmbed i) :=
  (s.fixed_induce h).choose_spec

theorem fixedRep_action (u : (G.extendField (s.field i)).Dual) (x : s.fixedSpace i) :
    ((s.fixedRep h).action u x).val =
      (HeightField.action E X).rep.action (riseDual (s.field i) u) x.val := by
  calc
    _ = rise (s.field i) (s.fixedEmbed i ((s.fixedRep h).action u x)) := (s.rise_fixedEmbed _ _).symm
    _ = _ := by
      rw [← (Bar.FiniteGroup.intertwines_all _ _ _).mp (s.fixedEmbed_intertwines h),
        ← rise_action,s.rise_fixedEmbed]

theorem fixedProject_intertwines :
    (HeightField.action (s.field i) X).rep.Intertwines (s.fixedRep h) (s.fixedProject i) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u z
  apply Subtype.ext
  rw [s.fixedRep_action,s.fixedProject_apply,s.fixedProject_apply,
    (Bar.FiniteGroup.intertwines_all _ _ _).mp h,rise_action]

end System
end
end PhaseTwo.GaloisBlock
