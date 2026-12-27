import PhaseTwo.NormalOrbitScalar
import PhaseTwo.GaloisCommutantDegree

/-! # The field of definition of a single supported weight -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

open HeightField
variable {T : H.Representation (a.space u)}
    (hT : T.TestMap a.pair.layer (a.space u).subtype)

def move (τ : E ≃ₐ[K] E) (i : g.Fibre u) : g.Fibre u :=
  ⟨g.action τ i.val,((g.orbit _ _).mpr ⟨τ,rfl⟩).trans i.property⟩

theorem move_one (i : g.Fibre u) : g.move u 1 i = i := by
  apply Subtype.ext
  change g.action 1 i.val = _
  rw [map_one]
  rfl

theorem move_mul (σ τ : E ≃ₐ[K] E) (i : g.Fibre u) :
    g.move u (σ * τ) i = g.move u σ (g.move u τ i) := by
  apply Subtype.ext
  change g.action (σ * τ) i.val = _
  rw [map_mul]
  rfl

def stabilizer (i : g.Fibre u) : Subgroup (E ≃ₐ[K] E) where
  carrier := {τ | g.move u τ i = i}
  one_mem' := g.move_one u i
  mul_mem' {σ τ} hσ hτ := (g.move_mul u σ τ i).trans ((congrArg (g.move u σ) hτ).trans hσ)
  inv_mem' {σ} h := by
    have he := congrArg (g.move u σ⁻¹) h
    rw [← g.move_mul,inv_mul_cancel,g.move_one] at he
    exact he.symm

theorem mem_stabilizer {i : g.Fibre u} {τ : E ≃ₐ[K] E} :
    τ ∈ g.stabilizer u i ↔ g.move u τ i = i := Iff.rfl

def field (i : g.Fibre u) : IntermediateField K E :=
  IntermediateField.fixedField (g.stabilizer u i)

theorem mem_field {i : g.Fibre u} {x : E} :
    x ∈ g.field u i ↔ ∀ τ, g.move u τ i = i → τ x = x :=
  IntermediateField.mem_fixedField_iff _ _

theorem fixed {f : Module.End K (a.space u)} {i : g.Fibre u} {c : E} (hc : g.Acts u f i c) :
    c ∈ g.field u i := by
  apply (g.mem_field u).mpr
  intro σ h
  exact g.acts_unique u (g.acts_move u σ (congrArg Subtype.val h) hc) hc

def between (i l : g.Fibre u) : E ≃ₐ[K] E :=
  ((g.orbit l.val i.val).mp (l.property.trans i.property.symm)).choose

theorem between_apply (i l : g.Fibre u) : g.move u (g.between u i l) i = l :=
  Subtype.ext ((g.orbit l.val i.val).mp (l.property.trans i.property.symm)).choose_spec

theorem move_equal {i : g.Fibre u} {σ τ : E ≃ₐ[K] E} (h : g.move u σ i = g.move u τ i) :
    τ⁻¹ * σ ∈ g.stabilizer u i := by
  rw [g.mem_stabilizer,g.move_mul,h,← g.move_mul,inv_mul_cancel,g.move_one]

theorem field_equal {i : g.Fibre u} {σ τ : E ≃ₐ[K] E} (h : g.move u σ i = g.move u τ i)
    (x : g.field u i) : σ x.val = τ x.val := by
  have hx := (g.mem_field u).mp x.property _ ((g.mem_stabilizer u).mp (g.move_equal u h))
  rw [AlgEquiv.mul_apply] at hx
  have he := congrArg τ hx
  change τ (τ.symm (σ x.val)) = _ at he
  rwa [AlgEquiv.apply_symm_apply] at he

end Grouped
end PhaseTwo.NormalOrbit
