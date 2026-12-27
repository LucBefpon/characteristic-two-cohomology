import PhaseTwo.NormalOrbitNormalized

/-! # Constructing the full nonsplit filtration from a geometric Tate summand -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}
    [Field E] [Algebra K E] [CharP E 2]
open HeightField HeightKernel Isotypic

variable {L : Type} [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (G.extendField E)}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
open GaloisLayer

open NormalField DefectGood CharTwo.AffineGroup.AlgebraAction

structure Filtered (red : G.Reductive) (X : G.AlgebraAction B) (d : F.Data) where
  negative : bound red X (-1) = ⊥
  marked : ∀ m, Marked red X d m
  series : Filtration fun m => (marked m).ground

def GeometricSummand (red : G.Reductive) (E L : Type) [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L] (X : G.AlgebraAction B) : Prop :=
  TateForm (red.extendField E) L (action E X)

theorem GeometricSummand.negative (d : F.Data) (h : GeometricSummand red E L X) : bound red X (-1) = ⊥ := by
  obtain ⟨s⟩ := h
  let r := (red.extendField E).extendField L
  obtain ⟨e,_⟩ := (d.weights_and_degrees r).tate.height
  let a := Scalar.Extends.original K E B
  let b := Scalar.Extends.original E L (E ⊗[K] B)
  apply le_bot_iff.mp
  intro x hx
  have hz := (height_original a (action_scalar E X) red (-1) x).mpr hx
  have hy := (mem_height b (action_scalar L (action E X)) d (red.extendField E) (-1) _).mp hz
  have ht := s.retract.incl_level hy
  rw [e.W_negative (by omega),Submodule.mem_bot] at ht
  apply (Submodule.mem_bot K).mpr
  apply a.injective
  apply b.injective
  apply s.retract.left_inv.injective
  rw [map_zero,map_zero,map_zero,ht]

variable [FiniteDimensional K E] [IsGalois K E]

include hs in
theorem GeometricSummand.filtered (d : F.Data) (h : GeometricSummand red E L X) : Nonempty (Filtered red X d) := by
  have h₀ := h.negative d
  obtain ⟨s⟩ := h
  let r := (red.extendField E).extendField L
  obtain ⟨e,_⟩ := (d.weights_and_degrees r).tate.height
  obtain ⟨u⟩ := (d.weights_and_degrees r).tate.upper
  let b := Scalar.Extends.original E L (E ⊗[K] B)
  have h (m : ℤ) : Nonempty (Marked red X d m) := by
    obtain ⟨q⟩ := NormalSplit.level_exists b (action_scalar L (action E X)) hs (red.extendField E)
      s.retract (d.orderSectionData r) e (u.upper r) m
    exact marked_of_level hs q
  let z := fun m => Classical.choice (h m)
  obtain ⟨J⟩ := assemble (fun m => (z m).ground) h₀ (fun m => (z m).finite)
  exact ⟨⟨h₀,z,J⟩⟩

end PhaseTwo.NormalOrbit
