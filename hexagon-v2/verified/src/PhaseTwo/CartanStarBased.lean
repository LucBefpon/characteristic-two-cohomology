import PhaseTwo.CartanStarAligned

/-! # The integral action on the full character lattice from a positive pair -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : G.Reductive) (F : ((G.extendField E).extendField L).Flag)

/-- Align the transported torus and Borel with the original pair. Pullback
along the inverse alignment is the covariant action on labels. -/
def based (σ : L ≃ₐ[K] L) : F.P ≃ₗ[ℤ] F.P :=
  let h := Isomorphism.inner_alignment ((red.extendField E).extendField L)
    ((move G E σ).flag F) F
  h.choose_spec.some.e.symm

theorem based_eq {σ : L ≃ₐ[K] L} {g : ((G.extendField E).extendField L).Point L}
    (c : (Isomorphism.inner g).Alignment ((move G E σ).flag F) F) :
    based red F σ = c.e.symm := by
  let h := Isomorphism.inner_alignment ((red.extendField E).extendField L)
    ((move G E σ).flag F) F
  exact congrArg LinearEquiv.symm (Isomorphism.Alignment.inner_unique
    ((red.extendField E).extendField L) h.choose_spec.some c)

variable {F} (d : F.Data) (σ : L ≃ₐ[K] L)

theorem based_height (a : F.P) : d.height (based red F σ a) = d.height a := by
  let r := (red.extendField E).extendField L
  let sep := ((G.extendField E).extendField L).separating_of_smooth r.smooth
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((move G E σ).flag F) F
  rw [based_eq red F c]
  exact align_height (move G E σ) c sep d a

theorem based_dominant (a : F.P) : d.Dominant (based red F σ a) ↔ d.Dominant a := by
  let r := (red.extendField E).extendField L
  let sep := ((G.extendField E).extendField L).separating_of_smooth r.smooth
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((move G E σ).flag F) F
  rw [based_eq red F c,← c.dominant ((move G E σ).data sep d) d,c.e.apply_symm_apply]
  rfl

theorem based_root (a : F.P) : based red F σ a ∈ d.roots ↔ a ∈ d.roots := by
  let r := (red.extendField E).extendField L
  let sep := ((G.extendField E).extendField L).separating_of_smooth r.smooth
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((move G E σ).flag F) F
  rw [based_eq red F c,← c.root ((move G E σ).data sep d) d,c.e.apply_symm_apply]
  rfl

theorem based_lambda (a : F.P) : based red F σ a ∈ d.Λ ↔ a ∈ d.Λ := by
  let r := (red.extendField E).extendField L
  let sep := ((G.extendField E).extendField L).separating_of_smooth r.smooth
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((move G E σ).flag F) F
  rw [based_eq red F c,← c.lambda ((move G E σ).data sep d) d r,c.e.apply_symm_apply]
  rfl

theorem based_degree (a : F.P) : d.degree (based red F σ a) = d.degree a := by
  let r := (red.extendField E).extendField L
  let sep := ((G.extendField E).extendField L).separating_of_smooth r.smooth
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((move G E σ).flag F) F
  rw [based_eq red F c,← c.degree ((move G E σ).data sep d) d r,c.e.apply_symm_apply]
  rfl

end
end PhaseTwo.CartanStar
