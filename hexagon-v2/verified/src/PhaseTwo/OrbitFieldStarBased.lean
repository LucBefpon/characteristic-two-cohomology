import PhaseTwo.CartanStarLaw
import PhaseTwo.OrbitFieldLabels

/-! The star action in the direct model over the comparison field. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K A]
    (red : G.Reductive)
open CartanStar
variable (F : (G.extendField L).Flag)

def star (σ : L ≃ₐ[K] L) : F.P ≃ₗ[ℤ] F.P :=
  let h := Isomorphism.inner_alignment (red.extendField L)
    ((HeightConjugate.action G σ).flag F) F
  h.choose_spec.some.e.symm

theorem star_eq {σ : L ≃ₐ[K] L} {g : (G.extendField L).Point L}
    (c : (Isomorphism.inner g).Alignment ((HeightConjugate.action G σ).flag F) F) :
    star red F σ = c.e.symm := by
  let h := Isomorphism.inner_alignment (red.extendField L)
    ((HeightConjugate.action G σ).flag F) F
  exact congrArg LinearEquiv.symm (Isomorphism.Alignment.inner_unique (red.extendField L)
    h.choose_spec.some c)

omit [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K A] in
theorem move_mul (σ τ : L ≃ₐ[K] L) (x : (G.extendField L).Point L) :
    (HeightConjugate.action G (σ*τ)).points x =
      (HeightConjugate.action G σ).points ((HeightConjugate.action G τ).points x) := by
  let q := G.restrictPoint L L
  change q.symm (Point.extend _ (q x)) =
    q.symm (Point.extend _ (q (q.symm (Point.extend _ (q x)))))
  rw [q.apply_symm_apply]
  rfl

theorem star_mul (σ τ : L ≃ₐ[K] L) (a : F.P) :
    star red F (σ*τ) a = star red F σ (star red F τ a) := by
  let r := red.extendField L
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((HeightConjugate.action G σ).flag F) F
  obtain ⟨k,⟨b⟩⟩ := Isomorphism.inner_alignment r ((HeightConjugate.action G τ).flag F) F
  have h := move_mul (G := G) σ τ
  obtain ⟨q⟩ := (correction_preserves _ c _ b _ h).align r
  rw [star_eq red F c,star_eq red F b,star_eq red F q,correction_lattice _ c _ b _ h q]
  rfl

theorem star_one (a : F.P) : star red F (1 : L ≃ₐ[K] L) a = a := by
  have h := star_mul red F (1 : L ≃ₐ[K] L) 1 a
  rw [one_mul] at h
  exact (star red F (1 : L ≃ₐ[K] L)).injective h.symm

def starAction : (L ≃ₐ[K] L) →* (F.P ≃ₗ[ℤ] F.P) where
  toFun := star red F
  map_one' := LinearEquiv.ext (star_one red F)
  map_mul' σ τ := LinearEquiv.ext (star_mul red F σ τ)

variable {F} (d : F.Data) (σ : L ≃ₐ[K] L)

theorem star_lambda (a : F.P) : star red F σ a ∈ d.Λ ↔ a ∈ d.Λ := by
  let r := red.extendField L
  let sep := (G.extendField L).separating_of_smooth r.smooth
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((HeightConjugate.action G σ).flag F) F
  rw [star_eq red F c,← c.lambda ((HeightConjugate.action G σ).data sep d) d r,
    c.e.apply_symm_apply]
  rfl

end
end PhaseTwo.OrbitFieldStar
