import PhaseTwo.HeightConjugateData

/-! # Semilinear conjugacy of the sum of the positive coroots -/

noncomputable section
namespace PhaseTwo.HeightConjugate

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Geometric
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L B A : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra L B] [CommRing A] [Algebra K A]
    {σ : L ≃ₐ[K] L} {G : AffineGroup K A} {Y : AffineGroup L B} {r : ℕ}


namespace Move
variable (u : Move σ Y) [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType L B]

/-- One conjugator corrects the transported positive pair. In the original
integral coordinates it matches the height cocharacter, and it also matches
the cascade cocharacter for the cohomological grading. -/
theorem align (h : Y.Reductive) {F : Y.Flag} (d : F.Data) :
    ∃ g : Y.Point L, (∀ t : Lˣ, g * u.points (F.T.τ (cocharacter d.twiceRho t)) * g⁻¹ =
      F.T.τ (cocharacter d.twiceRho (unitMap σ t))) ∧
      ∀ t : Lˣ, g * u.points (F.T.τ (cocharacter d.η t)) * g⁻¹ =
        F.T.τ (cocharacter d.η (unitMap σ t)) := by
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment h (u.flag F) F
  let b := u.data (Y.separating_of_smooth h.smooth) d
  have aux (y : F.Y) (hy : y = c.co y) (t : Lˣ) :
      g⁻¹ * u.points (F.T.τ (cocharacter y t)) * g⁻¹⁻¹ =
        F.T.τ (cocharacter y (unitMap σ t)) := by
    have he := c.cocharacter_eq y (unitMap σ t)
    rw [← hy,u.cocharacter_at] at he
    change (conjugate g).point _ = _ at he
    rw [conjugate_at] at he
    rw [inv_inv]
    exact he
  exact ⟨g⁻¹,aux _ (c.twiceRho b d),aux _ (c.η b d h)⟩

end Move

variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]

theorem exists_conjugator (red : G.Reductive) {F : (G.extendField L).Flag}
    (d : F.Data) (σ : L ≃ₐ[K] L) :
    ∃ g : (G.extendField L).Point L, ∀ t : Lˣ,
      g * transfer G σ.toAlgHom (F.T.τ (cocharacter d.twiceRho t)) * g⁻¹ =
        F.T.τ (cocharacter d.twiceRho (Units.map σ.toAlgHom.toRingHom.toMonoidHom t)) := by
  obtain ⟨g,h,_⟩ := (action G σ).align (red.extendField L) d
  exact ⟨g,h⟩

end PhaseTwo.HeightConjugate
end
