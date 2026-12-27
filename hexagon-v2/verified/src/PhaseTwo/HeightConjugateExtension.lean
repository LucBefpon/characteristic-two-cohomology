import PhaseTwo.HeightConjugateDatum

/-! # Comparing the two geometric gradings over arbitrary embedded fields -/

noncomputable section
namespace PhaseTwo.HeightConjugate
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {F : G.Flag} {d : F.Data}
    {L : Type} [Field L] [Algebra K L]


section
variable [CharP K 2] [IsAlgClosed K] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A] {B : Type} [CommRing B] [Algebra L B]
    [Algebra.FiniteType L B] {H : AffineGroup L B} {P : H.Flag}

/-- Compare the transported positive datum with any chosen positive pair
after an isomorphism over the larger field. -/
theorem align_extension (red : G.Reductive) (d : F.Data)
    (j : (G.extendField L).Isomorphism H) (h : H.Reductive) (u : P.Data) :
    ∃ g : H.Point L, (∀ t : Kˣ, g * j.hom.point (extendPoint L
      (F.T.τ (cocharacter d.twiceRho t))) * g⁻¹ = P.T.τ (cocharacter u.twiceRho (extendUnits L t))) ∧
      ∀ t : Kˣ, g * j.hom.point (extendPoint L
        (F.T.τ (cocharacter d.η t))) * g⁻¹ = P.T.τ (cocharacter u.η (extendUnits L t)) := by
  obtain ⟨g,⟨c⟩⟩ := j.adjust h (extendedFlag L red d) P
  let b := extendedData L red d
  have aux (y : F.Y) (z : P.Y) (hy : y = c.co z) (t : Kˣ) :
      g⁻¹ * j.hom.point (extendPoint L (F.T.τ (cocharacter y t))) * g⁻¹⁻¹ =
        P.T.τ (cocharacter z (extendUnits L t)) := by
    have he := c.cocharacter_eq z (extendUnits L t)
    rw [← hy,extended_cocharacter] at he
    change (conjugate g).point (j.hom.point (extendPoint L (F.T.τ (cocharacter y t)))) = _ at he
    rw [conjugate_at] at he
    rw [inv_inv]
    exact he
  exact ⟨g⁻¹,aux _ _ (c.twiceRho b u),aux _ _ (c.η b u h)⟩

end

variable {E : Type} [Field E] [Algebra K E]

theorem tower_point [Algebra L E] [IsScalarTower K L E] (x : (G.extendField L).Point L) :
    (G.towerIso L E).inv.point (extendPoint E x) =
      (G.restrictPoint E E).symm
        (Point.extend (IsScalarTower.toAlgHom K L E) (G.restrictPoint L L x)) := by
  apply (G.restrictPoint E E).injective
  rw [← G.towerIso_point L E,(G.towerIso L E).hom_point,extendPoint_eq,
    MulEquiv.apply_symm_apply]
  rfl

variable [CharP L 2] [IsAlgClosed L] [CharP E 2] [IsAlgClosed E] [Algebra.FiniteType K A]

/-- No algebraicity or separability is assumed for the two extensions of K,
or for the embedding between them. -/
theorem joint_extension (red : G.Reductive) {F : (G.extendField L).Flag} (d : F.Data)
    {P : (G.extendField E).Flag} (u : P.Data) (i : L →ₐ[K] E) :
    ∃ g : (G.extendField E).Point E,
      (∀ t : Lˣ, g * (G.restrictPoint E E).symm
        (Point.extend i (G.restrictPoint L L (F.T.τ (cocharacter d.twiceRho t)))) * g⁻¹ =
          P.T.τ (cocharacter u.twiceRho (Units.map i.toRingHom.toMonoidHom t))) ∧
      ∀ t : Lˣ, g * (G.restrictPoint E E).symm
        (Point.extend i (G.restrictPoint L L (F.T.τ (cocharacter d.η t)))) * g⁻¹ =
          P.T.τ (cocharacter u.η (Units.map i.toRingHom.toMonoidHom t)) := by
  let := i.toRingHom.toAlgebra
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  obtain ⟨g,h,k⟩ := align_extension (red.extendField L) d
    (G.towerIso L E).reverse (red.extendField E) u
  have he (x : (G.extendField L).Point L) :
      (G.towerIso L E).reverse.hom.point (extendPoint E x) =
        (G.restrictPoint E E).symm (Point.extend i (G.restrictPoint L L x)) :=
    tower_point x
  refine ⟨g,fun t => ?_,fun t => ?_⟩
  · rw [← he]
    exact h t
  rw [← he]
  exact k t

theorem extension (red : G.Reductive) {F : (G.extendField L).Flag} (d : F.Data)
    {P : (G.extendField E).Flag} (u : P.Data) (i : L →ₐ[K] E) :
    ∃ g : (G.extendField E).Point E, ∀ t : Lˣ,
      g * (G.restrictPoint E E).symm
        (Point.extend i (G.restrictPoint L L (F.T.τ (cocharacter d.twiceRho t)))) * g⁻¹ =
          P.T.τ (cocharacter u.twiceRho (Units.map i.toRingHom.toMonoidHom t)) := by
  obtain ⟨g,h,_⟩ := joint_extension red d u i
  exact ⟨g,h⟩

end PhaseTwo.HeightConjugate
end
