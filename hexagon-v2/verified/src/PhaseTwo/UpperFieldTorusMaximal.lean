import PhaseTwo.UpperFieldOpposite

/-! # The matched torus is maximal over the ground field on every test algebra -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] {σ : (splitTorus K r).Hom G}

theorem map_range (σ : (splitTorus K r).Hom G) (S : Type) [CommRing S] [Algebra K S] :
    ((asSplit σ).hom S).range = (σ.point (R := S)).range := by
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨_,congrArg σ.point (((torusCoordinates K r).points S).symm_apply_apply z)⟩

open HeightConjugate

theorem scalar_range {f : G.SplitMap r} {S : Type} [CommRing S] [Algebra K S]
    [Algebra L S] [IsScalarTower K L S] (x : (G.extendField L).Point S) :
    x ∈ ((scalar L f).hom S).range ↔ G.restrictPoint L S x ∈ (f.hom S).range := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(scalar_restrict L f t).symm⟩
  rintro ⟨t,ht⟩
  exact ⟨t,(G.restrictPoint L S).injective ((scalar_restrict L f t).trans ht)⟩

theorem SplitMaximal.ground [IsAlgClosed L] (h : SplitMaximal L σ) : (asSplit σ).Maximal := by
  intro n g hg hle S _ _
  have he : (scalar L (asSplit σ)).Contained (scalar L g) := by
    intro R _ _ x
    let := Algebra.compHom R (algebraMap K L)
    let := IsScalarTower.of_compHom K L R
    rw [scalar_range,scalar_range]
    exact fun hx => hle R hx
  apply le_antisymm _ (hle S)
  intro x hx
  rw [map_range,← extend_mem L h.1]
  have hm := h.schemeMaximal _ (scalar_closed L hg) he (L ⊗[K] S)
  have hi : Commutator.pointHom L x ∈ ((scalar L g).hom (L ⊗[K] S)).range := by
    rw [scalar_range]
    change G.restrictPoint L _ ((G.restrictPoint L _).symm (Point.extend _ x)) ∈ _
    rw [MulEquiv.apply_symm_apply]
    obtain ⟨t,rfl⟩ := hx
    exact ⟨_,(g.natural (Algebra.TensorProduct.includeRight : S →ₐ[K] L ⊗[K] S) t).symm⟩
  rw [hm,scalar_range,map_range] at hi
  obtain ⟨y,hy⟩ := hi
  exact ⟨((splitTorus K r).restrictPoint L _).symm y,(G.restrictPoint L _).injective
    (by rw [σ.scalarExtension_point L,MulEquiv.apply_symm_apply,hy])⟩

end PhaseTwo.UpperField
