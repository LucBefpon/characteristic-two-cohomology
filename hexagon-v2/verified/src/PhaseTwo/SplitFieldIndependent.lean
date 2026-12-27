import PhaseTwo.SplitFieldFixed

/-! # Split maximality is independent of the geometric field -/
namespace PhaseTwo.UpperField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightConjugate SplitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] {D : Type} [Field D] [Algebra K D] [CharP D 2]
    [IsAlgClosed D] {r : ℕ} {σ : (splitTorus K r).Hom G}
    (red : G.Reductive) (h : SplitMaximal D σ)

omit [CharP K 2] in
theorem SplitMaximal.reflect (D : Type) [Field D] [Algebra K D] [CharP D 2] [IsAlgClosed D]
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [Algebra D L] [IsScalarTower K D L] (hL : SplitMaximal L σ) : SplitMaximal D σ := by
  let τ := asSplit σ
  let hd := scalar_closed D (asSplit_closed hL.1)
  let hl := scalar_closed L (asSplit_closed hL.1)
  have he : hd.torus.τ.range = ((σ.scalarExtension D).point (R := D)).range := by
    apply Subgroup.ext
    intro v
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,(geometric_torus hL.1 t).symm⟩
    rintro ⟨z,rfl⟩
    obtain ⟨t,rfl⟩ := parameter_onto K z
    exact ⟨t,geometric_torus hL.1 t⟩
  refine ⟨hL.1,?_⟩
  intro n T ht
  rw [← he] at ht ⊢
  apply Torus.range_eq_of_rank ht
  have hc : (scalar D τ).Contained T.splitMap := by
    apply (hd.le_iff T.splitMap_closed).mpr
    rw [T.splitMap_ground]
    exact ht
  let j := G.towerIso D L
  let U := j.reverse.moveTorus (scalar_torus L T)
  have hu : hl.torus.τ.range ≤ U.τ.range := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,hu⟩ := hc L (show (scalar D τ).hom L t ∈
      ((scalar D τ).hom L).range from ⟨_,rfl⟩)
    refine ⟨u,?_⟩
    change j.inv.point ((scalar_torus L T).τ u) = (scalar L τ).hom L t
    apply (G.restrictPoint L L).injective
    rw [← G.towerIso_point D L (j.inv.point _),j.hom_point,scalar_ground,hu,scalar_restrict,
      scalar_restrict]
  have eq := hL.maximal U hu
  have hr := U.lie_rank
  rw [eq,hl.torus.lie_rank] at hr
  exact hr.ge

include red h in
theorem SplitMaximal.independent
    (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] : SplitMaximal L σ := by
  let M := AlgebraicClosure K
  let f : M →ₐ[K] D := IsAlgClosed.lift
  let : Algebra M D := f.toRingHom.toAlgebra
  let : IsScalarTower K M D := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  exact (h.reflect M).geometric red L

end
end PhaseTwo.UpperField
