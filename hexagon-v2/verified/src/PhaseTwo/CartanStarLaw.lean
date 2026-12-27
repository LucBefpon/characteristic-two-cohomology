import PhaseTwo.CartanStarCompose

/-! # Group action on the weight lattice before choosing any Cartan presentation -/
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


theorem move_mul (σ τ : L ≃ₐ[K] L) (x : ((G.extendField E).extendField L).Point L) :
    (move G E (σ*τ)).points x = (move G E σ).points ((move G E τ).points x) := by
  let p := (G.towerIso E L).points L
  let q := G.restrictPoint L L
  change p (q.symm (Point.extend _ (q (p.symm x)))) =
    p (q.symm (Point.extend _ (q (p.symm (p (q.symm (Point.extend _ (q (p.symm x)))))))))
  rw [p.symm_apply_apply,q.apply_symm_apply]
  rfl

variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : G.Reductive) (F : ((G.extendField E).extendField L).Flag)

theorem based_mul (σ τ : L ≃ₐ[K] L) (a : F.P) :
    based red F (σ*τ) a = based red F σ (based red F τ a) := by
  let r := (red.extendField E).extendField L
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((move G E σ).flag F) F
  obtain ⟨k,⟨b⟩⟩ := Isomorphism.inner_alignment r ((move G E τ).flag F) F
  have h := move_mul (G := G) (E := E) σ τ
  obtain ⟨q⟩ := (correction_preserves _ c _ b _ h).align r
  rw [based_eq red F c,based_eq red F b,based_eq red F q,
    correction_lattice _ c _ b _ h q]
  rfl

theorem based_one (a : F.P) : based red F (1 : L ≃ₐ[K] L) a = a := by
  have h := based_mul red F (1 : L ≃ₐ[K] L) 1 a
  rw [one_mul] at h
  exact (based red F (1 : L ≃ₐ[K] L)).injective h.symm

/-- The usual star action of field automorphisms on the lattice of weights. -/
def action : (L ≃ₐ[K] L) →* (F.P ≃ₗ[ℤ] F.P) where
  toFun := based red F
  map_one' := LinearEquiv.ext (based_one red F)
  map_mul' σ τ := LinearEquiv.ext (based_mul red F σ τ)

end
end PhaseTwo.CartanStar
