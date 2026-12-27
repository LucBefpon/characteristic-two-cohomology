import PhaseTwo.NormalFieldNormal

/-! # Compatibility of normalized rational actions with every field extension -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U} {Y' : (G.extendField L).AlgebraAction W}

theorem natural [CharP K 2] [CharP L 2] [Algebra.FiniteType K A]
    [IsDomain (AlgebraicClosure L ⊗[L] W)] (red : G.Reductive)
    (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x)) (hz : X'.Equivariant Y' j)
    (hi : Function.Injective i) (hij : ∀ x, g (i x) = j (f x))
    (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a) (hY : X.Equivariant Y i)
    (z : C) : Y'.ρ (g z) = hc.coactionMap A (Y.ρ z) := by
  obtain ⟨a,b,hn,he⟩ := hr z
  have hgb := (map_ne_zero_iff _ hc.injective).mpr ((map_ne_zero_iff _ hi).mpr hn)
  have e (x : B) : Y'.ρ (g (i x)) = hc.coactionMap A (Y.ρ (i x)) := by
    rw [equivariant_iff.mp hY]
    exact original_rho hc hb hx hz hij x
  let M := AlgebraicClosure L
  let r := (red.extendField L).extendField M
  apply regular_over_field M (((G.extendField L).extendField M).separating_of_smooth r.smooth) Y' hgb
  rw [← map_mul,← map_mul,he,e,e,← map_mul,← map_mul,he]

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem cone_natural {Y : G.AlgebraAction (Norm G.Cone)}
    {Z : (G.extendField L).AlgebraAction (Norm (G.extendField L).Cone)}
    (h : (G.coneAction red.smooth).Equivariant Y (toNorm K G.Cone))
    (k : ((G.extendField L).coneAction (red.extendField L).smooth).Equivariant Z
      (toNorm L (G.extendField L).Cone)) :
    RationalIso (HeightField.action L Y) Z (cone_comparison red L).equiv := by
  let := (SquarePair.domains red).1
  let := (SquarePair.domains (red.extendField L)).1
  let := (geometric_normal (red.extendField L) (AlgebraicClosure L)).1.1
  exact CohomologyHeight.rational_base (cone_comparison red L) (natural (cone_scalar red L)
    (cone_comparison red L) red (cone_coaction red L) k toNorm_injective
    (normMap_apply _) norm_fractions h)

theorem inv_natural {Y : G.AlgebraAction (Norm G.Involutions)}
    {Z : (G.extendField L).AlgebraAction (Norm (G.extendField L).Involutions)}
    (h : (G.involutionAction red.smooth).Equivariant Y (toNorm K G.Involutions))
    (k : ((G.extendField L).involutionAction (red.extendField L).smooth).Equivariant Z
      (toNorm L (G.extendField L).Involutions)) :
    RationalIso (HeightField.action L Y) Z (inv_comparison red L).equiv := by
  let := (SquarePair.domains red).2
  let := (SquarePair.domains (red.extendField L)).2
  let := (geometric_normal (red.extendField L) (AlgebraicClosure L)).2.1
  exact CohomologyHeight.rational_base (inv_comparison red L) (natural (inv_scalar red L)
    (inv_comparison red L) red (inv_coaction red L) k toNorm_injective
    (normMap_apply _) norm_fractions h)

end PhaseTwo.NormalField
