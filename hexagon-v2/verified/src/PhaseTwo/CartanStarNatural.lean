import PhaseTwo.CartanStarLaw
import CharTwo.SymbolPairCoherence

/-! # Independence of the positive pair in a semilinear comparison -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open HeightConjugate Isomorphism
section
variable {K L B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    {Y : AffineGroup L B} {Z : AffineGroup L C}
    [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType L B] [Algebra.FiniteType L C]
    {F : Y.Flag} {J : Z.Flag} {σ : L ≃ₐ[K] L}
    (u : HeightConjugate.Move σ Y) (v : HeightConjugate.Move σ Z)
    (i : Y.Isomorphism Z) (h : ∀ x, i.hom.point (u.points x) = v.points (i.hom.point x))

omit [Algebra.FiniteType L C] in
theorem inner_weights (r : Y.Reductive) {g : Y.Point L}
    (c : (inner g).Alignment (u.flag F) F) :
    (identity Y).pullWeights r (u.flag F) F = c.e := by
  apply pullWeights_unique _ _ _ _ _ (g := g)
  · intro x
    change _ ↔ g⁻¹ * x * g ∈ F.plus
    rw [← conjugate_at]
    exact (c.positive x).symm
  intro t
  rw [← conjugate_at]
  exact c.pull t

include h in
omit [Algebra.FiniteType L B] in
theorem moved_weights (s : Z.Reductive) (F : Y.Flag) (J : Z.Flag) :
    i.pullWeights s (u.flag F) (v.flag J) = i.pullWeights s F J := by
  let p := i.transporter s F J
  have he (x : Y.Point L) : (v.points p)⁻¹ * i.hom.point (u.points x) * v.points p =
      v.points ((i.adjusted s F J).hom.point x) := by
    rw [i.adjusted_point,map_mul,map_mul,map_inv,h]
  apply i.pullWeights_unique _ _ _ _ (g := v.points p)
  · intro x
    obtain ⟨x,rfl⟩ := u.points.surjective x
    rw [he,u.flag_plus,v.flag_plus,(i.matching s F J).positive]
  intro t
  obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
  have ht : pullPoints L (i.pullWeights s F J).toLinearMap (torusMap σ t) =
      torusMap σ (pullPoints L (i.pullWeights s F J).toLinearMap t) :=
    funext fun j => character_map σ _ t
  rw [u.flag_chart,he,ht,v.flag_chart,(i.matching s F J).pull]
  rfl

include h in
theorem compare_alignments (r : Y.Reductive) (s : Z.Reductive)
    {g : Y.Point L} {k : Z.Point L}
    (c : (inner g).Alignment (u.flag F) F) (b : (inner k).Alignment (v.flag J) J)
    (a : J.P) :
    i.pullWeights s F J (b.e.symm a) = c.e.symm (i.pullWeights s F J a) := by
  have h1 := (identity Y).pullWeights_comp r (u.flag F) F i s J i (fun _ => rfl)
  have h2 := i.pullWeights_comp s (u.flag F) (v.flag J) (identity Z) s J i (fun _ => rfl)
  rw [inner_weights u r c] at h1
  rw [inner_weights v s b,moved_weights u v i h s F J] at h2
  have he := DFunLike.congr_fun (h1.symm.trans h2) (b.e.symm a)
  change c.e (i.pullWeights s F J (b.e.symm a)) = i.pullWeights s F J (b.e (b.e.symm a)) at he
  rw [b.e.apply_symm_apply] at he
  exact c.e.eq_symm_apply.mpr he
end

end
end PhaseTwo.CartanStar
