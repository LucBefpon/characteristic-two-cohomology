import PhaseTwo.CartanStarBased

/-! # Composition of semilinear transport and inner corrections on a positive pair -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open HeightConjugate
section
variable {L K B : Type} [Field K] [Field L] [Algebra K L] [CommRing B] [Algebra L B]
    {Y : AffineGroup L B} {F : Y.Flag} {σ τ : L ≃ₐ[K] L}

def corrected (u : HeightConjugate.Move σ Y) (g x : Y.Point L) : Y.Point L :=
  g⁻¹ * u.points x * g

variable (u : HeightConjugate.Move σ Y) {g : Y.Point L}
    (c : (Isomorphism.inner g).Alignment (u.flag F) F)

theorem corrected_chart (t : TorusPoints L F.rank) :
    corrected u g (F.T.τ t) = F.T.τ (pullPoints L c.e.toLinearMap (torusMap σ t)) := by
  rw [← c.pull,u.flag_chart]
  exact (conjugate_at _ _).symm

include c in
theorem corrected_plus (x : Y.Point L) : corrected u g x ∈ F.plus ↔ x ∈ F.plus := by
  change g⁻¹ * u.points x * g ∈ F.plus ↔ _
  rw [← conjugate_at]
  exact (c.positive (u.points x)).trans (u.flag_plus F x)

theorem corrected_torus (x : Y.Point L) (h : (Isomorphism.inner g).Preserves (u.flag F) F) :
    corrected u g x ∈ F.T.τ.range ↔ x ∈ F.T.τ.range := by
  change g⁻¹ * u.points x * g ∈ F.T.τ.range ↔ _
  rw [← conjugate_at]
  refine (h.torus (u.points x)).symm.trans ?_
  change u.points x ∈ (u.torus F.T).τ.range ↔ _
  rw [u.torus_range,u.mem_sub]

variable (v : HeightConjugate.Move τ Y) {k : Y.Point L}
    (b : (Isomorphism.inner k).Alignment (v.flag F) F)
    (w : HeightConjugate.Move (σ*τ) Y)
    (he : ∀ x, w.points x = u.points (v.points x))

include he in
theorem corrected_comp (g k x : Y.Point L) :
    corrected w (u.points k * g) x = corrected u g (corrected v k x) := by
  simp only [corrected,he,mul_inv_rev,map_mul,map_inv,mul_assoc]

include he c b in
theorem correction_preserves :
    (Isomorphism.inner (u.points k * g)).Preserves (w.flag F) F := by
  constructor
  · intro x
    obtain ⟨x,rfl⟩ := w.points.surjective x
    change w.points x ∈ (w.torus F.T).τ.range ↔ (conjugate _).point (w.points x) ∈ F.T.τ.range
    rw [w.torus_range,w.mem_sub,conjugate_at]
    change _ ↔ corrected w _ x ∈ F.T.τ.range
    rw [corrected_comp u v w he,corrected_torus u _ c.preserves,corrected_torus v _ b.preserves]
  intro x
  obtain ⟨x,rfl⟩ := w.points.surjective x
  change _ ↔ (conjugate _).point (w.points x) ∈ F.plus
  rw [w.flag_plus,conjugate_at]
  change _ ↔ corrected w _ x ∈ F.plus
  rw [corrected_comp u v w he,corrected_plus u c,corrected_plus v b]

include he in
theorem correction_lattice [Infinite L]
    (q : (Isomorphism.inner (u.points k * g)).Alignment (w.flag F) F) :
    q.e = c.e.trans b.e := by
  have h : q.e.toLinearMap = (c.e.trans b.e).toLinearMap := by
    apply map_unique (K := L)
    intro t
    obtain ⟨t,rfl⟩ := (torusMap (σ*τ)).surjective t
    apply F.T.injective
    rw [← corrected_chart w q,corrected_comp u v w he,corrected_chart v b,corrected_chart u c]
    apply congrArg F.T.τ
    funext j
    change character (c.e (unitVector j)) (torusMap σ (pullPoints L b.e.toLinearMap
      (torusMap τ t))) = character (b.e (c.e (unitVector j))) (torusMap (σ*τ) t)
    rw [character_map,character_pull,character_map,character_map]
    rfl
  exact LinearEquiv.ext (fun a => DFunLike.congr_fun h a)
end

end
end PhaseTwo.CartanStar
