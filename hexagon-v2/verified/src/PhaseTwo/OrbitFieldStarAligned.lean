import PhaseTwo.OrbitFieldStarCovariance

/-! Aligning the transported Borel preserves highest lines and sends their weights by the star map. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
open CartanStar
section
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra L A]
    {Y : AffineGroup L A} {F : Y.Flag} {σ : L ≃ₐ[K] L}
    (w : HeightConjugate.Move σ Y) {g : Y.Point L}
    (c : (Isomorphism.inner g).Alignment (w.flag F) F)
include c in
theorem upper_preimage {y : Y.Point L} (h : y ∈ F.U) :
    ∃ x ∈ F.U, corrected w g x = y := by
  obtain ⟨x,hx⟩ := w.points.surjective (g*y*g⁻¹)
  have he : corrected w g x = y := by
    rw [corrected,hx,mul_assoc g y,inv_mul_cancel_left,inv_mul_cancel_right]
  refine ⟨x,⟨(corrected_plus w c x).mp (he.symm ▸ h.1),?_⟩,he⟩
  obtain ⟨n,hn⟩ := h.2
  refine ⟨n,w.points.injective ?_⟩
  rw [map_pow,hx,conj_pow,hn,mul_one,mul_inv_cancel,map_one]
end

variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] (σ : L ≃ₐ[K] L)
variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hy : ∀ x, Y.ρ (j x) = h.coactionMap A (X.ρ x))
    {F : (G.extendField L).Flag} {g : (G.extendField L).Point L}
    (c : (Isomorphism.inner g).Alignment ((HeightConjugate.action G σ).flag F) F)
include hy c

theorem upper {x : C} (hx : x ∈ Y.upperFixed F) :
    Y.rep.onPoints g⁻¹ (coefficient h σ x) ∈ Y.upperFixed F := by
  intro y hy'
  obtain ⟨u,hu,rfl⟩ := upper_preimage _ c hy'
  have hxu : Y.rep.onPoints u x = x := by rw [Y.act_rep]; exact hx _ hu
  rw [← Y.act_rep,corrected,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right,
    map_mul,mul_apply_eq_comp,on_points σ h hy,hxu]

theorem weight [Infinite L] (d : F.Data) (a : F.P) {x : C}
    (hx : x ∈ d.weight Y.rep (a+a)) :
    Y.rep.onPoints g⁻¹ (coefficient h σ x) ∈ d.weight Y.rep (c.e.symm a + c.e.symm a) := by
  apply (d.eig_iff Y.rep).mpr
  intro t
  rw [character_add,Units.val_mul,← pow_two]
  apply align_test _ c
  intro r
  obtain ⟨r,rfl⟩ := (HeightConjugate.torusMap σ).surjective r
  rw [HeightConjugate.Move.flag_chart,on_points σ h hy,(d.eig_iff Y.rep).mp hx r,
    coefficient_smul,character_add,Units.val_mul,map_mul,pow_two,HeightConjugate.character_map]
  rfl

end
end PhaseTwo.OrbitFieldStar
