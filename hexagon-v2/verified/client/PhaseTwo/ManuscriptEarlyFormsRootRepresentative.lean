import PhaseTwo.ManuscriptEarlyFormsRootCell

/-! # A reflection given by three root factors -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {a : D.P} {η : D.Y} {g : H.Point L}
open scoped Pointwise

variable [IsAlgClosed L] (p : Geometry E)

include p in
theorem middle_product (ha : a ∈ E.roots)
    (P Q : D.Parameter a) (M N : D.Parameter (-a)) (s t : TorusPoints L D.rank) :
    ∃ X : D.Parameter a, ∃ Y : D.Parameter (-a), ∃ Z : D.Parameter a,
      (D.T.τ (s*t⁻¹))⁻¹ * (P.u 1 * D.T.τ s * M.u 1 *
        (Q.u 1 * D.T.τ t * N.u 1)⁻¹) = X.u 1 * Y.u 1 * Z.u 1 := by
  let r := s*t⁻¹
  obtain ⟨R,hR⟩ := (p.lower a ha).mul_mem (show M.u 1 ∈ p.lower a ha from p.member M 1)
    ((p.lower a ha).inv_mem (p.member N 1))
  obtain ⟨X,hX⟩ := p.member (ha := p.positive ha) P ((character a r⁻¹ : L) * 1)
  obtain ⟨Y,hY⟩ := p.member (ha := p.negative ha) R ((character (-a) t : L) * 1)
  obtain ⟨Z,hZ⟩ := (p.upper a ha).inv_mem (p.member Q 1)
  refine ⟨X,Y,Z,?_⟩
  rw [hX,hY,hZ,← P.scales,← R.scales,hR,map_inv D.T.τ r,inv_inv,mul_inv_rev,mul_inv_rev]
  have hr : D.T.τ r * D.T.τ t = D.T.τ s := by
    rw [← map_mul,show r*t = s from inv_mul_cancel_right s t]
  simp only [mul_assoc]
  rw [← mul_assoc (D.T.τ r) (D.T.τ t),hr]

variable [Algebra.FiniteType L B] [IsDomain B]

include p in
theorem Geometry.representative (ha : a ∈ E.roots) :
    ∃ X : D.Parameter a, ∃ Y : D.Parameter (-a), ∃ Z : D.Parameter a,
      E.Reflects a (X.u 1 * Y.u 1 * Z.u 1) := by
  obtain ⟨η,he⟩ := p.support.positive.isolate p.reduced ha
  obtain ⟨g,hg⟩ := (E.reflection _ ha).2
  have hf : D.LineFixed η g := LineFixed.reflection (d := E) he.root hg
  obtain ⟨_,⟨_,⟨_,⟨x,rfl⟩,_,⟨s,rfl⟩,rfl⟩,_,⟨v,rfl⟩,rfl⟩,
          _,⟨_,⟨_,⟨y,rfl⟩,_,⟨t,rfl⟩,rfl⟩,_,⟨w,rfl⟩,rfl⟩,hz⟩ := p.decompose ha he hf
  obtain ⟨X,Y,Z,hu⟩ := middle_product p ha x y v w s t
  refine ⟨X,Y,Z,?_⟩
  rw [← hu,← hz]
  exact Reflects.torus hg _

end
end PhaseTwo.Manuscript.Forms
