import CharTwo.VertexMatrixConeEntries

/-!
# Closed linear realizations in GL

Use the affine presentation of GL by pairs of mutually inverse matrices.
Their entries restrict to the matrix coefficients and their antipodes.
The kernel of this polynomial presentation cuts out the image functor
over every test algebra.
-/
namespace CharTwo.AffineGroup.Representation
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} (V : G.Representation M) (b : Module.Basis ι K M)

abbrev GLPolynomials (ι K : Type) [Field K] :=
  MvPolynomial ((ι × ι) ⊕ (ι × ι)) K

def evalGL (P Q : Matrix ι ι S) : GLPolynomials ι K →ₐ[K] S :=
  aeval (Sum.elim (fun k => P k.1 k.2) (fun k => Q k.1 k.2))

def glCoordinates : GLPolynomials ι K →ₐ[K] A :=
  aeval (Sum.elim (fun k => V.entry b k.1 k.2) (fun k => G.σ (V.entry b k.1 k.2)))

theorem coordinates_left (i j : ι) :
    V.glCoordinates b (X (.inl (i,j))) = V.entry b i j := aeval_X _ _

theorem coordinates_right (i j : ι) :
    V.glCoordinates b (X (.inr (i,j))) = G.σ (V.entry b i j) := aeval_X _ _

def ClosedInGL : Prop := Function.Surjective (V.glCoordinates b)

variable [Fintype ι]

theorem MatrixEmbedding.closedInGL {V : G.Representation M} (h : V.MatrixEmbedding) :
    V.ClosedInGL b := by
  unfold ClosedInGL
  rw [←AlgHom.range_eq_top]
  apply top_unique
  unfold MatrixEmbedding at h
  rw [←h]
  apply Algebra.adjoin_le
  rintro _ ⟨u,x,rfl⟩
  change V.coeff u x ∈ (V.glCoordinates b).range
  rw [← b.sum_repr x,map_sum]
  apply Subalgebra.sum_mem
  intro j _
  rw [map_smul]
  apply Subalgebra.smul_mem
  rw [coeff,LinearMap.comp_apply,V.coact_basis b,map_sum]
  apply Subalgebra.sum_mem
  intro i _
  rw [slice_tmul]
  apply Subalgebra.smul_mem
  exact ⟨_,V.coordinates_left b i j⟩

variable [DecidableEq ι]

theorem point_coordinates (g : G.Point S) :
    g.eval.comp (V.glCoordinates b) =
      evalGL (V.pointMatrix b S g) (V.pointMatrix b S g⁻¹) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i,j⟩|⟨i,j⟩)
  · rw [AlgHom.comp_apply,coordinates_left,evalGL,aeval_X]
    rfl
  rw [AlgHom.comp_apply,coordinates_right,evalGL,aeval_X]
  rfl

namespace ClosedInGL
variable {V b} (h : V.ClosedInGL b)
include h

theorem point_injective : Function.Injective (V.pointMatrix b S) := by
  intro g k e
  have he : g.eval.comp (V.glCoordinates b) = k.eval.comp (V.glCoordinates b) := by
    rw [point_coordinates,point_coordinates,pointMatrix_inv,pointMatrix_inv,e]
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := h a
  exact DFunLike.congr_fun he p

omit [DecidableEq ι] in
theorem faithful : V.FaithfulOnTests := by
  classical
  intro S _ _ g k e
  apply h.point_injective
  rw [pointMatrix_onTest,pointMatrix_onTest,e]

theorem equations (P Q : Matrix ι ι S) :
    (∃ g : G.Point S, V.pointMatrix b S g = P ∧ V.pointMatrix b S g⁻¹ = Q) ↔
      RingHom.ker (V.glCoordinates b).toRingHom ≤ RingHom.ker (evalGL (K := K) P Q).toRingHom := by
  constructor
  · rintro ⟨g,rfl,rfl⟩
    rw [←point_coordinates]
    intro p hp
    change g.eval (V.glCoordinates b p) = 0
    rw [show V.glCoordinates b p = 0 from hp,map_zero]
  intro he
  let g : G.Point S := ⟨(V.glCoordinates b).liftOfSurjective h (evalGL P Q) he⟩
  have hg (p : GLPolynomials ι K) : g.eval (V.glCoordinates b p) = evalGL P Q p :=
    AlgHom.liftOfSurjective_apply _ _ _ _ p
  refine ⟨g,Matrix.ext fun i j => ?_,Matrix.ext fun i j => ?_⟩
  · rw [pointMatrix_apply,←V.coordinates_left b,hg,evalGL,aeval_X]
    rfl
  rw [pointMatrix_apply,Point.inv_eval,←V.coordinates_right b,hg,evalGL,aeval_X]
  rfl

theorem gl_equations (z : Matrix.GeneralLinearGroup ι S) :
    (∃ g : G.Point S, V.pointGL b S g = z) ↔
      RingHom.ker (V.glCoordinates b).toRingHom ≤
        RingHom.ker (evalGL (K := K) z.val z.inv).toRingHom := by
  rw [←h.equations]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g,rfl,rfl⟩
  rintro ⟨g,hg,_⟩
  exact ⟨g,Units.ext hg⟩

end ClosedInGL
end
end CharTwo.AffineGroup.Representation
