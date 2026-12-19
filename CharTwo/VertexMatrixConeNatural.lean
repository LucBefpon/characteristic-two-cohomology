import CharTwo.VertexMatrixConeExt

/-!
# Pullback in arbitrary matrix realizations

No compatibility between the two faithful representations is required.
On entries the ring pullback differentiates the restricted representation.
This proves compatibility with both evaluation maps for all group morphisms.
-/
namespace CharTwo.AffineGroup.Representation
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A B M N S ι κ : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {J : AffineGroup K B}
    (W : J.Representation N) (c : Module.Basis κ K N) (f : G.Hom J)

theorem pull_entry (i j : κ) :
    (W.pullAlong f).entry c i j = f.pull (W.entry c i j) :=
  W.pull_coeff f (c.coord i) (c j)

theorem pull_matrixOf (v : A →ₗ[K] S) :
    (W.pullAlong f).matrixOf c v = W.matrixOf c (v.comp f.pull.toLinearMap) :=
  Matrix.ext fun i j => congrArg v (W.pull_entry c f i j)

theorem pull_lieMatrix (v : G.lie) :
    (W.pullAlong f).lieMatrix c v = W.lieMatrix c (f.tangent v) :=
  W.pull_matrixOf c f v.val.lin

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem pull_coneMatrix (p : G.Cone →ₐ[K] S) :
    (W.pullAlong f).coneMatrix c p = W.coneMatrix c (p.comp f.pullN) := by
  apply Matrix.ext
  intro i j
  rw [coneMatrix_apply,coneMatrix_apply,pull_entry,AlgHom.comp_apply,
    Hom.pullN_restrict,Hom.pullQ_linearJet]

namespace ClosedInGL
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : G.Representation M} {b : Module.Basis ι K M} {W c}
    (h : V.ClosedInGL b) (k : W.ClosedInGL c)

def matrixPull : W.MatrixCone c →ₐ[K] V.MatrixCone b :=
  h.coneRingEquiv.symm.toAlgHom.comp (f.pullN.comp k.coneRingEquiv.toAlgHom)

theorem matrixPull_val (x : W.MatrixCone c) :
    h.coneRingEquiv (h.matrixPull f k x) = f.pullN (k.coneRingEquiv x) :=
  h.coneRingEquiv.apply_symm_apply _

theorem matrixPull_entry (i j : κ) :
    h.matrixPull f k (W.matrixQuotient c (X (i,j))) =
      h.coneRingEquiv.symm (G.polyD.restrict (G.linearJet ((W.pullAlong f).entry c i j))) := by
  apply h.coneRingEquiv.injective
  rw [matrixPull_val,AlgEquiv.apply_symm_apply,k.coneRingEquiv_mk,matrixToCone_X,
    Hom.pullN_restrict,Hom.pullQ_linearJet,pull_entry]

theorem matrixPull_points (p : G.Cone →ₐ[K] S) :
    (W.universalMatrix c).map
        ((p.comp h.coneRingEquiv.toAlgHom).comp (h.matrixPull f k)) =
      (W.pullAlong f).coneMatrix c p := by
  rw [pull_coneMatrix,←k.coneRingEquiv_matrix]
  congr 1
  funext x
  exact congrArg p (h.matrixPull_val f k x)

variable (r : G.Reductive) (s : J.Reductive)

theorem matrixExt_natural (x : J.FirstExt) :
    (h.matrixExt r (f.pullExt x)).val = h.matrixPull f k (k.matrixExt s x).val := by
  apply h.coneRingEquiv.injective
  rw [matrixPull_val,matrixExt_val,matrixExt_val,r.extEvaluation_natural s]
  rfl

theorem matrixTate_natural (x : J.T) :
    (h.matrixTate r (f.pullT x)).val = f.pullI (k.matrixTate s x).val := by
  rw [matrixTate_val,matrixTate_val,r.tateEvaluation_natural s]
  rfl

end ClosedInGL
end
end CharTwo.AffineGroup.Representation
