import CharTwo.BarFunctorMap
import CharTwo.ScalarInvolution
import CharTwo.ScalarCone
import CharTwo.TangentPoints

/-!
# Joint scalar extension and pullback on representatives

The Tate and graded identities use fixed representatives and order
classes. The Lie-side identity on polynomials is checked on all
linear jets. The two identities descend to the reduced loci.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Symbol Frontier.Tate

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {J : AffineGroup K B} (f : G.Hom J)
    (L : Type) [Field L] [Algebra K L]

theorem pullT_scalar (x : J.T) :
    (f.scalarExtension L).pullT (J.scalarT L x) = G.scalarT L (f.pullT x) := by
  obtain ⟨a,rfl⟩ := Symbol.cls_surjective _ x
  apply congrArg (Symbol.cls (G.extendField L).σ.toRingHom)
  exact Subtype.ext (f.scalarExtension_pull L 1 a.val)

theorem pullGrT_scalar (x : J.GrT) :
    (f.scalarExtension L).pullGrT (J.scalarGrT L x) = G.scalarGrT L (f.pullGrT x) := by
  induction x using gr_induction J.F with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hom q x hx =>
    rw [f.pullGrT_term,scalarGrT,Scalar.graded_term,Hom.pullGrT_term,scalarGrT,Scalar.graded_term]
    exact term_congr _ (pullT_scalar f L x)

theorem pullI_scalar (x : J.Involutions) :
    (f.scalarExtension L).pullI (J.scalarI L x) = G.scalarI L (f.pullI x) := by
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective J.σ x
  rw [J.scalarI_restrict,Hom.pullI_restrict,f.pullI_restrict,G.scalarI_restrict,
    Scalar.incl_apply,f.scalarExtension_pull,Scalar.incl_apply]

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (s : G.Smooth) (t : J.Smooth)

theorem pullQ_scalar (x : J.Q) :
    (f.scalarExtension L).pullQ (J.scalarQ L t x) = G.scalarQ L s (f.pullQ x) := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,(J.scalarQ_extends L t).scalar,AlgHom.commutes,
      f.pullQ.commutes,(G.scalarQ_extends L s).scalar]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul_X x i hx =>
    have he : (f.scalarExtension L).pullQ (J.scalarQ L t (MvPolynomial.X i)) =
        G.scalarQ L s (f.pullQ (MvPolynomial.X i)) := by
      rw [← J.linearJet_coordLift,J.scalarQ_linear,f.pullQ_linearJet,
        Hom.pullQ_linearJet,G.scalarQ_linear,Scalar.incl_apply,f.scalarExtension_pull,Scalar.incl_apply]
    rw [map_mul,map_mul,hx,he,map_mul,map_mul]

theorem pullN_scalar (x : J.Cone) :
    (f.scalarExtension L).pullN (J.scalarCone L t x) = G.scalarCone L s (f.pullN x) := by
  obtain ⟨a,rfl⟩ := J.polyD.restrict_surjective x
  rw [J.scalarCone_restrict,Hom.pullN_restrict,f.pullN_restrict,G.scalarCone_restrict,
    pullQ_scalar f L s t]

end
end CharTwo.BarFunctor
