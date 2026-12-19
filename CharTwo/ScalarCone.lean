import CharTwo.ScalarAdic
import CharTwo.ScalarAction

/-!
# Extension of the cone and compatibility with cohomology evaluation

The map of polynomial algebras on a linear jet is restriction to the
same coordinate function. Thus the map compares points as tangent
vectors, independently of either choice of Lie basis.
-/
namespace CharTwo.AffineGroup
open Symbol MvPolynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    [CharP L 2] (s : G.Smooth)

def scalarQ : G.Q →+* (G.extendField L).Q :=
  ((G.extendField L).adicIso (s.extendField L)).toAlgHom.toRingHom.comp
    ((G.scalarAdic L).comp G.fromPolynomial.toRingHom)

theorem scalarQ_adicIso (x : G.Adic) :
    G.scalarQ L s (G.adicIso s x) =
      (G.extendField L).adicIso (s.extendField L) (G.scalarAdic L x) := by
  change (G.extendField L).adicIso (s.extendField L) (G.scalarAdic L (G.fromPolynomial (G.adicIso s x))) = _
  rw [G.fromPolynomial_adicIso]

theorem scalarQ_extends : Scalar.Extends K L (G.scalarQ L s) :=
  (G.scalarAdic_extends L).transport (G.adicIso s) ((G.extendField L).adicIso (s.extendField L))
    fun x => (G.scalarQ_adicIso L s x).symm

theorem scalarQ_linear (a : A) :
    G.scalarQ L s (G.linearJet a) = (G.extendField L).linearJet (Scalar.incl K L A a) := by
  rw [← G.adicIso_linearSymbol s,G.scalarQ_adicIso,G.scalarAdic_linear,adicIso_linearSymbol]

theorem scalarQ_X (i : G.Index) :
    G.scalarQ L s (X i) = (G.extendField L).linearJet (Scalar.incl K L A (G.coordLift i)) := by
  rw [← G.linearJet_coordLift,G.scalarQ_linear]

theorem scalarQ_d (x : G.Q) :
    G.scalarQ L s (G.polyD.d x) = (G.extendField L).polyD.d (G.scalarQ L s x) := by
  obtain ⟨a,rfl⟩ := (G.adicIso s).surjective x
  rw [G.adicIso_chain,G.scalarQ_adicIso,G.scalarQ_adicIso,G.scalarAdic_d,adicIso_chain]

def scalarCone : G.Cone →+* (G.extendField L).Cone :=
  (G.scalarQ_extends L s).coneMap _ _ (G.scalarQ_d L s)

theorem scalarCone_restrict (x : G.Q) :
    G.scalarCone L s (G.polyD.restrict x) = (G.extendField L).polyD.restrict (G.scalarQ L s x) :=
  rfl

theorem scalarCone_extends [IsReduced (L ⊗[K] G.Cone)] :
    Scalar.Extends K L (G.scalarCone L s) :=
  (G.scalarQ_extends L s).cone _ _ (G.scalarQ_d L s)

def extendCone [IsReduced (L ⊗[K] G.Cone)] : L ⊗[K] G.Cone ≃ₐ[L] (G.extendField L).Cone :=
  (G.scalarCone_extends L s).equiv

theorem extendCone_one [IsReduced (L ⊗[K] G.Cone)] (x : G.Cone) :
    G.extendCone L s ((1 : L) ⊗ₜ[K] x) = G.scalarCone L s x :=
  (G.scalarCone_extends L s).equiv_one x

theorem evalH_adic (z : G.adicD.cycles) :
    G.evalH (G.adicCupIso s (G.adicD.cls z)) = G.polyD.restrict (G.adicIso s z.val) := by
  change G.polyD.eval (G.comparison (G.comparison.symm _)) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem scalarCone_eval (x : G.H) :
    G.scalarCone L s (G.evalH x) = (G.extendField L).evalH (G.scalarH L s x) := by
  obtain ⟨a,rfl⟩ := (G.adicCupIso s).surjective x
  obtain ⟨z,rfl⟩ := G.adicD.cls_surjective a
  rw [G.scalarH_adicCupIso,G.evalH_adic,G.scalarCone_restrict,G.scalarQ_adicIso]
  exact ((G.extendField L).evalH_adic (s.extendField L)
    (Scalar.mapCycles G.adicD (G.extendField L).adicD _ (G.scalarAdic_d L) z)).symm

theorem extendH_eval {R : Type} [CommRing R] [Algebra L R]
    (p : (G.extendField L).Cone →ₐ[L] R) (c : L) (x : G.H) :
    p ((G.extendField L).evalH (G.extendH L s (c ⊗ₜ[K] x))) =
      algebraMap L R c * p (G.scalarCone L s (G.evalH x)) := by
  rw [G.extendH_tmul,G.scalarCone_eval,map_smul,map_smul,Algebra.smul_def]

end
end CharTwo.AffineGroup
