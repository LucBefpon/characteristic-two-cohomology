import PhaseTwo.ManuscriptEarlyBarPBW
import CharTwo.BarRestriction
import CharTwo.LocalLaw

/-! # Lemma 4.1 for every finite-dimensional restricted Lie algebra in characteristic two -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

open CharTwo.Bar MvPolynomial

instance uFinite : Module.Finite K (U P e) := Module.Finite.of_basis (basis P e)

theorem squareMap_eq (x : W) : (restricted P e).squareMap x = P.rsq x := by
  apply (restricted P e).inj
  rw [Restricted.incl_squareMap]
  exact incl_square P e x

/-- The polynomial vector field of the given restricted square. -/
def law : Local.Law K W (Fin n) where
  basis := e
  sq := P.rsq
  D := (restricted P e).D
  quadratic := (restricted P e).quadratic
  value x i := by
    have h := (restricted P e).atVector_d_X x i
    rw [squareMap_eq] at h
    exact h

theorem law_linear (x : W) (f : W →ₗ[K] K) :
    (law P e).atVector x ((law P e).D.d ((law P e).linear f)) = f (P.rsq x) :=
  (law P e).d_linear x f

def barComparison : augmented (aug P e) ≃ₐ[K] (law P e).D.H :=
  comparison (restricted P e).v (restricted P e).D (presentation P e)
    (restricted P e).squareCompatible

/-- Self-Ext with its composition product to cohomology of the polynomial differential. -/
def lemma4_1 : Resolution.Ext (aug P e) ≃ₐ[K] (law P e).D.H :=
  (Resolution.extEquiv (aug P e)).symm.trans (barComparison P e)

theorem lemma4_1_extEquiv (x : augmented (aug P e)) :
    lemma4_1 P e (Resolution.extEquiv (aug P e) x) = barComparison P e x := by
  rw [lemma4_1,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]

theorem lemma4_1_degree (q : ℕ) :
    (Resolution.extDegree (aug P e) q).map (lemma4_1 P e).toLinearMap =
      (law P e).D.piece (homogeneousSubmodule (Fin n) K q) := by
  rw [← Resolution.extEquiv_degree,← Submodule.map_comp]
  have h : (lemma4_1 P e).toLinearMap.comp (Resolution.extEquiv (aug P e)).toLinearMap =
      (barComparison P e).toLinearMap := LinearMap.ext (lemma4_1_extEquiv P e)
  rw [h]
  exact comparison_degree (restricted P e).v (restricted P e).D (presentation P e)
    (restricted P e).squareCompatible q

private theorem grading {A : Type} [Ring A] [Algebra K A] [Module.Finite K A]
    (ε : A →ₐ[K] K) : DirectSum.IsInternal (Resolution.extDegree ε) := by
  let h := Resolution.extEquiv ε
  have he : (fun q => (degree K (Resolution.V ε) q).map h.toLinearMap) =
      Resolution.extDegree ε := funext (Resolution.extEquiv_degree ε)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [← he]
    exact iSupIndep.map_orderIso (Submodule.orderIsoMapComap h.toLinearEquiv)
      (degree_independent K (Resolution.V ε))
  · rw [← he,← Submodule.map_iSup,degree_exhaustive,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr h.surjective

theorem lemma4_1_grading : DirectSum.IsInternal (Resolution.extDegree (aug P e)) :=
  grading (aug P e)

/-- Specialization without a basis parameter. -/
def intrinsic [FiniteDimensional K W] :
    Resolution.Ext (aug P (Module.finBasis K W)) ≃ₐ[K] (law P (Module.finBasis K W)).D.H :=
  lemma4_1 P _

end
end PhaseTwo.Manuscript.Bar
