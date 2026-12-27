import PhaseTwo.ManuscriptOrbitModelsLongest
import PhaseTwo.ManuscriptOrbitModelsOrdinary

/-!
# Marked points on the two invariant spectra of the full loci

Evaluation identifies the Tate ring with the invariant ring of the
dense orbit closure. The splitting of Theorem A identifies evaluation
at a Lie point with evaluation at its exponential.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}

open _root_.PhaseTwo.EtaleNeighborhood _root_.PhaseTwo.Spectrum

def tateMark (n : G.Point K) (hi : n^2 = 1) : G.T →ₐ[K] K :=
  (involutionEval n hi).comp G.evalT

def extMark (red : G.Reductive) (b : Null G) : G.FirstExt →ₐ[K] K :=
  (coneEval b.val b.property).comp (evalExt red)

theorem denseMark (red : G.Reductive) (ha : Function.Bijective (groupRes red a))
    (hi : n^2 = 1) : ∃ t : GroupCoord red a →ₐ[K] K, t.comp (groupRestrict red a) = n.eval := by
  let e := AlgEquiv.ofBijective _ ha
  refine ⟨(involutionEval n hi).comp e.symm.toAlgHom,AlgHom.ext fun x => ?_⟩
  change involutionEval n hi (e.symm (e (Inversion.restrict G.σ x))) = n.eval x
  rw [e.symm_apply_apply,involutionEval_restrict]

theorem tate_chart (ha : Function.Bijective (groupRes red a)) (hi : n^2 = 1)
    (ht : t.comp (groupRestrict red a) = n.eval) :
    ∃ e : G.T ≃ₐ[K] groupRing red a, (groupMark t).comp e.toAlgHom = tateMark n hi := by
  let f := G.barExt.trans (splitting red)
  have hinj : Function.Injective (cupG red a) := by
    intro x y h
    apply f.injective
    apply evalT_injective red
    apply ha.1
    exact congrArg Subtype.val h
  let g := AlgEquiv.ofBijective _ ⟨hinj,cupG_surj red a⟩
  refine ⟨f.symm.trans g,AlgHom.ext fun x => ?_⟩
  change t (groupRes red a (G.evalT (f (f.symm x)))) = involutionEval n hi (G.evalT x)
  rw [f.apply_symm_apply,← AlgHom.comp_apply,on_involution ht hi]

theorem ext_chart (ha : Function.Bijective (groupRes red a))
    (ht : t.comp (groupRestrict red a) = (expPoint red b).val.eval) :
    ∃ e : G.FirstExt ≃ₐ[K] groupRing red a,
      (groupMark t).comp e.toAlgHom = extMark red b := by
  obtain ⟨e,he⟩ := tate_chart ha (expPoint red b).property ht
  refine ⟨(splitting red).trans e,AlgHom.ext fun x => ?_⟩
  refine (DFunLike.congr_fun he (splitting red x)).trans ?_
  change involutionEval _ _ (G.evalT (splitting red x)) = coneEval b.val b.property (evalExt red x)
  rw [evalT_eq_tateEvaluation red,splitting_closed,expPoint_pullback_eq_splitting,evalExt_apply]

variable {E : Type} [CommRing E] [Algebra K E] {u : E →ₐ[K] K} {i : ℕ}

theorem change_marks [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    (hx : ∃ e : R ≃ₐ[K] B, y.comp e.toAlgHom = x)
    (hu : ∃ e : E ≃ₐ[K] C, z.comp e.toAlgHom = u)
    (h : ModelAt y (origin z i)) : SchemeModelAt x (origin u i) := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := hu
  let := Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  let := Algebra.FiniteType.of_surjective f.symm.toAlgHom f.symm.surjective
  let := poly_type K (Fin i) E
  apply scheme_iff.mpr
  apply transport_model _ (h.target_jet (JetAt.of_equiv e _) he)
  refine ⟨f.symm,?_⟩
  rw [← hf]
  exact AlgHom.ext fun c => congrArg z (f.apply_symm_apply c)

end PhaseTwo.ManuscriptOrbit.Models
