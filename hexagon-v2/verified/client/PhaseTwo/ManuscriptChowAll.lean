import PhaseTwo.ManuscriptChowDetected
import PhaseTwo.ManuscriptChowUnique
import PhaseTwo.ManuscriptChowGroupPaths
import PhaseTwo.ManuscriptChowNormalize
import PhaseTwo.ManuscriptChowSmooth
import PhaseTwo.ManuscriptNormalWeights
import PhaseTwo.ManuscriptLateBlocksDiagram
import PhaseTwo.ACSmallTest

/-!
# Lemma 10.4 for the three simply connected diagrams
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open AffineGroup
variable {k : Type} [Field k] [Algebra k A] [Algebra k F] {G : AffineGroup k A}

open _root_.PhaseTwo.DerivedCover CharTwo.PhaseTwo.AC
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData

variable [IsAlgClosed k] [CharP k 2] [Algebra.FiniteType k A] {T : G.Flag} {d : T.Data}

theorem parameter_ne (k : Type) [Field k] (i : Fin 2) : parameter k i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) k) (Imperfect k))).mpr
    (MvPolynomial.X_ne_zero i)

/-- The coefficient field is k(a,b). The target is the affine hypersurface
s² = ℓ(s) in the four-dimensional purely inseparable extension. -/
theorem lemma10_4 (hs : Semisimple G) (hc : SimplyConnected G) (h : SmallDiagram d) :
    let E := Imperfect k
    let D := Three (parameter k 0) (parameter k 1)
    Algebra.FiniteType E D ∧ IsDomain D ∧ Rep.InfSmooth E D ∧ Algebra.trdeg E D = 3 ∧
    (∀ (L : Type) [Field L] [Algebra E L] [IsAlgClosed L],
      Nonempty ((L ⊗[E] D) ≃ₐ[L] MvPolynomial (Fin 3) L)) ∧
    Detected (G.extendField E) D := by
  let := hs.reductive.domain
  let : CharP (Imperfect k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Imperfect k)).injective 2
  let : Infinite (Imperfect k) := Infinite.of_injective _ (algebraMap k (Imperfect k)).injective
  let : Algebra.FiniteType (Imperfect k) (Imperfect k ⊗[k] A) :=
    Algebra.FiniteType.baseChange (Imperfect k)
  let := (hs.reductive.extendField (Imperfect k)).domain
  have ha := parameter_ne k 0
  have hb := parameter_ne k 1
  refine ⟨inferInstance,three_domain ha hb,three_smooth _ _,dimension_three ha hb,
    (fun L _ _ _ => split_three L ha hb),?_⟩
  obtain ⟨rank,hd⟩ := root_structure k G hs.reductive T d
  obtain ⟨S,hS⟩ := paths (Imperfect k) hs (rank.rootGroups hd)
  obtain ⟨x⟩ := small_test hs.reductive h
    (ManuscriptLate.Blocks.saturated (ManuscriptNormal.coordinates hs hc d).surjective)
  exact detected x ha hb (ratFunc2_purelyInsepQuadFormAniso k)
    (normalization (Imperfect k)) S hS

end
end PhaseTwo.ManuscriptChow
