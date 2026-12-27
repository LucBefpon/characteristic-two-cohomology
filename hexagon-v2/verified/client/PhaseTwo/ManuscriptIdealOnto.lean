import PhaseTwo.ManuscriptIdealSurvives
import LeviCheck.Strict
import LeviCheck.Rational

/-!
# The sufficient lattice condition in Corollary 10.2

Lift a highest vector to the actual involution ring using the ambient
weight calculation, the square comparison and multiplicity one. Apply
Lemma 3.1 to restriction into the normalization.
-/
namespace PhaseTwo.ManuscriptIdeal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

open PhaseTwo.Manuscript LeviCheck

def Included (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  ∀ i, ∃ j, i - w i = j - d.w₀ j

abbrev ideal (red : G.Reductive) (x : Null G) : Submodule K G.Involutions :=
  (groupRes red x).toLinearMap.ker

theorem is_ideal (red : G.Reductive) (x : Null G) :
    ideal red x = (groupIdeal red x).restrictScalars K := by
  exact Submodule.ext fun _ => Ideal.Quotient.eq_zero_iff_mem

theorem ker (red : G.Reductive) (x : Null G) :
    (ManuscriptNormal.embed red x).toLinearMap.ker = ideal red x := by
  apply Submodule.ext
  intro y
  exact map_eq_zero_iff _ (group_normalization red x).injective

theorem highest_onto (red : G.Reductive) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (h : Included d w) :
    Manuscript.Hull.HighestSurjective d (G.involutionAction red.smooth).rep
      (orbit_normal_action red x).rep (ManuscriptNormal.embed red x).toLinearMap := by
  intro a y hy
  by_cases he : y = 0
  · exact ⟨0,Submodule.zero_mem _,(map_zero _).trans he.symm⟩
  have ht := ordinary_weights red d x hn ho
  have hv := (Manuscript.Hull.highest_iff red).mp hy
  obtain ⟨hd,b,hb⟩ := (ht.support a).mp ⟨y,he,hv⟩
  obtain ⟨j,hj⟩ := h b
  obtain ⟨v,hv',hh⟩ := ((top red d).1.support a).mpr ⟨hd,j,hb.trans hj⟩
  have hi : w a = -a := by
    have hw : w (w b) = b := by
      conv_lhs => lhs; rw [← (realized red d x hn ho).1]
      exact w.symm_apply_apply _
    rw [hb,map_sub,hw,neg_sub]
  have hvn : ManuscriptNormal.embed red x v ≠ 0 :=
    (map_ne_zero_iff _ (group_normalization red x).injective).mpr (survives red x hn ho hh hv' hd hi)
  have hvh := (Manuscript.Hull.highest_iff red).mpr hh
  have hmv := (Manuscript.Hull.highestMap (on_points (equiv red x)) d a ⟨v,hvh⟩).property
  obtain ⟨c,hc,_⟩ := ht.one a _ y ((Manuscript.Hull.highest_iff red).mp hmv) hvn hv
  exact ⟨c • v,Submodule.smul_mem _ _ hvh,(map_smul _ _ _).trans hc.symm⟩

theorem sufficient (red : G.Reductive) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (h : Included d w) :
    Nonempty (GoodFiltrationSub d (G.involutionAction red.smooth).rep (ideal red x)) ∧
      IsIntegrallyClosed (GroupCoord red x) := by
  obtain ⟨J⟩ := (top red d).2
  obtain ⟨_,hon,_,hk⟩ := Manuscript.Hull.lemma3_1_highest (on_points (equiv red x)) red
    (highest_onto red x hn ho h) J
  rw [ker] at hk
  refine ⟨hk,?_⟩
  have hsur : Function.Surjective (group_inclusion red x) := by
    intro a
    obtain ⟨b,hb⟩ := hon a
    exact ⟨groupRes red x b,hb⟩
  let := (group_normalization red x).normal
  let := (group_normalization red x).target
  exact IsIntegrallyClosed.of_equiv
    (AlgEquiv.ofBijective _ ⟨(group_normalization red x).injective,hsur⟩).symm.toRingEquiv

end
end PhaseTwo.ManuscriptIdeal
