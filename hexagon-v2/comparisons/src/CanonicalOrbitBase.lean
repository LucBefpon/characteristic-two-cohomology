import CanonicalOrbitAction
import CanonicalOrbitTrace

/-!
# The base ring of first infinitesimal invariants

Its grading comes from the original cone. The inclusion commutes with
all projections of the ordinary grading on the normalization.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

open CharTwo.Vertex.Injective
open _root_.PhaseTwo.ManuscriptVolume (Perfect Dilated)
open CharTwo.Vertex.Duality (Degree)

variable {d : F.Data} {J : Finset F.P} {D : ℕ} {j : ℤ}

open CharTwo.Vertex.Free (System)
open _root_.PhaseTwo.ManuscriptVolume (twistB twistB_part twistB_incl)
open CharTwo.ExtensionA204.FaceAndDoubleRees

def baseIndex : IndexedAlgebra K (lieRing red x) ℤ where
  space := (PhaseTwo.ManuscriptVolume.grading red x).part
  one := by
    have h := (PhaseTwo.ManuscriptVolume.grading red x).scalar 1
    rw [map_one] at h
    exact h
  mul := (PhaseTwo.ManuscriptVolume.grading red x).multiply

theorem incl_proj (i : ℤ) (b : lieRing red x) :
    incl red x ((PhaseTwo.ManuscriptVolume.grading red x).proj i b) =
      (ordinaryGrading red x).proj i (incl red x b) := by
  let T := PhaseTwo.ManuscriptVolume.grading red x
  obtain ⟨I,hI⟩ := T.decompose b
  rw [← hI,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hb : ordinary red x q (incl red x (T.proj q b)) := scale_part (T.homogeneous q b)
  rw [T.on_pure (T.homogeneous q b),(ordinaryGrading red x).on_pure hb]
  split
  · rfl
  exact map_zero _

theorem base_degree (i : ℤ) (b : lieRing red x) : b ∈ (baseIndex red x).space i ↔
    ∀ c, twistB red x c b = (↑(c^i) : K) • b := by
  refine ⟨fun h => twistB_part h,fun h => ?_⟩
  have ho : ordinary red x i (incl red x b) := by
    intro c
    rw [twistB_incl,h,map_smul]
  apply (PhaseTwo.ManuscriptVolume.grading red x).fixed_iff i b |>.mp
  exact incl_inj red x ((incl_proj red x i b).trans ((ordinaryGrading red x).fixed ho))

theorem base_parameters (hj : OppositionStable d J)
    (hs : FaceConclusion.{0} red d J (lieAct red x) (lieU red x)) :
    ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → lieRing red x),
      Fintype.card σ = D_J d J ∧
      System K (Degree (baseIndex red x)) m r ∧
      System K (ordinary red x) m (incl red x ∘ r) ∧
      ∃ v : Omega (baseIndex red x) (D_J d J) (d.degree (deltaFace d J)), Generates v := by
  let := coord_domain red x
  let : Algebra.FiniteType K (lieRing red x) := hs.ring.finite
  obtain ⟨m,σ,hσ,r,hn,hb,hg⟩ := PhaseTwo.ManuscriptVolume.parameters red x hj hs
  have ho : System K (ordinary red x) m (incl red x ∘ r) :=
    polynomial_system (incl red x) (incl_inj red x) (incl_finite red x) hb
      (fun i => scale_part (hb.degree i))
  refine ⟨m,σ,hσ,r,hn,hb,ho,?_⟩
  exact (shift_iff (PhaseTwo.ManuscriptVolume.grading red x) hb (base_degree red x) hn).mp
    (shift_of_generator (base_degree red x) hb hg)

#print axioms CanonicalOrbit.base_degree
#print axioms CanonicalOrbit.base_parameters

end
end CanonicalOrbit
