import PhaseTwo.ManuscriptTableCPairs
import PhaseTwo.KernelFieldDense
import PhaseTwo.KernelFieldCoordinates
import PhaseTwo.RepCFaceOrder

/-! # Density and orbit dimensions in the C₃ example -/

namespace PhaseTwo.ManuscriptTableC
noncomputable section
open CharTwo CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

open CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptOrbit
open scoped Classical
universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    (red : G.Reductive) (t : HasType d (typeC 3))

open CharTwo.AstraSprint.TheoremD

/-- The pointwise group orbit is dense in the spectrum of the reduced involution ring. -/
def DenseGroupOrbit (n : G.Point K) (hi : n ^ 2 = 1) : Prop :=
  Dense (Set.range fun g : G.Point K =>
    (⟨RingHom.ker (g.eval.comp
      ((G.involutionAction red.smooth).orbitAt (involutionEval n hi))),
      RingHom.ker_isPrime _⟩ : PrimeSpectrum G.Involutions))

private theorem dense_at_empty {x : Null G}
    (hx : FaceConclusion.{u} red d ∅ (lieAct red x) (lieU red x)) :
    KernelField.Dense red x := by
  obtain ⟨y,_,_,hy⟩ := KernelField.exists_dense red
  obtain ⟨J,⟨_,hj,_⟩,_⟩ := paired_face.{u} red d y
  have hxy : coneIdeal x ≤ coneIdeal y :=
    (face_order red hx hj).mpr (fun _ h => ⟨h.1,by simp⟩)
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply hy
  rw [map_zero]
  exact (coneIdeal_mem red y a).mp (hxy ((coneIdeal_mem red x a).mpr ha))

private theorem dense_at_group (n : G.Point K) (hi : n ^ 2 = 1)
    (hd : KernelField.Dense red (psiPoint red ⟨n,hi⟩)) : DenseGroupOrbit red n hi := by
  have h := (KernelField.dense_group red (SquarePair.exponential red _)).mp hd
  rw [expPoint_psiPoint] at h
  let O := Set.range fun g : G.Point K =>
    (⟨RingHom.ker (g.eval.comp ((G.involutionAction red.smooth).orbitAt (involutionEval n hi))),
      RingHom.ker_isPrime _⟩ : PrimeSpectrum G.Involutions)
  have he : PrimeSpectrum.vanishingIdeal O = ⊥ := by
    apply bot_unique
    intro a ha
    apply Ideal.mem_bot.mpr
    apply h
    rw [map_zero]
    apply G.separating_of_smooth red.smooth
    intro g
    rw [map_zero]
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha _ (Set.mem_range_self g)
  change Dense O
  rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,he,
    PrimeSpectrum.zeroLocus_bot]

include red t

theorem empty_index (hn : F.Implements n (action red t).toLinearMap)
    (x : Null G) (hc : IsConj (expPoint red x).val n) :
    FaceConclusion.{u} red d ∅ (lieAct red x) (lieU red x) ∧
    FaceConclusion.{u} red d ∅ (groupAction red x) (groupU red x) := by
  have h := deleted_face.{u} (d.index_geometry red).1 (stable red t) (fixes red t) hn hc
  have hs : ({t.simple 1} : Finset F.P) \ OmegaPos d (action red t) = ∅ := by
    rw [positives red t, Finset.sdiff_self]
  rw [← hs]
  exact h

theorem dimension_sum :
    p_w d (action red t) + r_w (action red t) + (Omega d (action red t)).card = 12 := by
  rw [(counts red t).1,(counts red t).2,obstruction_count red t]

theorem dense_lie (hn : F.Implements n (action red t).toLinearMap) (hi : n^2 = 1)
    (x : Null G) (hc : IsConj (expPoint red x).val n) :
    DenseConeOrbit red x ∧ ringKrullDim (Coord x.property) = 12 := by
  refine ⟨(KernelField.dense_closed red x).mp
    (dense_at_empty red (empty_index.{0} red t hn x hc).1),?_⟩
  rw [(dimension_of_pair red d hn hi x hc).1, dimension_sum red t]
  norm_num

theorem dense_group (hn : F.Implements n (action red t).toLinearMap) (hi : n^2 = 1) :
    DenseGroupOrbit red n hi ∧
    ringKrullDim (GroupCoord red (psiPoint red ⟨n,hi⟩)) = 12 := by
  let x := psiPoint red ⟨n,hi⟩
  have hc : IsConj (expPoint red x).val n := by unfold x; rw [expPoint_psiPoint]
  refine ⟨dense_at_group red n hi
    (dense_at_empty red (empty_index.{0} red t hn x hc).1),?_⟩
  rw [(dimension_of_pair red d hn hi x hc).2.1, dimension_sum red t]
  norm_num

end
end PhaseTwo.ManuscriptTableC
