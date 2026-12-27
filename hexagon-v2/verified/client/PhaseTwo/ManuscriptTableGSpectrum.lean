import PhaseTwo.ManuscriptTableGDense
import PhaseTwo.ManuscriptTableCDense

/-!
# Density in both prime spectra for the two full-face G₂ entries
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

open _root_.PhaseTwo.ManuscriptTableC (DenseGroupOrbit)
open CharTwo.AstraSprint.TheoremD (DenseConeOrbit)

universe v

variable {red : G.Reductive} {x : Null G} {J : Finset F.P}
    {P R B C M D : ℕ} {S : Set F.P}

theorem Entry.topological (e : Entry.{v} red d w J ∅ P R B C M D S)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hc : IsConj (expPoint red x).val n) :
    DenseGroupOrbit red n hi ∧ DenseConeOrbit red x := by
  have h := (e.dense hn (x := psiPoint red ⟨n,hi⟩) (by rw [expPoint_psiPoint])).1
  let I := fun q : {g : G.Point K // g^2 = 1} => Orbit.ideal (G.involutionAction red.smooth)
    (involutionEval q.val q.property)
  have heq : I (expPoint red (psiPoint red ⟨n,hi⟩)) = ⊥ := h
  rw [expPoint_psiPoint] at heq
  constructor
  · let O := Set.range fun g : G.Point K =>
      (⟨RingHom.ker (g.eval.comp ((G.involutionAction red.smooth).orbitAt (involutionEval n hi))),
        RingHom.ker_isPrime _⟩ : PrimeSpectrum G.Involutions)
    have he : PrimeSpectrum.vanishingIdeal O = ⊥ := by
      apply bot_unique
      intro a ha
      apply (le_of_eq heq)
      apply G.separating_of_smooth red.smooth
      intro g
      rw [map_zero]
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha _ (Set.mem_range_self g)
    change Dense O
    rw [dense_iff_closure_eq,← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,he,
      PrimeSpectrum.zeroLocus_bot]
  apply (KernelField.dense_closed red x).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  exact Ideal.mem_bot.mp (le_of_eq (e.dense hn hc).2 ((coneIdeal_mem red x a).mpr ha))

end PhaseTwo.ManuscriptTable.GTwo
