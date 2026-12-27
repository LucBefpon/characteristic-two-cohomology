import PhaseTwo.ManuscriptSteinbergSelfAdjust
import PhaseTwo.ManuscriptBoundDataFormal

/-! # Self-centralization from opposite Borels in positive characteristic -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [IsAlgClosed K] [Algebra.FiniteType K A] {r : ℕ}

/-- An invariant tangent vector integrates to an invariant formal arc,
whose closure lies in the connected centralizer. -/
theorem central_lie (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (T : G.Torus r) {v : G.lie} (hw : T.Weight 0 v) : v ∈ subgroupLie (T.central ⊤) := by
  let := hs.domain p
  have hv : v ∈ subgroupLie (⊤ : Subgroup (G.Point K)) := by
    intro a ha
    have he : a = 0 := G.separating_of_reduced fun g => by rw [ha g (Subgroup.mem_top _),map_zero]
    rw [he,map_zero]
  have hH : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  obtain ⟨f,hf⟩ := PhaseTwo.ManuscriptBound.BorelLift.formalPath p le_top (hs.connected K) hv hw
  intro x hx
  have he := f.vanish_locus (x := x) (fun _ hg => hx _ (f.locus_central hH hg))
  rw [← hf]
  exact he 1

/-- The connected centralizer of a maximal torus lies in every
Borel subgroup through it. -/
theorem in_borel (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (T : G.Torus r) (h : T.Maximal) {B : Subgroup (G.Point K)}
    (hB : G.Borel B) (htB : T.τ.range ≤ B) : T.central ⊤ ≤ B := by
  let := hs.domain p
  obtain ⟨C,hC,hX⟩ := (decompose p T h G.separating_of_reduced).1.in_borel
  obtain ⟨g,hg,he⟩ := borel p hs T h B C hB hC htB ((T.le_central le_top).trans hX)
  exact fun x hx => (he _).mpr (hX (T.central_normalized hg x hx))

end Centralizer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Opposite Borels through a maximal torus force all weight-zero
tangent vectors to be toral. No root data are needed. -/
theorem self (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (F : G.Flag) : F.T.SelfCentralizing := by
  have hp : F.T.τ.range ≤ F.plus := F.opposite.symm.le.trans inf_le_left
  have hm : F.T.τ.range ≤ F.minus := F.opposite.symm.le.trans inf_le_right
  have he : F.T.central ⊤ ≤ F.T.τ.range :=
    (le_inf (Centralizer.in_borel p hs F.T F.maximal F.positive hp)
      (Centralizer.in_borel p hs F.T F.maximal F.negative hm)).trans F.opposite.le
  exact fun _ hw => lie_mono he (Centralizer.central_lie p hs F.T hw)

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
