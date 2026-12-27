import PhaseTwo.ManuscriptOppositionBorel
import PhaseTwo.ManuscriptSteinbergSelfDecompose
import PhaseTwo.ManuscriptDetect
import PhaseTwo.ManuscriptDetectMaximal
import PhaseTwo.ManuscriptBoundData
import PhaseTwo.ManuscriptBoundGeometry

/-!
# Detection of the identity component of a torus centralizer

Part of the geometric input to Corollary 10.3 in arbitrary positive characteristic.
-/
namespace PhaseTwo.ManuscriptOpposition
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open CharTwo.Symbol PhaseTwo.ManuscriptPicard.Unipotent PhaseTwo.Manuscript.Forms
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} {π : Symbol.Action K (G.Point K) V}

open PhaseTwo.ManuscriptDetect

variable [IsAlgClosed K] [Algebra.FiniteType K A] {p : ℕ} [Fact p.Prime] [CharP K p]
    (T : G.Torus r)

theorem central_eq (sm : SmoothConnected G) (h : T.Maximal) (adj : T.Adjust)
    (rad : Radical p G) : T.central ⊤ = T.τ.range := by
  let := sm.domain p
  obtain ⟨hs,hc,hp⟩ := CrossSection.Centralizer.decompose p T h G.separating_of_reduced
  have ht := T.le_central (H := ⊤) le_top
  obtain ⟨C,hC,hX⟩ := hs.in_borel
  have hb (B : Subgroup (G.Point K)) (hB : G.Borel B) (htB : T.τ.range ≤ B) :
      {x | x ∈ T.central ⊤ ∧ Power p x} ⊆ (B : Set (G.Point K)) := by
    obtain ⟨g,hg,he⟩ := adj.borel B C hB hC htB (ht.trans hX)
    exact fun x hx => (he _).mpr (hX (T.central_normalized hg x hx.1))
  have hu := ManuscriptDetect.detects p sm rad adj _ hc
    ⟨(T.central ⊤).one_mem,0,one_pow _⟩ (fun _ hx => hx.2) hb
  apply le_antisymm _ ht
  intro x hx
  obtain ⟨t,ht',u,hu',hu'',rfl⟩ := hp x hx
  rwa [hu u ⟨hu',hu''⟩,mul_one]

end
end PhaseTwo.ManuscriptOpposition
