import PhaseTwo.ManuscriptSpringerRising
import PhaseTwo.ManuscriptSpringerSimple

/-!
# Opposite cells indexed by the positive roots
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [IsAlgClosed K]

structure OppositeCharts (d : F.Data) where
  upper : Frame F d.twiceRho (↥d.roots)
  lower : Frame F (-d.twiceRho) (↥d.roots)
  positive : ∀ i, upper.weight i = i.val
  negative : ∀ i, lower.weight i = -i.val
  right : upper.Chart
  left : lower.Chart

theorem oppositeCharts [Algebra.FiniteType K A] (g : Geometry d) (hr : d.RootRank) : Nonempty (OppositeCharts d) := by
  obtain ⟨u,hu,_⟩ := (ascending g).frame g hr
  obtain ⟨l,hl,_⟩ := (descending g).frame g hr
  exact ⟨⟨u,l,hu,hl,u.chart.some,l.chart.some⟩⟩

namespace OppositeCharts
variable (c : OppositeCharts d) (g : Geometry d)

theorem up_degree (i : d.roots) : d.height i.val = ↑(c.upper.degree i) := by
  have h := c.upper.degree_eq i
  rw [c.positive] at h
  exact h

theorem down_degree (i : d.roots) : d.height i.val = ↑(c.lower.degree i) := by
  have h := c.lower.degree_eq i
  rw [c.negative,neg_pair,pair_neg',neg_neg] at h
  exact h

include g in
theorem up_min (i : d.roots) : 2 ≤ c.upper.degree i := by
  have := min_height g i.property
  have := c.up_degree i
  omega

include g in
theorem down_min (i : d.roots) : 2 ≤ c.lower.degree i := by
  have := min_height g i.property
  have := c.down_degree i
  omega

variable {i : d.roots}

include g in
theorem up_simple (hi : i.val ∈ simpleRoots d.roots) : c.upper.degree i = 2 := by
  have := g.support.height_simple g.reduced hi
  have := c.up_degree i
  omega

include g in
theorem down_simple (hi : i.val ∈ simpleRoots d.roots) : c.lower.degree i = 2 := by
  have := g.support.height_simple g.reduced hi
  have := c.down_degree i
  omega

def simples (d : F.Data) : Finset (↥d.roots) :=
  Finset.univ.filter (fun i => i.val ∈ simpleRoots d.roots)

omit [IsAlgClosed K] in
theorem mem_simples : i ∈ simples d ↔ i.val ∈ simpleRoots d.roots := by
  simp [simples]

end OppositeCharts

end
end PhaseTwo.ManuscriptSpringer
