import RealizationRootLine

/-! # Root multiplicities and the dimension criterion in characteristic zero -/

noncomputable section
namespace PhaseTwo.Manuscript.Forms

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {a : D.P} {v w : H.lie}
  [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

namespace Geometry
variable (g : Geometry E)
include g

theorem positiveLine (ha : a ∈ E.roots) (hv : D.T.Weight a v) (hw : D.T.Weight a w)
    (hn : w ≠ 0) : ∃ c : L, v = c • w := by
  obtain ⟨P⟩ := g.pins
  obtain ⟨c,hc⟩ := (P a ha).spans g ha hv
  obtain ⟨b,hb⟩ := (P a ha).spans g ha hw
  have h : b ≠ 0 := fun e => hn (hb.trans (by rw [e,zero_smul]))
  exact ⟨c*b⁻¹,by rw [hc,hb,← smul_smul,inv_smul_smul₀ h]⟩

theorem rootLine (ha : a ≠ 0) (hv : D.T.Weight a v) (hw : D.T.Weight a w) (hn : w ≠ 0) :
    ∃ c : L, v = c • w := by
  rcases g.support _ ha _ hn hw with h|h
  · exact g.positiveLine h hv hw hn
  obtain ⟨z,hz⟩ := E.reflection_normalizes _ h
  have he : E.rootReflection (-a) a = -a := by
    have hi := E.reflection_neg _ h
    rw [map_neg,neg_neg] at hi
    simpa only [neg_neg] using congrArg Neg.neg hi
  have hx := Implements.adjoint (F := D) (w := E.rootReflection (-a)) (g := z) hz hv
  have hy := Implements.adjoint (F := D) (w := E.rootReflection (-a)) (g := z) hz hw
  rw [he] at hx hy
  obtain ⟨c,hc⟩ := g.positiveLine h hx hy ((localAdEquiv z).map_ne_zero_iff.mpr hn)
  refine ⟨c,(localAdEquiv z).injective ?_⟩
  rw [map_smul]
  exact hc

theorem plusTangent (ha : a ∈ E.roots) (hv : D.T.Weight a v) : v ∈ subgroupLie D.plus := by
  obtain ⟨_,w,hw,hn,hwt⟩ := (E.positive _).mp ha
  obtain ⟨c,rfl⟩ := g.positiveLine ha hv hwt hn
  exact (subgroupLie D.plus).smul_mem c hw

theorem onto : Function.Surjective E.rootEmbedding := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨S,f,hf,rfl⟩ := ad_expansion D.T x
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨hw,hn⟩ := hf _ ha
  by_cases he : a = 0
  · subst a
    refine ⟨(⟨f 0,g.central _ hw⟩,0),?_⟩
    simp [rootEmbedding_apply]
  let i : E.signedRoots := ⟨a,(E.mem_signedRoots _).mpr (g.support _ he _ hn hw)⟩
  obtain ⟨c,hc⟩ := g.rootLine he hw (E.signedVector_weight i) (E.signedVector_ne i)
  refine ⟨(0,Pi.single i c),?_⟩
  rw [rootEmbedding_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [Submodule.coe_zero,zero_add,Pi.single_eq_same,hc]
  intro j _ hj
  simp only [Pi.single_eq_of_ne hj,zero_smul]

theorem dimension : Module.finrank L H.lie = D.rank + E.signedRoots.card := by
  rw [← coordinateRank E]
  exact (LinearEquiv.ofBijective E.rootEmbedding ⟨injectiveCoordinates E,g.onto⟩).finrank_eq.symm

end Geometry

theorem cartan_iff_dimension (hr : E.NoDouble) :
    Cartan E ↔ Module.finrank L H.lie = D.rank + E.signedRoots.card := by
  exact ⟨fun hc => (show Geometry E from ⟨hc,smoothTarget H,H.separating_of_reduced,hr⟩).dimension,
    fun he => cartanOfRank he.le⟩

#print axioms Geometry.rootLine
#print axioms cartan_iff_dimension

end PhaseTwo.Manuscript.Forms
