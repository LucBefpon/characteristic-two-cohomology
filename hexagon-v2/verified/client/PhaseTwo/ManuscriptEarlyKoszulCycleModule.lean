import PhaseTwo.ManuscriptEarlyKoszulCoordinates
import PhaseTwo.ManuscriptEarlyKoszulFiniteType

/-! # Noetherianity of cycles in all multidegrees and twists -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

def pureCycles (S : Series d R) (q : d.SectionData) (μ : F.P) (f : Arrow R X Y) :
    Set (Ambient A X) := {z | ∃ (b : D I) (r : ℕ) (x : X.idx → A),
      x ∈ cycles f (S.twist q (ray d μ r)) b ∧ tag (b,r) x = z}

variable (red : G.Reductive) {r : ℕ}

include red in
theorem row_product (hμ : d.Dominant μ)
    (hx : x ∈ rows (S.twist q (ray d μ r)) X a) (i : X.idx) :
    x i ∈ (S.family q μ).space (a-X.deg i,r) * d.inducedSpace μ := by
  by_cases h : x i = 0
  · rw [h];exact Submodule.zero_mem _
  have hm := rows_iff.mp hx i
  let z : Label I := (a-X.deg i,r)
  have he : 0 ≤ z.1 := (S.twist q _).pos hm h
  rw [family_eq (z := z) he,multiplication red d (S.total_dom μ red hμ he) hμ]
  rw [S.twist_eq q _ he] at hm
  rw [show S.total μ z + μ = ray d μ r + S.weight (a-X.deg i) by
    unfold Series.total ray z;dsimp only;abel]
  exact hm

include red in
theorem tagged_finite (S : Series d R) (q : d.SectionData) (hμ : d.Dominant μ) (f : Arrow R X Y) :
    (Submodule.span (S.family q μ).sums (pureCycles S q μ f)).FG := by
  let E := S.family q μ
  let : Algebra.FiniteType K E.sums := S.finiteType q red hμ
  let := Algebra.FiniteType.isNoetherianRing K E.sums
  obtain ⟨T,hT,ht⟩ := coordinate_fg E X _ (Module.Finite.iff_fg.mp (finite_spaces q μ))
  apply hT.of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨b,r,x,hx,rfl⟩
  change tag (b,r) x ∈ T
  rw [tag_sum]
  apply T.sum_mem
  intro i _
  have hm := row_product red hμ (cycles_iff.mp hx).1 i
  refine Submodule.mul_induction_on (C := fun u =>
    tag (b,r) (Pi.single i u : X.idx → A) ∈ T) hm ?_ ?_
  · intro u hu v hv
    let w : Label I := (b-X.deg i,r)
    have hs := T.smul_mem (E.incl w ⟨u,hu⟩) (ht i v hv)
    rw [coordinate_mul,show w+(X.deg i,0) = (b,r) by simp [w]] at hs
    exact hs
  · intro u v hu hv
    rw [tag_single_add];exact T.add_mem hu hv

end
end PhaseTwo.Manuscript.Koszul
