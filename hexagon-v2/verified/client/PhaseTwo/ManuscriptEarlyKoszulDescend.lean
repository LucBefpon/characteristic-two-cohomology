import PhaseTwo.ManuscriptEarlyKoszulRaise

/-! # Descent of linearity after doubling twice -/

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

variable (S : Series d R) {J : Type} [Fintype J] {s : Seed d} (H : Frame s J)
  (q : d.SectionData) {x : A}
open PhaseTwo.Manuscript.Koszul.Frame

omit [Fintype I] [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem next_add (d : F.Data) (μ ν : F.P) :
    nextWeight d (μ+ν) = nextWeight d μ + four ν := by
  unfold nextWeight four Frame.twice
  abel

omit [CharP K 2] in
theorem fourth_twist_mem (hx : x ∈ S.fourth.twist q (nextWeight d μ) a) :
    x ∈ d.inducedSpace (nextWeight d (μ+S.weight a)) := by
  rw [next_add,← S.fourth_weight]
  exact S.fourth.twist_mem q hx

def Frame.vector (μ : F.P) :
    Vector (H.representation S) (S.fourth.twist q (nextWeight d μ)) (S.twist q μ) where
  val := H.endpoint
  mem {a x} hx j := by
    by_cases h : 0 ≤ a
    · rw [S.twist_eq q _ h]
      exact H.endpoint_mem (fourth_twist_mem S q hx) j
    · have hz := Parts.of_neg hx h
      rw [hz,H.endpoint_zero]
      exact Submodule.zero_mem _
  zero := H.endpoint_zero
  add hx hy := H.endpoint_add (fourth_twist_mem S q hx) (fourth_twist_mem S q hy)
  mul hx hy := H.endpoint_mul (S.fourth_mem hx) (fourth_twist_mem S q hy)

def Frame.transfer (μ : F.P) :
    Transfer (H.pairing S) (S.twist q μ) (S.fourth.twist q (nextWeight d μ)) where
  vec := H.vector S q μ
  w := s.top
  mem {a x} hx := by
    rw [S.power_eq]
    by_cases hn : x = 0
    · rw [hn,zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero]
      exact Submodule.zero_mem _
    rw [S.fourth.twist_eq q _ ((S.twist q μ).pos hx hn),S.fourth_weight,← next_add]
    exact inducedSpace_mul s.top_mem (Seed.fourth_mem (S.twist_mem q hx))
  law hx j := by
    rw [S.power_eq]
    exact H.endpoint_law (S.twist_mem q hx) j

theorem descend_fourth (red : G.Reductive)
    (h : Linear (S.fourth.twist q (nextWeight d μ)) n 0)
    (hp : ∀ j < n, Next (R4 R) j) : Linear (S.twist q μ) n 0 := by
  obtain ⟨s⟩ := seed_exists red d
  obtain ⟨m,⟨H⟩⟩ := s.frame
  exact (H.transfer S q μ).linear h hp

end
end PhaseTwo.Manuscript.Koszul
