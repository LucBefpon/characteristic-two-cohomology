import PhaseTwo.ManuscriptEarlyKoszulLarge

/-! # Linear resolutions for the flag multisection ring -/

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

open PhaseTwo.Manuscript.Koszul.Frame

def depth : ℕ → ℕ
  | 0 => 0
  | k+1 => 4*depth k + 1

theorem depth_ge (k : ℕ) : k ≤ depth k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [depth];omega

omit [Fintype I] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem direction_next (d : F.Data) (μ : F.P) :
    direction d (nextWeight d μ) = (4:ℕ) • direction d μ := by
  unfold direction nextWeight
  rw [four_eq]
  abel

omit [Fintype I] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem ray_next (d : F.Data) (μ : F.P) (k : ℕ) :
    ray d (nextWeight d μ) (depth k) = ray d μ (depth (k+1)) := by
  unfold ray
  rw [direction_next,depth,add_smul,Nat.mul_comm (4:ℕ),mul_smul]
  unfold direction nextWeight
  rw [four_eq]
  abel

theorem next_dom (red : G.Reductive) (hμ : d.Dominant μ) : d.Dominant (nextWeight d μ) := by
  have hh : nextWeight d μ = μ + direction d μ := by
    unfold direction nextWeight
    rw [four_eq]
    abel
  rw [hh]
  exact dominant_add hμ (direction_dom red hμ)

/-- Simultaneous induction over the lists, to allow passage to a Veronese ring. -/
def Below (q : d.SectionData) (I : Type) [Fintype I] (n : ℕ) : Prop :=
  ∀ {R : RingParts K A I} (S : Series d R), ∀ j < n, AllTwists S q j

theorem down_ray (red : G.Reductive) (hp : Below q I n)
    (k : ℕ) (S : Series d R) (hμ : d.Dominant μ)
    (h : Linear (S.twist q (ray d μ (depth k))) n 0) :
    Linear (S.twist q μ) n 0 := by
  induction k generalizing R μ with
  | zero => simpa only [depth,ray,zero_smul,add_zero] using h
  | succ k ih =>
    have hs : ∀ j < n, Next (R4 R) j := fun j hj => (hp S.fourth j hj).next
    refine descend_fourth S q red ?_ hs
    apply ih S.fourth (next_dom red hμ)
    rw [ray_next]
    exact h.veronese (by decide : 0 < 4) (hp S) (hp S.fourth)

theorem all_twists (red : G.Reductive) (q : d.SectionData) (S : Series d R)
    (n : ℕ) : AllTwists S q n := by
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    have hp : Below q I n := fun S j hj => ih j hj S
    intro μ hμ
    obtain ⟨N,hN⟩ := high_linear red S q hμ (hp S)
    exact down_ray red hp N S hμ (hN (depth N) (depth_ge N))

/-- Each finite initial part of a minimal resolution of the residue field
extends linearly by another finite multigraded free term. -/
theorem multisection_next (red : G.Reductive) (S : Series d R) (n : ℕ) : Next R n :=
  (all_twists red (d.orderSectionData red) S n).next

end
end PhaseTwo.Manuscript.Koszul
