import PhaseTwo.ManuscriptPicardDepthExact

/-!
# Avoidance of embedded primes on a complete intersection

If the bad locus contains only primes of grade greater than the
number of equations, a section vanishing away from it vanishes
identically. This also applies after cutting by one extra equation.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

variable {R ι : Type} [CommRing R] {J Q I : Ideal R} {a x : R} {n r : ℕ}

def annihilator (Q : Ideal R) (x : R) : Ideal R where
  carrier := {a | a * x ∈ Q}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by simpa [add_mul] using Q.add_mem ha hb
  smul_mem' := fun s t ht => by simpa [smul_eq_mul,mul_assoc] using Q.mul_mem_left s ht

theorem multiple (Q : Ideal R) (x y : R) :
    annihilator Q x ≤ annihilator Q (y*x) := by
  intro a ha
  change a * (y*x) ∈ Q
  rw [mul_left_comm]
  exact Q.mul_mem_left y ha

/-- All primes in the specified locus contain a regular sequence
of at least the indicated length. -/
def Codim (I : Ideal R) (r : ℕ) : Prop :=
  ∀ P : Ideal R, P.IsPrime → I ≤ P → Grade P ⊥ r

theorem Codim.weaken (h : Codim I (r+1)) : Codim I r :=
  fun P hP hi => (h P hP hi).weaken

variable [IsNoetherianRing R]

theorem membership (s : Sequence Q ⊥ r) (h : Codim I (r+1))
    (hx : ∀ a ∈ I, ∃ n : ℕ, a^n * x ∈ Q) : x ∈ Q := by
  by_contra hn
  let bad (y : R) := y ∉ Q ∧ annihilator Q x ≤ annihilator Q y
  let : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  obtain ⟨y,⟨hy,hxy⟩,hm⟩ :=
    exists_maximalFor_of_wellFoundedGT bad (annihilator Q) ⟨x,hn,le_rfl⟩
  let P := annihilator Q y
  have hP : P.IsPrime := by
    refine ⟨?_,?_⟩
    · intro ht
      have hy' : 1 * y ∈ Q := show (1:R) ∈ P from ht.symm ▸ Submodule.mem_top
      exact hy (by simpa using hy')
    intro a b hab
    by_cases hb : b ∈ P
    · exact Or.inr hb
    have hi := multiple Q y b
    refine Or.inl (hm (show bad (b*y) from ⟨hb,hxy.trans hi⟩) hi ?_)
    change a * (b*y) ∈ Q
    rwa [← mul_assoc]
  have hi : I ≤ P := by
    intro a ha
    obtain ⟨n,hn⟩ := hx a ha
    exact hP.mem_of_pow_mem n (hxy hn)
  exact hy (cancel s (h P hP hi) (fun _ hm => hm))

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
