import PhaseTwo.ManuscriptEarlyKoszulEntryMul

/-! # Iterating the Cartier root on the endpoint -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {μ ν : F.P} {x y z : A}


namespace Seed
variable (s : Seed d)

def step (d : F.Data) (μ : F.P) := d.rootSum + (μ+μ)
def twiceStep (d : F.Data) (μ : F.P) := step d (step d μ)
def contract (x : A) := s.root (s.root x)

theorem contract_mem (hx : x ∈ d.inducedSpace (twiceStep d μ)) :
    s.contract x ∈ d.inducedSpace μ :=
  (s.root_spec (s.root_spec hx).1).1

theorem contract_zero : s.contract 0 = 0 := by rw [contract,s.root_zero,s.root_zero]

theorem contract_add (hx : x ∈ d.inducedSpace (twiceStep d μ))
    (hy : y ∈ d.inducedSpace (twiceStep d μ)) :
    s.contract (x+y) = s.contract x + s.contract y := by
  unfold contract
  rw [s.root_add hx hy,s.root_add (s.root_spec hx).1 (s.root_spec hy).1]

theorem contract_sum {J : Type} (r : Finset J) (u : J → A)
    (hu : ∀ i ∈ r, u i ∈ d.inducedSpace (twiceStep d μ)) :
    s.contract (∑ i ∈ r, u i) = ∑ i ∈ r, s.contract (u i) := by
  induction r using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,s.contract_zero]
  | @insert i r hi ih =>
    have h : ∀ j ∈ r, u j ∈ d.inducedSpace (twiceStep d μ) :=
      fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      s.contract_add (hu i (Finset.mem_insert_self _ _)) (Submodule.sum_mem _ h),ih h]

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem square_mem (hx : x ∈ d.inducedSpace μ) : x^2 ∈ d.inducedSpace (μ+μ) := by
  rw [pow_two]
  exact inducedSpace_mul hx hx

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem fourth_mem (hx : x ∈ d.inducedSpace μ) : x^4 ∈ d.inducedSpace (Frame.four μ) := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact square_mem (square_mem hx)

theorem root_mul (hx : x ∈ d.inducedSpace (step d μ)) (hy : y ∈ d.inducedSpace ν) :
    s.root (y^2*x) = y*s.root x := by
  have hh := inducedSpace_mul (square_mem hy) hx
  rw [show ν+ν+step d μ = step d (ν+μ) by unfold step;abel] at hh
  apply s.sq_inj
  rw [(s.root_spec hh).2,s.semi,mul_pow,(s.root_spec hx).2]

theorem contract_mul (hx : x ∈ d.inducedSpace (twiceStep d μ)) (hy : y ∈ d.inducedSpace ν) :
    s.contract (y^4*x) = y*s.contract x := by
  unfold contract
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,s.root_mul hx (square_mem hy),
    s.root_mul (s.root_spec hx).1 hy]

theorem contract_z : s.contract (s.z^2*s.z) = 1 := by
  have hz : s.z ∈ d.inducedSpace (step d 0) := by simp [step,s.zmem]
  have hr : s.root s.z = 1 := by
    apply s.sq_inj
    rw [(s.root_spec hz).2,one_pow]
    exact s.traced
  rw [contract,s.root_mul hz s.zmem,hr,mul_one,hr]

end Seed

end
end PhaseTwo.Manuscript.Koszul
