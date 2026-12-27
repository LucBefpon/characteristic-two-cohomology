import CharTwo.DegreeTableC

/-! # The C₃ example in simple-root and ambient coordinates -/

namespace PhaseTwo.ManuscriptTableC
noncomputable section
open CharTwo CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

/-- The indices in the source are zero-based, so node 1 is α₂. -/
def β : Fin 3 → ℤ := unitVec 1
def γ := rootPlusC 3 0 1
def δ := rootPlusC 3 0 2
def θ := rootTwoC 3 0
def η := rootPlusC 3 1 2

def reflect (x : Fin 3 → ℤ) := simpleRefl (typeC 3).C 1 x

theorem coordinates :
    vecC 3 β = ![0,1,-1] ∧ vecC 3 γ = ![1,1,0] ∧ vecC 3 δ = ![1,0,1] ∧
    vecC 3 θ = ![2,0,0] ∧ vecC 3 η = ![0,1,1] := by decide

theorem count : (typeC 3).N = 9 := by decide

theorem gamma_root : γ ∈ (typeC 3).posRoots := by decide
theorem delta_root : δ ∈ (typeC 3).posRoots := by decide

theorem exchanged : reflect γ = δ ∧ γ - δ = β := by decide

theorem difference : γ + δ ∉ (typeC 3).posRoots ∧ -(γ + δ) ∉ (typeC 3).posRoots := by
  decide

theorem cartan_pair : (typeC 3).pair β γ = 1 := by decide

theorem moving :
    (typeC 3).posRoots.filter (fun x => reflect x = x) = {θ,η} := by decide

theorem distinction : θ ≠ η := by decide

end
end PhaseTwo.ManuscriptTableC
