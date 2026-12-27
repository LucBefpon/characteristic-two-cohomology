import PhaseTwo.GroundFiltrationGraded

/-! # Transporting the grading and keeping the grading on a literal kernel -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {T : Submodule K M} {D : ℕ → Submodule K M}
    {U : Submodule K N} {C : ℕ → Submodule K N}


def SumData.transport (s : SumData T D) (e : M ≃ₗ[K] N)
    (ht : ∀ x, e x ∈ U ↔ x ∈ T) (hd : ∀ n x, e x ∈ C n ↔ x ∈ D n) : SumData U C where
  π n := e.toLinearMap.comp ((s.π n).comp e.symm.toLinearMap)
  le n y hy := by
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (ht _).mpr (s.le n ((hd n _).mp hy))
  projects n y hy := by
    obtain ⟨x,rfl⟩ := e.surjective y
    change e (s.π n (e.symm (e x))) ∈ C n
    rw [e.symm_apply_apply]
    exact (hd n _).mpr (s.projects n x ((ht _).mp hy))
  fixes n y hy := by
    obtain ⟨x,rfl⟩ := e.surjective y
    change e (s.π n (e.symm (e x))) = e x
    rw [e.symm_apply_apply,s.fixes n _ ((hd n _).mp hy)]
  lower n q h y hy := by
    obtain ⟨x,rfl⟩ := e.surjective y
    change e (s.π n (e.symm (e x))) = 0
    rw [e.symm_apply_apply,LinearMap.mem_ker.mp (s.lower n q h ((hd q _).mp hy)),map_zero]
  full y hy := by
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨I,hI⟩ := s.full x ((ht _).mp hy)
    refine ⟨I,?_⟩
    change ∑ n ∈ I, e (s.π n (e.symm (e x))) = e x
    rw [e.symm_apply_apply,← map_sum,hI]

def SumData.subspace (s : SumData ⊤ D) (T : Submodule K M)
    (h : ∀ n x, x ∈ T → s.π n x ∈ T) : SumData T (fun n => D n ⊓ T) where
  π := s.π
  le _ := inf_le_right
  projects n x hx := ⟨s.projects _ x Submodule.mem_top,h n x hx⟩
  fixes n x hx := s.fixes n x hx.1
  lower n q he := le_trans inf_le_left (s.lower n q he)
  full x _ := s.full x Submodule.mem_top

end
end PhaseTwo.GroundFiltration
