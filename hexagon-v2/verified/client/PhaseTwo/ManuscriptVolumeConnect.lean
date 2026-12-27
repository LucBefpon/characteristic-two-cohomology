import PhaseTwo.ManuscriptVolumeReplace

/-!
# Connecting two invertible frames by single-coordinate exchanges
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

variable {k R : Type} [Field k] [AddCommGroup R] [Module k R]

theorem exceptional (k : Type) [Field k] [Module k R] {a b : R} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ u : k, ∀ c : k, c ≠ u → a + c • b ≠ 0 := by
  by_cases he : ∃ c : k, a + c • b = 0
  · obtain ⟨u,hu⟩ := he
    have hn : b ≠ 0 := fun h₀ => h.elim (fun h₁ => h₁ (by simpa [h₀] using hu))
      (fun h₁ => h₁ h₀)
    refine ⟨u,fun c hc h₀ => ?_⟩
    have hh := add_left_cancel (h₀.trans hu.symm)
    exact hc ((smul_left_injective k hn) hh)
  exact ⟨0,fun c _ hc => he ⟨c,hc⟩⟩

def AffineIn (k : Type) [Field k] [Module k R] (J : (ι → R) → R) : Prop :=
  ∀ s i a b (c : k), J (Function.update s i (a+c • b)) =
    J (Function.update s i a) + c • J (Function.update s i b)

theorem connected [Fintype ι] [Infinite k] {J : (ι → R) → R} (hm : AffineIn k J)
    {W : Type} (f : (ι → R) → W)
    (h : ∀ s t, J s ≠ 0 → J t ≠ 0 → ∀ i, (∀ j, j ≠ i → t j = s j) → f s = f t)
    (s t : ι → R) (hs : J s ≠ 0) (ht : J t ≠ 0) : f s = f t := by
  suffices ∀ I : Finset ι, ∀ s t, J s ≠ 0 → J t ≠ 0 →
      (∀ j, j ∉ I → t j = s j) → f s = f t from
    this Finset.univ s t hs ht (by simp)
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro u v _ _ he
    rw [show v = u from funext fun j => he j (Finset.notMem_empty j)]
  | @insert i I hi ih =>
    intro u v hu hv he
    obtain ⟨a,ha⟩ := exceptional k (b := J (Function.update u i (v i))) (Or.inl hu)
    obtain ⟨b,hb⟩ := exceptional k (a := J (Function.update v i (u i))) (Or.inr hv)
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({a,b} : Finset k)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
    let x := u i + c • v i
    have h₁ : J (Function.update u i x) ≠ 0 := by
      unfold x
      rw [hm,Function.update_eq_self]
      exact ha c hc.1
    have h₂ : J (Function.update v i x) ≠ 0 := by
      unfold x
      rw [hm,Function.update_eq_self]
      exact hb c hc.2
    refine (h u _ hu h₁ i (fun _ hj => Function.update_of_ne hj ..)).trans
      (Eq.trans (ih _ _ h₁ h₂ ?_) (h v _ hv h₂ i (fun _ hj => Function.update_of_ne hj ..)).symm)
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    rw [Function.update_of_ne hji,Function.update_of_ne hji]
    exact he j (by simp [hji,hj])

end
end PhaseTwo.ManuscriptVolume
