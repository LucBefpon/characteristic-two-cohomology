import PhaseTwo.ManuscriptEarlyKoszulMaps

/-! # Direct sums in the linearity test -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {J : Type} [Fintype J] (M : J → Parts R B)

def prod : Parts R (J → B) where
  part a := Submodule.pi Set.univ (fun j => M j a)
  mul hu hx j _ := (M j).mul hu (hx j trivial)
  pos hx hn := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    exact (M j).pos (hx j trivial) hj
  finite a := Module.Finite.iff_fg.mpr (Submodule.fg_pi fun j =>
    Module.Finite.iff_fg.mp ((M j).finite a))

omit [Fintype I] [IsScalarTower K A B] in
theorem prod_mem {x : J → B} : x ∈ prod M a ↔ ∀ j, x j ∈ M j a :=
  ⟨fun h j => h j trivial,fun h j _ => h j⟩

theorem prod_linear (h : ∀ j, Linear (M j) n r) : Linear (prod M) n r := by
  intro m hm X Y f hf a ha x hx
  let p (j : J) : (J → B) →ₗ[A] B := LinearMap.proj j
  let q (j : J) : B →ₗ[A] (J → B) := LinearMap.single A (fun _ : J => B) j
  have hp (j : J) : Maps (prod M) (M j) (p j) := fun _ _ hx => hx j trivial
  have hq (j : J) : Maps (M j) (prod M) (q j) := by
    intro a u hu
    apply (prod_mem M).mpr
    intro i
    change (Pi.single j u : J → B) i ∈ M i a
    by_cases he : i = j
    · subst i;rw [Pi.single_eq_same];exact hu
    · rw [Pi.single_eq_of_ne he];exact Submodule.zero_mem _
  have he : x = ∑ j, q j ∘ (p j ∘ x) := by
    funext k l
    rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · change x k l = (Pi.single l (x k l) : J → B) l
      rw [Pi.single_eq_same]
    · exact fun j _ hj => Pi.single_eq_of_ne (Ne.symm hj) _
  rw [he]
  exact Submodule.sum_mem _ fun j _ => (hq j).trivial
    (h j m hm f hf a ha ((hp j).cycle hx))

end
end PhaseTwo.Manuscript.Koszul
