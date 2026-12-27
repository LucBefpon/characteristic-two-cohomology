import PhaseTwo.ManuscriptChowDivisors

/-!
# Prime filtration with generic lengths, including the class of a nonreduced subscheme
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

variable (F R)
def primeMap : IntegralCycles F R →ₗ[ℤ] CH3 F R :=
  Finsupp.linearCombination ℤ (fun P : Component F R =>
    cl F (codimThree F R) P.val (Or.inr P.property.2.le))

variable {F R}
def Measures (I : Ideal R) (z : IntegralCycles F R) : Prop :=
  ∀ P : Component F R, ∃ n : ℕ, mult P.val I = n ∧ z P = n

theorem Measures.unique {I : Ideal R} {z t : IntegralCycles F R} (h : Measures I z)
    (g : Measures I t) : z = t := by
  ext P
  obtain ⟨n,hn,he⟩ := h P
  obtain ⟨k,hk,hf⟩ := g P
  rw [he,hf,show n = k by exact_mod_cast hn.symm.trans hk]

theorem measures_lower {I : Ideal R} (h : (codimThree F R).lower I) :
    Measures I (0 : IntegralCycles F R) := fun P =>
  ⟨0,by rw [mult_off _ (smaller_off P h),Nat.cast_zero],by simp⟩

theorem measures_sum {I : Ideal R} {x : R} {z t : IntegralCycles F R}
    (h : Measures (residual I x) z) (g : Measures (cut I x) t) : Measures I (z+t) := by
  intro P
  obtain ⟨n,hn,he⟩ := h P
  obtain ⟨k,hk,hf⟩ := g P
  exact ⟨n+k,by rw [mult_split _ _ x,hn,hk,Nat.cast_add],
    by rw [Finsupp.add_apply,he,hf,Nat.cast_add]⟩

variable [Algebra.FiniteType F R]
theorem measures_prime (P : Component F R) : Measures P.val (Finsupp.single P (1 : ℤ)) := by
  intro Q
  by_cases h : P = Q
  · subst Q
    exact ⟨1,by rw [mult_self,Nat.cast_one],by simp⟩
  exact ⟨0,by rw [mult_off _ (components_disjoint h),Nat.cast_zero],
    by rw [Finsupp.single_eq_of_ne (Ne.symm h),Nat.cast_zero]⟩

theorem prime_filtration (I : Ideal R) (h : (codimThree F R).bound I) :
    ∃ z : IntegralCycles F R, Measures I z ∧ primeMap F R z = cl F _ I h := by
  let := Algebra.FiniteType.isNoetherianRing F R
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases l : (codimThree F R).lower I
    · exact ⟨0,measures_lower l,by rw [map_zero,cl_lower _ _ _ _ l]⟩
    have htop : I ≠ ⊤ := fun he => l (Or.inl he)
    by_cases hi : I.IsPrime
    · let P : Component F R :=
        ⟨I,hi,(h.resolve_left htop).eq_of_not_lt fun h' => l (Or.inr h')⟩
      exact ⟨_,measures_prime P,by rw [primeMap,Finsupp.linearCombination_single,one_smul]⟩
    rw [Ideal.isPrime_iff,and_iff_right htop] at hi
    push Not at hi
    obtain ⟨x,y,hxy,hx,hy⟩ := hi
    have he : I < residual I x := lt_of_le_not_ge (fun z hz => I.mul_mem_left x hz)
      (fun h' => hy (h' hxy))
    have hf : I < cut I x := lt_of_le_not_ge le_sup_left
      (fun h' => hx ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans h')))
    obtain ⟨z,hz,hc⟩ := ih _ he (bounded F h he.le)
    obtain ⟨t,ht,hd⟩ := ih _ hf (bounded F h hf.le)
    exact ⟨z+t,measures_sum hz ht,by rw [map_add,hc,hd,← cl_split _ _ I x h]⟩

end
end PhaseTwo.ManuscriptChow
