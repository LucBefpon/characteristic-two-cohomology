import PhaseTwo.ManuscriptPicardDepthDimension

/-!
# Associated primes for the trace equations

To treat local equations of the expected codimension, we shall
choose regular lifts of generators of the conormal space. This
file proves the required finiteness and zero-divisor tests.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

variable {K R : Type} [Field K] [CommRing R] {P Q I J M : Ideal R} {n r : ℕ} {a b x : R}

def associated (Q : Ideal R) : Set (Ideal R) :=
  {P | P.IsPrime ∧ ∃ x, P = annihilator Q x}

theorem le_ann (Q : Ideal R) (x : R) : Q ≤ annihilator Q x :=
  fun _ ha => Q.mul_mem_right x ha

theorem ann_proper : annihilator Q x ≠ ⊤ ↔ x ∉ Q := by
  rw [Ideal.ne_top_iff_one]
  change 1*x ∉ Q ↔ _
  rw [one_mul]

theorem ann_congr (h : a - b ∈ Q) : annihilator Q a = annihilator Q b := by
  ext x
  have h₁ := Q.mul_mem_left x h
  rw [mul_sub] at h₁
  change x*a ∈ Q ↔ x*b ∈ Q
  exact ⟨fun hx => by simpa using Q.sub_mem (show x*a ∈ Q from hx) h₁,
    fun hx => by simpa using Q.add_mem h₁ (show x*b ∈ Q from hx)⟩

theorem associated_step (Q : Ideal R) (a : R) :
    associated Q ⊆ associated (adjoin Q a) ∪ associated (annihilator Q a) := by
  rintro _ ⟨hp,x,rfl⟩
  have hle : annihilator Q x ≤ annihilator (adjoin Q a) x :=
    fun _ hx => (show Q ≤ adjoin Q a from le_sup_left) hx
  by_cases he : annihilator (adjoin Q a) x ≤ annihilator Q x
  · exact Or.inl ⟨hp,x,le_antisymm hle he⟩
  obtain ⟨s,hs,hn⟩ := Set.not_subset.mp he
  obtain ⟨t,ht⟩ := mem_adjoin.mp (show s*x ∈ adjoin Q a from hs)
  refine Or.inr ⟨hp,t,?_⟩
  calc
    annihilator Q x = annihilator Q (s*x) := by
      refine le_antisymm (multiple _ _ _) ?_
      intro b hb
      have h : b*s ∈ annihilator Q x := show b*s*x ∈ Q from by rw [mul_assoc]; exact hb
      exact (hp.mem_or_mem h).resolve_right hn
    _ = annihilator Q (a*t) := ann_congr ht
    _ = annihilator (annihilator Q a) t := by
      ext b
      change b*(a*t) ∈ Q ↔ b*t*a ∈ Q
      rw [mul_comm a,mul_assoc]

variable [IsNoetherianRing R]

theorem associated_finite (Q : Ideal R) : (associated Q).Finite := by
  let : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  induction Q using WellFoundedGT.induction with
  | ind Q ih =>
    by_cases hp : Q.IsPrime
    · apply (Set.finite_singleton Q).subset
      rintro _ ⟨h,x,rfl⟩
      have hx := ann_proper.mp h.ne_top
      exact le_antisymm (fun b hb => (hp.mem_or_mem (show b*x ∈ Q from hb)).resolve_right hx)
        (le_ann _ _)
    rcases Ideal.not_isPrime_iff.mp hp with he | ⟨a,ha,b,hb,hab⟩
    · apply Set.finite_empty.subset
      rintro _ ⟨h,x,rfl⟩
      exact (ann_proper.mp h.ne_top (he.symm ▸ Submodule.mem_top)).elim
    have h₁ : Q < adjoin Q a := lt_of_le_not_ge le_sup_left fun h =>
      ha (h (mem_adjoin.mpr ⟨1,by simp⟩))
    have h₂ : Q < annihilator Q a := lt_of_le_not_ge (le_ann _ _) fun h =>
      hb (h (show b*a ∈ Q by rw [mul_comm]; exact hab))
    exact ((ih _ h₁).union (ih _ h₂)).subset (associated_step Q a)

theorem associated_above (Q : Ideal R) (hx : x ∉ Q) :
    ∃ P ∈ associated Q, annihilator Q x ≤ P := by
  let bad (y : R) := y ∉ Q ∧ annihilator Q x ≤ annihilator Q y
  let : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  obtain ⟨y,⟨hy,hxy⟩,hm⟩ :=
    exists_maximalFor_of_wellFoundedGT bad (annihilator Q) ⟨x,hx,le_rfl⟩
  refine ⟨annihilator Q y,⟨⟨ann_proper.mpr hy,?_⟩,y,rfl⟩,hxy⟩
  intro a b hab
  by_cases hb : b ∈ annihilator Q y
  · exact Or.inr hb
  have hi := multiple Q y b
  refine Or.inl (hm (show bad (b*y) from ⟨hb,hxy.trans hi⟩) hi ?_)
  change a * (b*y) ∈ Q
  rwa [← mul_assoc]

theorem regular_of_avoid (h : ∀ P ∈ associated Q, a ∉ P) : Regular Q a := by
  intro x hx
  by_contra hn
  obtain ⟨P,hP,hx'⟩ := associated_above Q hn
  exact h P hP (hx' hx)

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
