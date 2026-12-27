import PhaseTwo.ManuscriptPicardDepthLines

/-!
# A regular sequence of transverse monic equations

Each added equation is still monic on its own line after passing
to the quotient by the preceding equations. This proves regularity
without any smoothness assumptions on that quotient.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

open CharTwo Module

variable {K ι σ : Type} [Field K] [Fintype ι] [Fintype σ] {n : ℕ}

section

variable {R : Type} [CommRing R]

def MonicDirection (a : R) (s : R →+* R[X]) (y : R) : Prop :=
  (s a).Monic ∧ ∀ x : R, eval y (s x) = x

def StableLine (s : R →+* R[X]) (J : Ideal R) : Prop :=
  ∀ Q : Ideal R, J ≤ Q → ∀ x ∈ J, (s x).map (Ideal.Quotient.mk Q) = 0

theorem StableLine.adjoin_step {s : R →+* R[X]} {J : Ideal R} (h : StableLine s J)
    {a : R} (ha : s a = C a) : StableLine s (adjoin J a) := by
  intro Q hQ x hx
  have ha' : a ∈ Q := hQ (mem_adjoin.mpr ⟨1,by simp⟩)
  have hJ : J ≤ Q := le_trans le_sup_left hQ
  obtain ⟨t,ht⟩ := mem_adjoin.mp hx
  have he := h Q hJ _ ht
  rwa [map_sub,map_mul,ha,Polynomial.map_sub,Polynomial.map_mul,map_C,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha',map_zero,zero_mul,sub_zero] at he

theorem MonicDirection.regular {s : R →+* R[X]} {J : Ideal R} {a y : R}
    (h : MonicDirection a s y) (hj : StableLine s J) : Regular J a := by
  intro x hx
  have he := hj J le_rfl (a*x) hx
  rw [map_mul,Polynomial.map_mul] at he
  let q := Ideal.Quotient.mk J
  have hz : (s x).map q = 0 :=
    (mem_nonZeroDivisors_iff.mp (h.1.map q).mem_nonZeroDivisors).1 _ he
  have hh := eval_map_apply (p := s x) q y
  rw [hz,eval_zero,h.2] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh.symm

theorem grade_of_monic (I : Ideal R) (a : Fin n → R) (s : Fin n → R →+* R[X]) (y : Fin n → R)
    (ha : ∀ i, a i ∈ I) (hm : ∀ i, MonicDirection (a i) (s i) (y i))
    (hf : ∀ i j, i ≠ j → s i (a j) = C (a j)) : Grade I ⊥ n := by
  have h (t : Finset (Fin n)) (J : Ideal R) (hj : ∀ i ∈ t, StableLine (s i) J) :
      Grade I J t.card := by
    induction t using Finset.induction_on generalizing J with
    | empty => exact .done
    | @insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi]
      refine .step (ha i) ((hm i).regular (hj i (Finset.mem_insert_self ..))) (ih _ ?_)
      intro j hj'
      exact (hj j (Finset.mem_insert_of_mem hj')).adjoin_step
        (hf j i (fun e => hi (e ▸ hj')))
  simpa using h Finset.univ ⊥ (fun i _ Q _ x hx => by
    rw [Ideal.mem_bot] at hx
    rw [hx,map_zero,Polynomial.map_zero])

end

omit [Fintype σ] in
theorem grade_forms (I : Ideal (Poly ι K)) (w : σ → ι → K) (u v : Fin n → ι → K)
    (hw : ∀ i j, w i ⬝ᵥ v j = 0) (hu : ∀ i j, u i ⬝ᵥ v j = if i=j then 1 else 0)
    (hrel : ∀ i, ∃ f : (Poly σ K)[X], f.Monic ∧ f.eval₂ (forms w).toRingHom (form (u i)) ∈ I) :
    Grade I ⊥ n := by
  choose f hf hr using hrel
  refine grade_of_monic I _ (fun i => (move (v i) (form (u i))).toRingHom)
    (fun i => form (u i)) hr ?_ ?_
  · intro i
    exact ⟨move_monic (fun j => hw j i) (by simp [hu]) (hf i),move_back _ _⟩
  intro i j hij
  exact move_fixed (fun k => hw k i) (by simp [hu,Ne.symm hij]) _ _

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
