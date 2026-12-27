import PhaseTwo.ManuscriptEarlyKoszulTensor
import PhaseTwo.ManuscriptEarlyKoszulFreeResolution
import PhaseTwo.ManuscriptEarlyKoszulAugmentation

/-! # The Tor support bound from a filtered multisection ring -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {R : RingParts K A I} {H : ℤ → B → Prop}

variable [Fintype I] {n : ℕ} {a : D I}

/-- A sum of n elements of the indicated set, allowing repetitions. -/
def Sums (s : Set ℕ) (n : ℕ) (p : ℤ) : Prop :=
  ∃ u : Fin n → ℕ, (∀ i, u i ∈ s) ∧ ∑ i, (u i : ℤ) = p

theorem sums_of_size (w : D I →+ ℤ) (s : Set ℕ)
    (hw : ∀ i, ∃ k ∈ s, (k:ℤ) = w (atom i)) (ha : 0 ≤ a) (he : size a = n) :
    Sums s n (w a) := by
  induction n generalizing a with
  | zero =>
    rw [size_eq ha (by omega),map_zero]
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := decompose_degree ha (by rintro rfl;rw [map_zero] at he;omega)
    obtain ⟨k,hk,hk'⟩ := hw i
    obtain ⟨u,hu,hu'⟩ := ih (sub_nonneg.mpr hi) (by rw [map_sub,size_atom];omega)
    refine ⟨Fin.cons k u,?_,?_⟩
    · intro j
      cases j using Fin.cases
      · exact hk
      · exact hu _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hk',hu',map_sub]
    abel

theorem Filtered.support (Dg : Filtered R B H) (hs : ∀ n, Next R n)
    (ε : B →+* K) (hε : ∀ b, ε b = 0 ↔ Dg.grading.proj 0 b = 0)
    (bound : ℕ → ℤ → Prop) (h : ∀ a, 0 ≤ a → ∀ n : ℕ, size a = n → bound n (Dg.degree a)) :
    Nonempty (Resolution ε H) ∧
    ∀ P : Resolution ε H, ∀ n p, P.Supported n p → bound n p := by
  let Q := Dg.resolution hs ε hε
  refine ⟨⟨Q⟩,?_⟩
  intro P n p hp
  obtain ⟨i,hi⟩ := (Resolution.transport Dg.grading hε P Q hp).weight
  obtain ⟨a,ha,he,hd⟩ := Dg.resolution_weights hs ε hε n i
  rw [← hi,hd]
  exact h a ha n he

theorem Filtered.bound [Nontrivial B] (Dg : Filtered R B H) (hs : ∀ n, Next R n)
    (hc : CharTwo.Vertex.Free.Connected K H)
    (bound : ℕ → ℤ → Prop) (h : ∀ a, 0 ≤ a → ∀ n : ℕ, size a = n → bound n (Dg.degree a)) :
    TorBound K B H bound := by
  obtain ⟨ε,he⟩ := augmentation Dg.grading hc
  refine ⟨Dg.grading,ε,he,Dg.support hs ε.toRingHom ?_ _ h⟩
  intro b
  rw [← he]
  exact ⟨fun h => (congrArg (algebraMap K B) h).trans (map_zero _),
    fun h => (algebraMap K B).injective (h.trans (map_zero _).symm)⟩

end
end PhaseTwo.Manuscript.Koszul
