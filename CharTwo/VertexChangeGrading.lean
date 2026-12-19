import CharTwo.VertexPowerTrace
import CharTwo.VertexCupPresentation

/-!
# Graded multiplication pairings under a change of positive grading

One homogeneous symmetric polynomial basis in the first grading
suffices for every parameter system in the second grading, provided
the old parameters have no constant component in the new grading.
The new top degree need not equal the old one.
-/

noncomputable section
namespace CharTwo.Vertex

open Free Regular
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {H H' : ℤ → R → Prop}

def Regular.Grading.indexed (G : Grading (algebraMap K R) H) : IndexedAlgebra K R ℤ where
  space := G.part
  one := by
    change H 0 1
    simpa only [map_one] using G.scalar 1
  mul := G.multiply

namespace Free

/-- The regularity and pairing part of the parameter condition,
without the bound used in the two-column argument. -/
def ResiduePairing (K : Type) [Field K] [Algebra K R] (H : ℤ → R → Prop) : Prop :=
  ∀ (d : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] (r : σ → R),
    System K H d r → Chain r ∅ ∧ ∃ n : ℕ, PairingAt K r H n

variable {σ B : Type} [Fintype σ] [Fintype B] {d : ℕ} {w : B → ℕ}
    {r : σ → R} {g : B → R} (G : Grading (algebraMap K R) H)
    (L : Grading (algebraMap K R) H')

omit [Fintype B] in
include L in
theorem powers_in_parameter_ideal {ι : Type} [Fintype ι] {s : ι → R} {e : ℕ}
    (hs : System K H' e s) (ha : ∀ i, L.proj 0 (r i) = 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, r i^m ∈ generated s Finset.univ := by
  classical
  let := hs.finite_residue
  have hh (i) : r i ∈ (generated s Finset.univ).radical := by
    obtain ⟨T,hT⟩ := L.decompose (r i)
    rw [← hT]
    apply Ideal.sum_mem
    intro q _
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · rw [L.positive hq (L.homogeneous _ _)]
      exact Ideal.zero_mem _
    · rw [ha]
      exact Ideal.zero_mem _
    exact L.positive_radical hs.degree (L.homogeneous _ _) hq
  choose m hm using fun i => (show ∃ n : ℕ, r i ^ n ∈ generated s Finset.univ from hh i)
  let M := Finset.univ.sup m + 1
  refine ⟨M,Nat.succ_pos _,fun i => ?_⟩
  have hle : m i ≤ M := (Finset.le_sup (f := m) (Finset.mem_univ i)).trans (Nat.le_succ _)
  rw [← Nat.sub_add_cancel hle,pow_add]
  exact Ideal.mul_mem_left _ _ (hm i)

variable [IsDomain R] [IsAlgClosed K] [CharP K 2]

include G L in
theorem Presentation.change_grading (P : Presentation K H d w r g) (hw : Symmetric w)
    (hc : Connected K H') (ha : ∀ i, L.proj 0 (r i) = 0) : ResiduePairing K H' := by
  intro e ι hι hdec s hs
  obtain ⟨b,τ,ht⟩ := hw
  obtain ⟨m,hm,hr⟩ := powers_in_parameter_ideal L hs ha
  have hdim := (P.dimension b).symm.trans hs.dimension
  rw [Nat.card_eq_fintype_card] at hdim
  have he : Fintype.card σ = Fintype.card ι := by exact_mod_cast hdim
  exact Duality.regular_trace (U := G.indexed) P G ht hm hr he L hs hc

include G L in
theorem RegularPairing.change_grading [Algebra.FiniteType K R] (hc : Connected K H)
    (hl : Connected K H') (ha : ∀ (q : ℤ) (x : R), 0 < q → H q x → L.proj 0 x = 0)
    (hp : RegularPairing K H) : ResiduePairing K H' := by
  obtain ⟨d,σ,B,hσ,hB,w,r,g,P,hw⟩ := symmetric_presentation G hc hp
  exact P.change_grading G L hw hl (fun i => ha _ _ (by exact_mod_cast P.pos) (P.parameter i))

end Free
end CharTwo.Vertex
