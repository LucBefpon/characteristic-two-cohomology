import CharTwo.VertexRegularBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Recovering the free coordinates from the parameter quotient

For a nonnegatively graded algebra with a finite-dimensional quotient
by the parameters, it suffices to bound the last nonzero degree of that
quotient. The generators used below are lifts of a genuine vector space
basis, selected from the homogeneous elements.
-/

noncomputable section
namespace CharTwo.Vertex.Regular

set_option autoImplicit false

variable {σ K R : Type} [Field K] [CommRing R] [Fintype σ] {H : ℤ → R → Prop}
    {r : σ → R} {q : ℤ}

/-- An upper bound on the nonzero graded pieces modulo the given ideal. -/
def VanishAbove (I : Ideal R) (H : ℤ → R → Prop) (n : ℕ) : Prop :=
  ∀ {q : ℤ} {x : R}, (n : ℤ) < q → H q x → x ∈ I

/-- The last possible degree allowed by the Čech argument for quadratic
parameters is their number. -/
abbrev TopBound (r : σ → R) (H : ℤ → R → Prop) : Prop :=
  VanishAbove (generated r Finset.univ) H (Fintype.card σ)

variable [Algebra K R] (G : Grading (algebraMap K R) H)

def homogeneousSet (I : Ideal R) (H : ℤ → R → Prop) (n : ℕ) : Set (R ⧸ I) :=
  {y | ∃ x : R, ∃ m : ℕ, m ≤ n ∧ H m x ∧ Ideal.Quotient.mk I x = y}

include G in
theorem span_homogeneousSet {I : Ideal R} {n : ℕ} (ht : VanishAbove I H n) :
    Submodule.span K (homogeneousSet I H n) = ⊤ := by
  classical
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨T,hT⟩ := G.decompose x
  rw [← hT,map_sum]
  apply Submodule.sum_mem
  intro p _
  have hp := G.homogeneous p x
  by_cases hneg : p < 0
  · rw [G.positive hneg hp,map_zero]
    exact Submodule.zero_mem _
  by_cases hhi : (n : ℤ) < p
  · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (ht hhi hp)]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨G.proj p x,p.toNat,by omega,by
    rwa [Int.toNat_of_nonneg (by omega)],rfl⟩

include G in
theorem bounded_residue [Module.Finite K (R ⧸ generated r Finset.univ)] {n : ℕ}
    (ht : VanishAbove (generated r Finset.univ) H n) :
    ∃ (B : Type) (_ : Fintype B) (g : B → R) (w : B → ℕ), (∀ b, w b ≤ n) ∧
      (∀ b, H (w b) (g b)) ∧ Independent (algebraMap K R) r g ∧
      ∀ x, ∃ c : B → K, x - (∑ b, algebraMap K R (c b) * g b) ∈ generated r Finset.univ := by
  classical
  let I := generated r Finset.univ
  obtain ⟨B,hB,hs,hl⟩ := exists_linearIndependent K (homogeneousSet I H n)
  let : Finite ↥B := hl.finite
  let := Fintype.ofFinite ↥B
  rw [span_homogeneousSet G ht] at hs
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun b : B => hB b.property
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice hg
  have he (c : ↥B → K) :
      Ideal.Quotient.mk I (∑ b, algebraMap K R (c b) * g b) =
        ∑ b, c b • (b.val : R ⧸ I) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul,Ideal.Quotient.mk_algebraMap,(hw b).2.2,Algebra.smul_def]
  refine ⟨↥B,inferInstance,g,w,fun b => (hw b).1,fun b => (hw b).2.1,?_,?_⟩
  · intro c hc
    exact Fintype.linearIndependent_iff.mp hl c
      ((he c).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hc))
  intro x
  have hx : Ideal.Quotient.mk I x ∈ Submodule.span K (Set.range (Subtype.val : ↥B → R ⧸ I)) := by
    rw [Subtype.range_coe,hs]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  refine ⟨c,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,he c,hc,sub_self]

include G in
theorem residue_basis [Module.Finite K (R ⧸ generated r Finset.univ)] (ht : TopBound r H) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (ResidueBasis (algebraMap K R) r H B) := by
  obtain ⟨B,hB,g,w,hw,hg,hi,hs⟩ := bounded_residue G ht
  exact ⟨B,hB,⟨g,w,hw,hg,hi,hs⟩⟩

end CharTwo.Vertex.Regular
