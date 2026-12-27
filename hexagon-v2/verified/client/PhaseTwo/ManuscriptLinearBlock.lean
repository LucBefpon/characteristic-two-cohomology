import PhaseTwo.ManuscriptLatePfScalars
import PhaseTwo.ManuscriptLatePfImprove
import PhaseTwo.ManuscriptLateMinorDeterminant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Section 12, the general linear block in the alternating matrix -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}

abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Sets (n : ℕ) := Finset (Fin n)
abbrev Mat (n : ℕ) (R : Type) := Matrix (Letter n) (Letter n) R
abbrev Poly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n × Fin n) K

theorem einj : Function.Injective (e (n := n)) := Function.LeftInverse.injective idx_e
theorem finj : Function.Injective (f (n := n)) := Function.LeftInverse.injective idx_f

@[simp] theorem ef (i j : Fin n) : e i ≠ f j := e_ne_f _ _
@[simp] theorem fe (i j : Fin n) : f i ≠ e j := (e_ne_f _ _).symm

def rect (X : Sq n R) : Mat n R := Matrix.of fun i j =>
  if i = e (idx i) ∧ j = f (idx j) then X (idx i) (idx j) else 0

def polar (X : Sq n R) : Mat n R := rect X + (rect X).transpose

variable (X : Sq n R)

@[simp] theorem re (i j : Fin n) : rect X (e i) (f j) = X i j := by
  simp [rect,idx_e,idx_f]
@[simp] theorem rz (j : Letter n) (i : Fin n) : rect X (f i) j = 0 := by
  simp [rect,idx_f]
@[simp] theorem zr (i : Letter n) (j : Fin n) : rect X i (e j) = 0 := by
  simp [rect,idx_e]

@[simp] theorem pe (i j : Fin n) : polar X (e i) (f j) = X i j := by simp [polar]
@[simp] theorem pf (i j : Fin n) : polar X (f i) (e j) = X j i := by simp [polar]
@[simp] theorem pee (i j : Fin n) : polar X (e i) (e j) = 0 := by simp [polar]
@[simp] theorem pff (i j : Fin n) : polar X (f i) (f j) = 0 := by simp [polar]

theorem alternating : Pf.Alternating (polar X) := by
  constructor
  · intro i j
    simp only [polar,Matrix.add_apply,Matrix.transpose_apply,add_comm]
  intro i
  rcases letter i with h|h <;> rw [h] <;> simp

theorem equation (hx : X * X = 0) : polar X * sympJ R n * polar X = 0 := by
  ext a b
  rw [Pf.mul_matrix,Matrix.zero_apply]
  have h (i j : Fin n) : ∑ k, X i k * X k j = 0 := by rw [← Matrix.mul_apply,hx,Matrix.zero_apply]
  rcases letter a with ha|ha <;> rcases letter b with hb|hb <;> rw [ha,hb] <;> simp [h]
  simp_rw [mul_comm (X _ (idx a))]
  exact h _ _

theorem disj (I J : Sets n) : Disjoint (I.image e) (J.image f) := by
  apply disjoint_left.mpr
  rintro _ h1 h2
  obtain ⟨i,_,rfl⟩ := mem_image.mp h1
  obtain ⟨j,_,he⟩ := mem_image.mp h2
  exact fe j i he

theorem join (L : Col n) : ∃ I J : Sets n, I.image e ∪ J.image f = L := by
  refine ⟨univ.filter fun i => e i ∈ L,univ.filter fun j => f j ∈ L,?_⟩
  ext a
  rw [mem_union]
  constructor
  · rintro (h|h) <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp h <;> exact (mem_filter.mp hi).2
  intro ha
  rcases letter a with h|h
  · exact Or.inl (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h ▸ ha⟩,h.symm⟩)
  exact Or.inr (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h ▸ ha⟩,h.symm⟩)

end
end PhaseTwo.ManuscriptLate.LinearCone
