import CharTwo.VertexFRegular
import CharTwo.VertexSymmetry

/-!
# Generic cyclicity over a finite free domain extension

For any nonzero functional on a finite free domain over a domain,
the determinant of its multiplication pairing is nonzero. Multiplying
the whole dual module by this one determinant makes it cyclic inside
the original functional's span.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open Matrix
set_option autoImplicit false

variable {S R B : Type} [CommRing S] [CommRing R] [Algebra S R]
    [Fintype B] (E : Module.Basis B S R) {m : R →ₗ[S] S}

theorem functionals_eq {n : R →ₗ[S] S} {a b : R}
    (h : ∀ i, m (a * E i) = n (b * E i)) (x : R) : m (a*x) = n (b*x) := by
  rw [← E.sum_repr x,Finset.mul_sum,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,mul_smul_comm,map_smul,map_smul,h]

theorem functionals_zero {a : R} (h : ∀ i, m (a * E i) = 0) (x : R) : m (a*x) = 0 :=
  functionals_eq E (n := 0) (b := 0) h x

def adjMatrix (E : Module.Basis B S R) (m : R →ₗ[S] S) : Matrix B B S :=
  Matrix.of fun i j => m (E j * E i)

theorem adjMatrix_mul (m : R →ₗ[S] S) (p : B → S) (i : B) :
    (adjMatrix E m *ᵥ p) i = m ((∑ j, p j • E j) * E i) := by
  rw [Finset.sum_mul,map_sum]
  change ∑ j, m (E j * E i) * p j = _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,mul_comm]

variable [IsDomain S] [IsDomain R]

include E in
theorem norm {x : R} (hx : x ≠ 0) : ∃ a : S, a ≠ 0 ∧ x ∣ algebraMap S R a :=
  Normalize.norm_relation _ (RingHom.finite_algebraMap.mpr (Module.Finite.of_basis E)) hx

include E in
theorem detect (hm : ∃ z, m z ≠ 0) {a : R} (h : ∀ x, m (a*x) = 0) : a = 0 := by
  by_contra hn
  obtain ⟨z,hz⟩ := hm
  obtain ⟨s,hs,b,hb⟩ := norm E hn
  have he := h (b*z)
  rw [← mul_assoc,← hb,← Algebra.smul_def,map_smul,smul_eq_mul] at he
  exact mul_ne_zero hs hz he

theorem adjMatrix_det [DecidableEq B] (hm : ∃ z, m z ≠ 0) : (adjMatrix E m).det ≠ 0 := by
  intro he
  obtain ⟨p,hp,hv⟩ := exists_mulVec_eq_zero_iff.mpr he
  have hz : ∑ j, p j • E j = 0 := by
    apply detect E hm
    apply functionals_zero E
    intro i
    rw [← adjMatrix_mul,hv]
    rfl
  exact hp (funext (Fintype.linearIndependent_iff.mp E.linearIndependent p hz))

include E in
theorem dual_denominator (hm : ∃ z, m z ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ ∀ n : R →ₗ[S] S, ∃ a : R, ∀ x : R, n (b*x) = m (a*x) := by
  classical
  let A := adjMatrix E m
  refine ⟨algebraMap S R A.det,?_,fun n => ?_⟩
  · obtain ⟨z,hz⟩ := hm
    intro he
    have hh := congrArg (fun a => m (a*z)) he
    change m (algebraMap S R A.det * z) = m (0*z) at hh
    rw [← Algebra.smul_def,map_smul,smul_eq_mul,zero_mul,map_zero] at hh
    exact mul_ne_zero (adjMatrix_det E ⟨z,hz⟩) hz hh
  let v := fun i => n (E i)
  let p := A.adjugate *ᵥ v
  have he : A *ᵥ p = A.det • v := by
    rw [show p = _ from rfl,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  refine ⟨∑ j, p j • E j,functionals_eq E (fun i => ?_)⟩
  rw [← adjMatrix_mul,← Algebra.smul_def,map_smul]
  exact (congrFun he i).symm

end CharTwo.Vertex.FRegular
