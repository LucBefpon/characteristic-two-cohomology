import PhaseTwo.ManuscriptPicardJacobian

/-! # Linear correction of a lift across a square-zero extension -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}
namespace Depth

open Local.Thickening

variable {r : ℕ} {f : R →ₐ[K] T}

theorem solve (M : Matrix (Fin r) (Fin r) R) (hu : IsUnit M.det)
    (b : Fin r → R) (hb : ∀ i, f (b i) = 0) :
    ∃ c : Fin r → R, (∀ j, f (c j) = 0) ∧ ∀ i, ∑ j, M i j * c j = b i := by
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  let c := a • M.adjugate.mulVec b
  have he : M.mulVec c = b := by
    rw [show c = _ from rfl,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
      Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,mul_comm,ha,one_smul]
  refine ⟨c,?_,congrFun he⟩
  intro j
  change f (a * ∑ i, M.adjugate j i * b i) = 0
  simp [map_sum,hb]

theorem correct (h : Small f) (g : A →ₐ[K] R)
    (D : Fin r → Derivation K A A) (c : Fin r → R) (hc : ∀ j, f (c j) = 0) :
    ∃ z : A →ₐ[K] R, f.comp z = f.comp g ∧ ∀ a, z a = g a - ∑ j, g (D j a) * c j := by
  let δ (a : A) := ∑ j, g (D j a) * c j
  have hz (a : A) : f (δ a) = 0 := by simp [δ,map_sum,hc]
  have hl (a b : A) : δ (a*b) = g a * δ b + g b * δ a := by
    simp only [δ,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    ring
  let z : A →ₐ[K] R :=
    { toFun := fun a => g a - δ a
      map_zero' := by simp [δ]
      map_one' := by simp [δ]
      map_add' := by
        intro a b
        simp only [map_add,δ,add_mul,Finset.sum_add_distrib]
        abel
      map_mul' := by
        intro a b
        rw [map_mul,hl]
        linear_combination -h _ _ (hz a) (hz b)
      commutes' := by
        intro k
        simp [δ] }
  refine ⟨z,AlgHom.ext fun a => ?_,fun _ => rfl⟩
  change f (g a - δ a) = _
  rw [map_sub,hz,sub_zero]
  rfl

theorem solve_jacobian (h : Small f) (g : A →ₐ[K] R)
    (χ : Fin r → A) (D : Fin r → Derivation K A A)
    (hu : IsUnit (g (Jacobian χ D).det)) (hb : ∀ i, f (g (χ i)) = 0) :
    ∃ z : A →ₐ[K] R, f.comp z = f.comp g ∧ Ideal.span (Set.range χ) ≤ RingHom.ker z := by
  rw [AlgHom.map_det] at hu
  obtain ⟨c,hc,he⟩ := solve (g.mapMatrix (Jacobian χ D)) hu (fun i => g (χ i)) hb
  obtain ⟨z,hz,hv⟩ := correct h g D c hc
  refine ⟨z,hz,Ideal.span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,hv,sub_eq_zero]
  exact (he i).symm

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
