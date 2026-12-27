import SpinCliffordEven
import SpinSplitAmbient

/-!
# Norm-one implementers of a vector action

These are independent of the parity condition. The same equations apply to
products of any number of anisotropic vectors.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

def Acts (P : Mat n R) (g : End n alt R) : Prop :=
  ∀ x, P * phi x = phi (g.mulVec x) * P

structure Realizes (P : Mat n R) (g : End n alt R) : Prop where
  left : rev P * P = 1
  right : P * rev P = 1
  acts : Acts P g

variable {P Q : Mat n R} {g k : End n alt R}

theorem vector_sum (x : Space n alt R) :
    x = ∑ i : Index n alt, x i • (Pi.single i 1 : Space n alt R) := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

theorem acts_basis
    (h : ∀ i : Index n alt, P * phi (Pi.single i 1 : Space n alt R) = phi (g.col i) * P) :
    Acts P g := by
  intro x
  rw [vector_sum x,← Matrix.mulVecLin_apply,map_sum]
  simp only [map_sum,map_smul,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Finset.mul_sum,
    Finset.sum_mul,mul_smul_comm,smul_mul_assoc,h]

theorem Acts.map (h : Acts P g) (u : R →+* S) : Acts (P.map u) (g.map u) := by
  apply acts_basis
  intro i
  have he : u ∘ (Pi.single i 1 : Space n alt R) = (Pi.single i 1 : Space n alt S) := by
    funext j
    by_cases e : j = i
    · rw [e,Function.comp_apply,Pi.single_eq_same,Pi.single_eq_same,map_one]
    rw [Function.comp_apply,Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,map_zero]
  have ht := congrArg u.mapMatrix (h (Pi.single i 1))
  rw [Matrix.mulVec_single_one,map_mul,map_mul] at ht
  simp only [RingHom.mapMatrix_apply,phi_map,he] at ht
  exact ht

theorem Acts.mul (a : Acts P g) (b : Acts Q k) : Acts (P*Q) (g*k) := by
  intro x
  rw [mul_assoc,b x,← mul_assoc,a _,mul_assoc,Matrix.mulVec_mulVec]

theorem Acts.scalar {u : R} (a : Acts P g) : Acts (u • P) g := by
  intro x
  rw [smul_mul_assoc,mul_smul_comm,a x]

theorem Acts.commutes (a : Acts P (1 : End n alt R)) (i : Fin n) (b : Bool) :
    Commute P (gamma R i b) := by
  have he := a (slot R alt i b)
  rw [Matrix.one_mulVec,phi_slot] at he
  exact he

namespace Realizes

theorem one : Realizes (1 : Mat n R) (1 : End n alt R) :=
  ⟨by rw [rev_one,one_mul],by rw [rev_one,one_mul],fun _ => by rw [one_mul,mul_one,Matrix.one_mulVec]⟩

theorem mul (a : Realizes P g) (b : Realizes Q k) : Realizes (P*Q) (g*k) := by
  refine ⟨?_,?_,a.acts.mul b.acts⟩
  · rw [rev_mul,mul_assoc,← mul_assoc (rev P),a.left,one_mul,b.left]
  rw [rev_mul,mul_assoc,← mul_assoc Q,b.right,one_mul,a.right]

theorem map (a : Realizes P g) (u : R →+* S) : Realizes (P.map u) (g.map u) := by
  refine ⟨?_,?_,a.acts.map u⟩
  · exact (map_mul u.mapMatrix _ _).symm.trans ((congrArg u.mapMatrix a.left).trans (map_one _))
  exact (map_mul u.mapMatrix _ _).symm.trans ((congrArg u.mapMatrix a.right).trans (map_one _))

theorem conjugate (a : Realizes P g) (x : Space n alt R) :
    P * phi x * rev P = phi (g.mulVec x) := by rw [a.acts x,mul_assoc,a.right,mul_one]

theorem inverse (a : Realizes P g) (hg : SO.Orthogonal g) : Realizes (rev P) g⁻¹ := by
  refine ⟨by rw [rev_rev,a.right],by rw [rev_rev,a.left],?_⟩
  intro x
  have he := a.acts (g⁻¹.mulVec x)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.2),
    Matrix.one_mulVec] at he
  have h := congrArg (fun M => rev P * M * rev P) he
  rw [← mul_assoc,a.left,one_mul,mul_assoc (rev P) (phi x * P),mul_assoc (phi x),a.right,mul_one] at h
  exact h.symm

theorem kernel (a : Realizes P (1 : End n alt R)) : ∃ r : R, r^2 = 1 ∧ P = r • (1 : Mat n R) := by
  obtain ⟨r,rfl,_⟩ := centralizer P a.acts.commutes
  refine ⟨r,?_,rfl⟩
  have he := a.left
  rw [map_smul,rev_one,smul_mul_assoc,one_mul,smul_smul,← sq] at he
  exact scalar_injective n R (he.trans (one_smul R _).symm)

theorem orthogonal [CharP R 2] (a : Realizes P g) : SO.Orthogonal g := by
  apply (equations_of_preserves _).orthogonal
  constructor
  · intro i t
    have he : g.mulVec (Z R n t) = Z R n t := by
      apply phi_injective
      rw [← a.conjugate,phi_Z,mul_one,a.right]
    unfold Z at he
    rw [Matrix.mulVec_single_one] at he
    exact (congrFun he i).trans (by simp [Pi.single_apply,Matrix.one_apply])
  intro x
  apply scalar_injective n R
  change form _ • (1 : Mat n R) = form x • (1 : Mat n R)
  rw [← phi_square,← a.conjugate,mul_assoc,← mul_assoc (rev P),← mul_assoc (rev P),
    a.left,one_mul,← mul_assoc,mul_assoc P (phi x) (phi x),phi_square,
    mul_smul_comm,mul_one,smul_mul_assoc,a.right]

theorem unique_action [CharP R 2] (a : Realizes P g) (b : Realizes P k) : g = k := by
  apply Matrix.mulVec_injective
  funext x
  apply phi_injective
  rw [← a.conjugate,← b.conjugate]

theorem difference (a : Realizes P g) (b : Realizes Q g) (hg : SO.Orthogonal g) :
    ∃ r : R, r^2 = 1 ∧ Q = r • P := by
  have he := (a.inverse hg).mul b
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.2)] at he
  obtain ⟨r,hr,hu⟩ := he.kernel
  have ht := congrArg (P * ·) hu
  rw [← mul_assoc,a.right,one_mul,mul_smul_comm,mul_one] at ht
  exact ⟨r,hr,ht⟩

theorem unique {K : Type} [Field K] [CharP K 2] {P Q : Mat n K} {g : End n alt K}
    (a : Realizes P g) (b : Realizes Q g) : P = Q := by
  obtain ⟨r,hr,rfl⟩ := a.difference b a.orthogonal
  have e : r = 1 := frobenius_inj K 2 (hr.trans (one_pow _).symm)
  rw [e,one_smul]

end Realizes

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
