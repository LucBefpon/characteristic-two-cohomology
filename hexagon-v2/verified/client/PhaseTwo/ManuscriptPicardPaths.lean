import PhaseTwo.ManuscriptPicardLift
import CharTwo.VertexMatrixConeEntries
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Polynomial paths and the determinant test for fundamental characters

On the geometric simply connected group any product of root elements
is the endpoint of a polynomial path from one. Consequently all units
are constant. The determinant test below is applied on each central
weight space without any assumption of complete reducibility.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

def Paths (H : AffineGroup K B) : Prop :=
  ∀ x : H.Point K, ∃ y : H.Point K[X],
    Point.extend (Polynomial.aeval (0:K)) y = 1 ∧
    Point.extend (Polynomial.aeval (1:K)) y = x

theorem Paths.of_generators (s : Set (H.Point K)) (he : Subgroup.closure s = ⊤)
    (h : ∀ x ∈ s, ∃ y : H.Point K[X],
      Point.extend (Polynomial.aeval (0:K)) y = 1 ∧
      Point.extend (Polynomial.aeval (1:K)) y = x) : Paths H := by
  intro x
  have hx : x ∈ Subgroup.closure s := by rw [he]; trivial
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact ⟨1,map_one _,map_one _⟩
  | inv x _ ih =>
    obtain ⟨y,hy,rfl⟩ := ih
    exact ⟨y⁻¹,by rw [map_inv,hy,inv_one],map_inv _ _⟩
  | mul x x' _ _ ih ih' =>
    obtain ⟨y,hy,rfl⟩ := ih
    obtain ⟨z,hz,rfl⟩ := ih'
    exact ⟨y*z,by rw [map_mul,hy,hz,one_mul],map_mul _ _ _⟩

theorem Paths.constant (h : Paths H) (hd : H.separating) {a : B} (ha : IsUnit a) :
    a = algebraMap K B (H.ε a) := by
  apply hd
  intro g
  obtain ⟨y,hy₀,hy₁⟩ := h g
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp (ha.map y.eval)
  have he := congrArg (fun z : H.Point K => z.eval a) hy₀
  rw [Point.extend_eval,← hc,Polynomial.aeval_C,Point.one_eval,Algebra.algebraMap_self_apply] at he
  rw [g.eval.commutes,Algebra.algebraMap_self_apply,← hy₁,Point.extend_eval,← hc,
    Polynomial.aeval_C,he,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply]

namespace Block

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def compressed (P M : Matrix ι ι T) := (1-P)+P*M

theorem compressed_one (P : Matrix ι ι T) : compressed P 1 = 1 := by
  rw [compressed,mul_one,sub_add_cancel]

theorem compressed_mul {P M : Matrix ι ι T} (h : P*P = P) (hc : M*P = P*M)
    (Y : Matrix ι ι T) : compressed P (M*Y) = compressed P M * compressed P Y := by
  have hp : P*M*P = P*M := by rw [mul_assoc,hc,← mul_assoc,h]
  unfold compressed
  rw [add_mul,mul_add,mul_add,sub_mul,one_mul,mul_sub,mul_one,h,sub_self,sub_zero,
    sub_mul,one_mul,← mul_assoc P P Y,h,sub_self,add_zero,mul_sub,mul_one,hp,sub_self,zero_add,
    ← mul_assoc (P*M) P Y,hp,mul_assoc]

theorem compressed_map (f : T →+* R) (P M : Matrix ι ι T) :
    f.mapMatrix (compressed P M) = compressed (f.mapMatrix P) (f.mapMatrix M) := by
  rw [compressed,compressed,map_add,map_sub,map_one,map_mul]

theorem trace_zero {r : T} (hn : IsNilpotent r) (hr : r ≠ 0)
    (P : Matrix ι ι K)
    (he : (1 + r • P.map (algebraMap K T)).det = 1) : P.trace = 0 := by
  let Q := P.map (algebraMap K T)
  let a := (Matrix.det (1 + (X : T[X]) • Q.map Polynomial.C)).divX.divX.eval r
  have h : (Q.trace + a*r)*r = 0 := by
    change (1 + r • Q).det = 1 at he
    rw [Matrix.det_one_add_smul] at he
    change 1 + Q.trace * r + a * r^2 = 1 at he
    rw [add_assoc,add_eq_left] at he
    rwa [add_mul,mul_assoc,← sq]
  by_contra hne
  have hu : IsUnit Q.trace := by
    have eq : Q.trace = algebraMap K T P.trace := by
      simp only [Q,Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]
    rw [eq]
    exact (isUnit_iff_ne_zero.mpr hne).map _
  have hv : IsUnit (Q.trace + a*r) := by
    exact ((Commute.all a r).isNilpotent_mul_left hn).isUnit_add_left_of_commute hu (Commute.all _ _)
  exact hr (hv.mul_right_inj.mp (h.trans (mul_zero _).symm))

end Block
end PhaseTwo.ManuscriptPicard.Unipotent
