import PhaseTwo.ManuscriptEarlyLocalEval
import PhaseTwo.MultiplicityLocalProduct

/-! # The marked origins on all three models -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Stabilization
open CharTwo.Local.Pairs MvPolynomial
variable {J : Type} [CharP K 2] (D : Differential K (Q J K)) (n : ℕ)
local notation "I" => Fin n
local notation "S" => Q (Slots I J) K
local notation "T" => total I D

def O (K J : Type) [Field K] : Q J K →ₐ[K] K := aeval 0

omit [CharP K 2] in
theorem O_X (j : J) : O K J (X j) = 0 := aeval_X _ _

omit [CharP K 2] in
theorem origin_axis (π : Q J K →ₐ[K] A) (x : A →ₐ[K] K) (h : x.comp π = O K J) :
    (origin x n).comp (axis I π) = O K (Slots I J) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [AlgHom.comp_apply,O_X]
  rcases s with i|j|i
  · rw [axis_u,origin_X]
  · change origin x n (axis I π (X (z j))) = _
    rw [← rename_X z,axis_z,origin_C,← AlgHom.comp_apply,h,O_X]
  · rw [axis_v,map_zero]

variable (h : ∀ a, O K J (D.d a) = 0)

include h in
theorem O_d (f : S) : O K (Slots I J) ((T).d f) = 0 := by
  rw [← origin_axis n (proj D) (zeroAt D _ h) rfl,AlgHom.comp_apply,
    axis_d D _ (proj_d D),map_zero]

theorem origin_zero :
    (origin (zeroAt D (O K J) h) n).comp (zeroModel D).toAlgHom =
      zeroAt (T) _ (O_d D n h) := by
  apply AlgHom.ext
  intro a
  obtain ⟨f,rfl⟩ := proj_surj (T) a
  exact DFunLike.congr_fun (origin_axis n (proj D) (zeroAt D _ h) rfl) f

theorem origin_cone :
    (origin (coneAt D (O K J) h) n).comp (coneModel D).toAlgHom =
      coneAt (T) _ (O_d D n h) := by
  apply AlgHom.ext
  intro a
  obtain ⟨f,rfl⟩ := (T).restrict_surjective a
  exact DFunLike.congr_fun (origin_axis n D.restrict (coneAt D _ h) rfl) f

omit [CharP K 2] in
theorem origin_double (π : A →ₐ[K] B) (x : B →ₐ[K] K) (f : MvPolynomial I A) :
    origin x n (double I B (mapAlgHom π f)) = origin (x.comp π) n f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [mapAlgHom_apply,map_C,double_C,origin_C,origin_C]; rfl
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,ha,mapAlgHom_apply π (X i),map_X,double_X,map_pow,
      origin_X,zero_pow (by decide : 2 ≠ 0),mul_zero,map_mul,origin_X,mul_zero]

omit [CharP K 2] in
theorem point_eval (x : D.H) : D.descend _ h x = coneAt D _ h (D.eval x) := by
  obtain ⟨z,rfl⟩ := D.cls_surjective x
  rfl

theorem origin_homology_apply (f : MvPolynomial I D.H) :
    (T).descend _ (O_d D n h) (homology D f) =
      origin (K := K) (R := D.H) (D.descend (O K J) h) n f := by
  have hc : (coneAt D _ h).comp D.eval = D.descend _ h :=
    AlgHom.ext fun a => (point_eval D h a).symm
  have h₀ := origin_double (K := K) (A := D.H) (B := D.Cone) n D.eval (coneAt D _ h) f
  have h₁ := congrArg (fun y : D.H →ₐ[K] K => origin (K := K) (R := D.H) y n f) hc
  have h₂ := h₀.trans h₁
  exact (point_eval (T) (O_d D n h) (homology D f)).trans
    ((DFunLike.congr_fun (origin_cone D n h).symm _).trans
      ((congrArg (origin (coneAt D _ h) n) (evaluation D f)).trans
        h₂))

theorem origin_homology :
    ((T).descend _ (O_d D n h)).comp (homology D).toAlgHom =
      origin (K := K) (R := D.H) (D.descend (O K J) h) n :=
  AlgHom.ext (origin_homology_apply D n h)

end Stabilization

end
end PhaseTwo.Manuscript.Local
