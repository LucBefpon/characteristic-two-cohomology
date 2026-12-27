import CharTwo.LocalSecond

/-! # Adding the contractible pairs in Proposition 4.3 -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Stabilization
open CharTwo.Local.Pairs MvPolynomial
variable {I J : Type} [CharP K 2] (D : Differential K (Q J K))

local notation "R" => Q (Slots I J) K
local notation "E" => Polynomial.extension I D

def deriv (I : Type) (D : Differential K (Q J K)) :
    Derivation K (Q (Slots I J) K) (Q (Slots I J) K) :=
  mkDerivation K (Sum.elim (fun i => X (v i))
    (Sum.elim (fun j => rename z (D.d (X j))) (fun _ => 0)))

omit [CharP K 2] in
theorem du (i : I) : deriv I D (X (u i)) = X (v i) := mkDerivation_X K _ _

omit [CharP K 2] in
theorem dz (j : J) : deriv I D (X (z j)) = rename z (D.d (X j)) := mkDerivation_X K _ _

omit [CharP K 2] in
theorem dv (i : I) : deriv I D (X (v i)) = 0 := mkDerivation_X K _ _

omit [CharP K 2] in
theorem dz_poly (a : Q J K) : deriv I D (rename z a) = rename z (D.d a) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [rename_C,C_eq_algebraMap,Derivation.map_algebraMap,C_eq_algebraMap,
      Derivation.map_algebraMap,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a j ha =>
    rw [map_mul,rename_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dz,ha,
      D.product,map_add,map_mul,map_mul,rename_X]

theorem deriv_sq (p : R) : deriv I D (deriv I D p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [C_eq_algebraMap,Derivation.map_algebraMap,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha =>
    have h : deriv I D (deriv I D (X i)) = 0 := by
      rcases i with i|j|i
      · rw [du,dv]
      · rw [dz,dz_poly,D.sq,map_zero]
      · rw [dv,map_zero]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,h,ha,mul_zero,zero_add]
    rw [mul_comm,CharTwo.twice K]

def total (I : Type) (D : Differential K (Q J K)) : Differential K (Q (Slots I J) K) :=
  ⟨deriv I D,deriv_sq D⟩

local notation "T" => total I D

theorem embed_chain (p : Rep I J K) : (T).d (embed p) = embed ((E).d p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [embed_C,Polynomial.extension_C,embed_C]; exact dz_poly _ _
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a i ha =>
    rw [map_mul,embed_X,Differential.product,ha,Differential.sq_cycle,mul_zero,zero_add,
      Differential.product,Polynomial.extension_X,mul_zero,zero_add,map_mul,embed_X]

theorem restrict_chain (p : R) : (E).d (restrict p) = restrict ((T).d p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [C_eq_algebraMap,AlgHom.commutes,Derivation.map_algebraMap,
      Derivation.map_algebraMap,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a i ha =>
    have h : (E).d (restrict (X i)) = restrict ((T).d (X i)) := by
      change _ = restrict (deriv I D (X i))
      rcases i with i|j|i
      · rw [du,restrict_u,restrict_v,Polynomial.extension_X]
      · rw [dz,restrict_z,Polynomial.extension_C,restrict_rename]
      · rw [dv,restrict_v,map_zero,map_zero]
    rw [map_mul,Differential.product,ha,h,Differential.product,map_add,map_mul,map_mul]

end Stabilization

end
end PhaseTwo.Manuscript.Local
