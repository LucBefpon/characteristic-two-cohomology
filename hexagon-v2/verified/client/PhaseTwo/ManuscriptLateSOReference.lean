import PhaseTwo.ManuscriptLateSOAction

/-! # Corollary 12.4, a reference operator of rank bound r -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select)
variable [CharP K 2] {A : Small n K} {s b : Fin n → K}

def mask (n r : ℕ) (K : Type) [Field K] : Small n K :=
  Matrix.diagonal (Sp.units r) * Pf.alternatingForm n K * Matrix.diagonal (Sp.units r)

def flagVec (alt : Bool) (n r : ℕ) (K : Type) [Field K] : Fin n → K :=
  if alt then 0 else Sp.units r

def anis (alt : Bool) (n : ℕ) (K : Type) [Field K] : Fin n → K :=
  fun i => if alt = true ∧ i.val = 0 then 1 else 0

def probe (alt : Bool) (n r : ℕ) (K : Type) [Field K] : Fin n → K :=
  flagVec alt n r K + (mask n r K).mulVec (anis alt n K)

omit [CharP K 2] in
theorem anis_false (h : alt = false) : anis alt n K = 0 := by
  ext i
  simp [anis,h]

omit [CharP K 2] in
theorem flag_true (h : alt = true) : flagVec alt n r K = 0 := by rw [flagVec,ite_eq_left h]

theorem mask_apply (n r : ℕ) (K : Type) [Field K] [CharP K 2] (i j : Fin n) :
    mask n r K i j = if i.val < r ∧ j.val < r ∧ i ≠ j then 1 else 0 := by
  rw [mask,Matrix.mul_diagonal,Matrix.diagonal_mul,Pf.alternatingForm,Matrix.add_apply,
    Matrix.vecMulVec_apply,Matrix.one_apply,Pi.one_apply,Pi.one_apply,Sp.units,Sp.units]
  split_ifs <;> simp [CharTwo.add_self_eq_zero] <;> grind

theorem mask_alt (n r : ℕ) (K : Type) [Field K] [CharP K 2] : Alternating (mask n r K) := by
  constructor
  · intro i j
    rw [mask_apply,mask_apply]
    split_ifs <;> grind
  intro i
  simp [mask_apply]

theorem probe_nonzero (K : Type) [Field K] [CharP K 2] (hr : 1 ≤ r) (hn : r ≤ n)
    (he : alt = true → Even r) : ∃ j, probe alt n r K j = 1 := by
  cases alt
  · refine ⟨⟨0,by omega⟩,?_⟩
    rw [probe,anis_false rfl,Matrix.mulVec_zero,add_zero,flagVec]
    exact ite_eq_left (show 0 < r by omega)
  obtain ⟨m,hm⟩ := he rfl
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hx : anis true n K = Pi.single i 1 := by
    ext k
    simp [anis,Pi.single_apply,i,Fin.ext_iff]
  refine ⟨j,?_⟩
  rw [probe,flag_true rfl,zero_add,hx,Matrix.mulVec_single_one,Matrix.col_apply,mask_apply]
  exact ite_eq_left (by simp only [i,j,ne_eq,Fin.ext_iff]; omega)

def reference (alt : Bool) (n r : ℕ) (K : Type) [Field K] : End n alt K :=
  let Y := baseFrame (anis alt n K)
  operator alt (tensor Y (mask n r K)) (Y.mulVec (flagVec alt n r K))

theorem tensor_mask (Y : Rect n K) (r : ℕ) :
    pointP (gram Y (Sp.units r)) = tensor (Y.map (frobenius K 2)) (mask n r K) := by
  rw [Pf.gram_point,Pf.weightedSquare,tensor,mask,Matrix.transpose_mul,Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc]

theorem vec_mask (Y : Rect n K) (r : ℕ) (alt : Bool) :
    Pf.pointV (gram Y (Sp.units r)) alt =
      (Y.map (frobenius K 2)).mulVec (flagVec alt n r K) := by
  cases alt
  · change (gram Y (Sp.units r)).diag = _
    rw [Pf.gram_diag,Pf.weightedSquare,← Matrix.mulVec_mulVec]
    have hh : (Matrix.diagonal (Sp.units (n := n) (R := K) r)).mulVec 1 = Sp.units r := by
      ext i
      simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
    rw [hh]
    rfl
  rw [flag_true rfl,Matrix.mulVec_zero]
  rfl

theorem base_frob (alt : Bool) (n : ℕ) (K : Type) [Field K] [CharP K 2] :
    (baseFrame (anis alt n K)).map (frobenius K 2) = baseFrame (anis alt n K) := by
  have h : (Matrix.diagonal (fun i => anis alt n K i ^ 2)).map (frobenius K 2) =
      Matrix.diagonal (fun i => anis alt n K i ^ 2) := by
    ext i j
    simp [anis,Matrix.diagonal_apply,apply_ite (frobenius K 2)]
  rw [baseFrame,Matrix.map_add _ (map_add _),Matrix.map_mul,E_map,F_map,h]

theorem base_point (alt : Bool) (n r : ℕ) (K : Type) [Field K] [CharP K 2] :
    let Y := baseFrame (anis alt n K)
    RankPoint r alt (tensor Y (mask n r K)) (Y.mulVec (flagVec alt n r K)) := by
  let Y := baseFrame (anis alt n K)
  have he := Pf.point_cuts (gram_transpose Y (Sp.units r))
    (gram_isotropic Y _ (base_iso _))
    (gram_cut Y _ (r := r) (fun i hi => ite_eq_right (not_lt.mpr hi))) alt
  rw [tensor_mask,vec_mask,show Y.map (frobenius K 2) = Y from base_frob _ _ _] at he
  exact rank_point_iff.mpr he

end
end PhaseTwo.ManuscriptLate.SO
