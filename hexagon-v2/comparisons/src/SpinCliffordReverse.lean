import SpinCliffordUniversal

/-!
# Reversion on the full algebra

Complementary spinor basis vectors pair with one another. Transpose with
respect to this pairing fixes every generating vector.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

def complement (n : ℕ) : Bits n ≃ Bits n where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := funext fun i => Bool.not_not (x i)
  right_inv x := funext fun i => Bool.not_not (x i)

theorem complement_flip (i : Fin n) (x : Bits n) :
    flip i (complement n x) = complement n (flip i x) := by
  funext j
  by_cases h : j = i <;> simp [flip,complement,h]

def rev : Mat n R →ₗ[R] Mat n R where
  toFun M := Matrix.of fun i j => M (complement n j) (complement n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rev_apply (M : Mat n R) (i j : Bits n) :
    rev M i j = M (complement n j) (complement n i) := rfl

theorem rev_map (M : Mat n R) (u : R →+* S) : (rev M).map u = rev (M.map u) := rfl

@[simp] theorem rev_one : rev (1 : Mat n R) = 1 := by
  ext x y
  simp [rev_apply,Matrix.one_apply,eq_comm]

@[simp] theorem rev_rev (M : Mat n R) : rev (rev M) = M := by
  ext x y
  simp only [rev_apply,show ∀ v, complement n (complement n v) = v from
    fun v => (complement n).left_inv v]

theorem rev_mul (M N : Mat n R) : rev (M*N) = rev N * rev M := by
  ext x y
  rw [rev_apply,Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (complement n)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem rev_gamma (i : Fin n) (b : Bool) : rev (gamma R i b) = gamma R i b := by
  ext x y
  have h : flip i y = x ↔ flip i x = y :=
    ⟨fun e => by rw [← e,flip_flip],fun e => by rw [← e,flip_flip]⟩
  simp only [rev_apply,gamma,Matrix.of_apply,complement_flip,Equiv.apply_eq_iff_eq,h]
  by_cases e : flip i x = y
  · subst y
    rw [show complement n (flip i x) i = x i by change (!(flip i x i)) = _; simp]
  simp [e]

theorem rev_phi (x : Space n alt R) : rev (phi x) = phi x := by
  simp only [phi,term,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,map_add,rev_one,rev_gamma]

def bar : Blocks n R →ₗ[R] Blocks n R where
  toFun M := Matrix.of fun i j => rev (M j i)
  map_add' _ _ := Matrix.ext fun _ _ => map_add rev _ _
  map_smul' _ _ := Matrix.ext fun _ _ => map_smul rev _ _

theorem bar_apply (M : Blocks n R) (i j : Bool) : bar M i j = rev (M j i) := rfl

theorem bar_mul (M N : Blocks n R) : bar (M*N) = bar N * bar M := by
  apply Matrix.ext
  intro i j
  rw [bar_apply,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => rev_mul _ _

theorem bar_bar (M : Blocks n R) : bar (bar M) = M :=
  Matrix.ext fun _ _ => rev_rev _

theorem bar_diag (M : Mat n R) : bar (diag M) = diag (rev M) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [bar_apply,diag_apply]

theorem bar_off (M : Mat n R) : bar (off M) = off (rev M) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [bar_apply,off_apply]

theorem bar_one : bar (1 : Blocks n R) = 1 := by
  simpa only [map_one,rev_one] using bar_diag (1 : Mat n R)

theorem bar_mem {M : Blocks n R} (h : M ∈ algebra n alt R) : bar M ∈ algebra n alt R := by
  unfold algebra at h
  induction h using Algebra.adjoin_induction with
  | mem m hm =>
    obtain ⟨x,rfl⟩ := hm
    rw [bar_off,rev_phi]
    exact (ι x).property
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,bar_one]
    exact (algebra n alt R).smul_mem (algebra n alt R).one_mem r
  | add _ _ _ _ ha hb => rw [map_add]; exact (algebra n alt R).add_mem ha hb
  | mul _ _ _ _ ha hb => rw [bar_mul]; exact (algebra n alt R).mul_mem hb ha

def reversal : algebra n alt R →ₗ[R] algebra n alt R :=
  (bar.comp (algebra n alt R).val.toLinearMap).codRestrict (algebra n alt R).toSubmodule
    fun x => bar_mem x.property

theorem reversal_val (x : algebra n alt R) : (reversal x).val = bar x.val := rfl

theorem reversal_one : reversal (1 : algebra n alt R) = 1 := Subtype.ext bar_one

theorem reversal_mul (x y : algebra n alt R) : reversal (x*y) = reversal y * reversal x :=
  Subtype.ext (bar_mul _ _)

theorem reversal_reversal (x : algebra n alt R) : reversal (reversal x) = x :=
  Subtype.ext (bar_bar _)

theorem reversal_ι (x : Space n alt R) : reversal (ι x) = ι x := by
  apply Subtype.ext
  rw [reversal_val,ι_val,bar_off,rev_phi]

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
