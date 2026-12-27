import TFBridgeSwitch
import PhaseTwo.ManuscriptLateSOClosure

/-! The printed polar wedge in the interleaved basis of the actual SO matrix model. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

variable {n r : ℕ} {alt : Bool} {K : Type} [Field K] [CharP K 2]

def initial (n r : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < r)
def indices (n r : ℕ) := (initial n r).sort (· ≤ ·)

theorem indices_set (n r : ℕ) : (indices n r).toFinset = initial n r := by
  ext i
  simp [indices]

theorem indices_lt (n r : ℕ) : (indices n r).Pairwise (· < ·) :=
  (initial n r).sortedLT_sort.pairwise

theorem indices_mem (i : Fin n) : i ∈ indices n r ↔ i.val < r := by
  rw [← List.mem_toFinset,indices_set]
  simp [initial]

theorem initial_card (hr : r ≤ n) : (initial n r).card = r := by
  let t : Fin r ↪ Fin n := ⟨Fin.castLE hr,Fin.castLE_injective hr⟩
  have eq : initial n r = Finset.univ.map t := by
    ext i
    simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.isLt⟩
  rw [eq,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem indices_length (hr : r ≤ n) : (indices n r).length = r := by
  rw [indices,Finset.length_sort,initial_card hr]

def rad (K : Type) [Field K] (n : ℕ) : (alt : Bool) → Space n alt K
  | false => Z K n ⟨0,by decide⟩
  | true => 0

def H (K : Type) [Field K] (alt : Bool) (i : Fin n) : Space n alt K :=
  E K alt i + F K alt i

omit [CharP K 2] in
theorem H_slots (i : Fin n) (o : Bool) :
    H K alt i = slot K alt i o + slot K alt i (!o) := by
  cases o
  · rfl
  exact add_comm _ _

omit [CharP K 2] in
theorem B_rad (x : Space n alt K) : B (rad K n alt) x = 0 := by
  cases alt
  · exact B_Z _ _
  simp [rad,B,SO.polar_eq]

theorem B_H (i : Fin n) (o : Bool) : B (H K alt i) (slot K alt i o) = 1 := by
  rw [H_slots i o,B_add,B_self,B_comm, B_same,zero_add]

omit [CharP K 2] in
theorem B_H_ne {i j : Fin n} (h : i ≠ j) (o : Bool) :
    B (H K alt i) (slot K alt j o) = 0 := by
  rw [H_slots i o,B_add,B_diff h,B_diff h,zero_add]

theorem B_H_H (i j : Fin n) : B (H K alt i) (H K alt j) = 0 := by
  by_cases h : i = j
  · rw [h,B_self]
  rw [H_slots i false,B_add,B_comm,B_H_ne (Ne.symm h),B_comm,B_H_ne (Ne.symm h),zero_add]

theorem q_H (i : Fin n) : form (H K alt i) = 1 := by
  rw [H_slots i false,q_add,q_slot,q_slot,B_same,zero_add,zero_add]

/-- The rank-one term x B(y,-) of the polar map. -/
def atom (x y : Space n alt K) : End n alt K :=
  LinearMap.toMatrix' (show Space n alt K →ₗ[K] Space n alt K from
    { toFun := fun v => B v y • x
      map_add' := fun v w => by rw [B_add,add_smul]
      map_smul' := fun c v => by rw [B_smul,mul_smul,RingHom.id_apply] })

def wedge (x y : Space n alt K) : End n alt K := atom x y + atom y x

omit [CharP K 2] in
theorem atom_apply (x y v : Space n alt K) : (atom x y).mulVec v = B v y • x := by
  rw [atom,LinearMap.toMatrix'_mulVec]
  rfl

omit [CharP K 2] in
theorem wedge_apply (x y v : Space n alt K) :
    (wedge x y).mulVec v = B v y • x + B v x • y := by
  rw [wedge,Matrix.add_mulVec,atom_apply,atom_apply]

omit [CharP K 2] in
theorem atom_add (x y z : Space n alt K) : atom (x+y) z = atom x z + atom y z := by
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.add_mulVec,atom_apply,atom_apply,atom_apply,smul_add]

omit [CharP K 2] in
theorem atom_add_right (x y z : Space n alt K) : atom x (y+z) = atom x y + atom x z := by
  apply Matrix.mulVec_injective
  funext v
  simp only [Matrix.add_mulVec,atom_apply,B_comm v _,B_add,add_smul]

omit [CharP K 2] in
theorem wedge_add (x y z : Space n alt K) : wedge x (y+z) = wedge x y + wedge x z := by
  rw [wedge,wedge,wedge,atom_add,atom_add_right,add_add_add_comm]

omit [CharP K 2] in
theorem wedge_comm (x y : Space n alt K) : wedge x y = wedge y x := add_comm _ _

theorem wedge_self (x : Space n alt K) : wedge x x = 0 := twice K _

theorem wedge_move {g : End n alt K} (hg : SO.Special g) (x y : Space n alt K) :
    g * wedge x y = wedge (g.mulVec x) (g.mulVec y) * g := by
  have hp (v w) : B (g.mulVec v) (g.mulVec w) = B v w := hg.1.1.pair v w
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,wedge_apply,wedge_apply,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hp,hp]

/-- Read the ordered coordinates two at a time. The singleton uses the actual
radical column, which is absent in even dimension. The positive slot is o. -/
def blocks (K : Type) [Field K] (alt o : Bool) : List (Fin n) → End n alt K
  | [] => 0
  | [i] => wedge (slot K alt i (!o)) (rad K n alt)
  | i :: j :: l => wedge (slot K alt i (!o)) (H K alt j) + blocks K alt o l

def printed (K : Type) [Field K] (n r : ℕ) (alt : Bool) : End n alt K :=
  blocks K alt false (indices n r)

omit [CharP K 2] in
theorem printed_pair (K : Type) [Field K] (alt : Bool) (i j : Fin n) (l : List (Fin n)) :
    blocks K alt false (i :: j :: l) =
      wedge (F K alt i) (E K alt j + F K alt j) + blocks K alt false l := by
  rw [blocks]
  rfl

omit [CharP K 2] in
theorem fix_rad {g : End n alt K} (hg : SO.Special g) : g.mulVec (rad K n alt) = rad K n alt := by
  cases alt
  · rw [rad,Z,Matrix.mulVec_single_one]
    ext i
    exact (hg.1.1.fixed i _).trans (by simp [Matrix.one_apply,Pi.single_apply])
  rw [rad,Matrix.mulVec_zero]

theorem swaps_blocks {g : End n alt K} (hg : SO.Special g) (hs : AxisImage.Swaps r g)
    (o : Bool) (l : List (Fin n)) (hl : ∀ i ∈ l, i.val < r) :
    g * blocks K alt o l = blocks K alt (!o) l * g := by
  have he (i : Fin n) (hi : i.val < r) (b : Bool) :
      g.mulVec (slot K alt i b) = slot K alt i (!b) := by rw [hs,AxisImage.turn,ite_eq_left hi]
  have hh (i : Fin n) (hi : i.val < r) : g.mulVec (H K alt i) = H K alt i := by
    rw [H_slots i false,Matrix.mulVec_add,he i hi,he i hi,Bool.not_not,add_comm]
  induction l using List.twoStepInduction with
  | nil => rw [blocks,blocks,mul_zero,zero_mul]
  | singleton i =>
    rw [blocks,blocks,wedge_move hg,he i (hl i (by simp)),fix_rad hg]
  | cons_cons i j l ih =>
    rw [blocks,blocks,mul_add,add_mul,wedge_move hg,he i (hl i (by simp)),hh j (hl j (by simp)),
      ih (fun k hk => hl _ (by simp [hk]))]

#print axioms indices_length
#print axioms wedge_apply
#print axioms printed_pair
#print axioms swaps_blocks
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
