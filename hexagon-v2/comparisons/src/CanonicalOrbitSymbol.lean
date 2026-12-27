import CanonicalOrbitCommutator
import PhaseTwo.ManuscriptPicardRatio
import Mathlib.Data.List.FinRange

/-!
# The highest commutator is alternating and satisfies Leibniz

Use the release's Jacobian and poly definitions. Repetitions vanish by
linearity over squares. A commutator of maximal length is multiplication
by its value at one, giving the product rule in every slot.
-/

namespace CanonicalOrbit.Commutator
noncomputable section
open PhaseTwo.ManuscriptVolume (Jacobian)
open PhaseTwo.ManuscriptPicard (poly)
open scoped Classical
set_option autoImplicit false
variable {K R ι : Type} [CommRing R] {T : R →+ R} {n : ℕ}

def dirs (s : Finset ι) (x : ι → R) := s.toList.map x

omit [CommRing R] in
theorem length_dirs (s : Finset ι) (x : ι → R) : (dirs s x).length = s.card := by
  rw [dirs,List.length_map,Finset.length_toList]

theorem take_slot (T : R →+ R) (s : Finset ι) {i : ι} (hi : i ∈ s) (x : ι → R) :
    iter T (dirs s x) = delta (x i) (iter T (dirs (s.erase i) x)) := by
  have he := Finset.toList_insert (Finset.notMem_erase i s)
  rw [Finset.insert_erase hi] at he
  exact iter_perm T (he.map x)

theorem change_slot (T : R →+ R) (s : Finset ι) {i : ι} (hi : i ∈ s) (x : ι → R) (a : R) :
    iter T (dirs s (Function.update x i a)) = delta a (iter T (dirs (s.erase i) x)) := by
  have he : dirs (s.erase i) (Function.update x i a) = dirs (s.erase i) x := by
    apply List.map_congr_left
    intro j hj
    exact Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1 _ _
  rw [take_slot _ _ hi,Function.update_self,he]

def symbol (T : R →+ R) (n : ℕ) (x : Fin n → R) : R :=
  iter T (dirs Finset.univ x) 1

theorem symbol_list (T : R →+ R) (l : List R) :
    symbol T l.length l.get = iter T l 1 := by
  have he : (Finset.univ : Finset (Fin l.length)).toList.Perm (List.finRange l.length) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)]
    simp
  rw [symbol,dirs,iter_perm T (he.map l.get),← List.ofFn_eq_map,List.ofFn_get]

-- Use exactly the update operation of ManuscriptVolume.Jacobian.
local instance (priority := high) slotDecidableEq (k : ℕ) : DecidableEq (Fin k) :=
  fun a b => Classical.propDecidable (a = b)

theorem slot (T : R →+ R) (x : Fin n → R) (i : Fin n) (a : R) :
    symbol T n (Function.update x i a) =
      delta a (iter T (dirs (Finset.univ.erase i) x)) 1 := by
  rw [symbol,change_slot _ _ (Finset.mem_univ i)]

theorem Order.formula (h : Order T n) (x : Fin n → R) (a : R) :
    iter T (dirs Finset.univ x) a = a * symbol T n x :=
  h.top (by rw [length_dirs,Finset.card_univ,Fintype.card_fin]) _

theorem Order.leibniz (h : Order T n) (x : Fin n → R) (i : Fin n) (a b : R) :
    symbol T n (Function.update x i (a*b)) =
      a * symbol T n (Function.update x i b) + b * symbol T n (Function.update x i a) := by
  have he := h.formula (Function.update x i a) b
  rw [change_slot _ _ (Finset.mem_univ i),slot] at he
  rw [slot,slot,slot,← he,delta_apply,delta_apply,delta_apply,mul_one,mul_one]
  ring

variable [CharP R 2] (K) [Field K] [Algebra K R] [IsAlgClosed K]

theorem jacobian (hs : OverSquares T) (h : Order T n) : Jacobian K (symbol T n) := by
  constructor
  · intro x i a b
    rw [slot,slot,slot,delta_apply,delta_apply,delta_apply,add_mul,map_add,add_mul]
    abel
  · exact h.leibniz
  · intro x i a
    rw [slot,delta_apply,(hs.iter' _).scalars K,sub_self]
  intro x i j hij
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
  rw [slot,take_slot _ _ hj,(hs.iter' _).twice]
  rfl

def vector (hs : OverSquares T) (h : Order T n) : poly K (Fin n) R :=
  ⟨symbol T n,jacobian K hs h⟩

theorem top_symbol [Algebra.FiniteType K R] (hs : OverSquares T) (ht : T ≠ 0) :
    ∃ n, Order T n ∧ ∃ x : Fin n → R, symbol T n x ≠ 0 := by
  obtain ⟨n,h,l,hl,hn⟩ := max_order K hs ht
  subst n
  exact ⟨_,h,l.get,by rwa [symbol_list]⟩

#print axioms CanonicalOrbit.Commutator.jacobian
#print axioms CanonicalOrbit.Commutator.top_symbol

end
end CanonicalOrbit.Commutator
