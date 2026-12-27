import CharTwo.FamilyParameter
import CharTwo.SymbolLift

/-!
# The extended Rees algebra of a decreasing filtration

The coefficient space at j is W(max(-j,0)). The ambient Laurent
polynomial has finite support even when the filtration is infinite.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]


def filtration : Increasing K R where
  space i := (W (-i).toNat).restrictScalars K
  one := mem_zero W _
  mul := by
    intro i j x y hx hy
    exact Filtration.down (W := W) (by omega : (-(i+j)).toNat ≤ (-i).toNat + (-j).toNat)
      (Symbol.mul_mem (W := W) (p := (-i).toNat) (q := (-j).toNat) hx hy)
  mono := fun i j h => Filtration.down (W := W) (by omega : (-j).toNat ≤ (-i).toNat)
  exhaustive := fun x => ⟨0,mem_zero W x⟩

abbrev Rees := (filtration K W).rees

abbrev t : Rees K W := (filtration K W).parameter

def mon (i : ℤ) (x : R) (hx : x ∈ W (-i).toNat) : Rees K W :=
  (filtration K W).toIndexedAlgebra.incl i ⟨x,hx⟩

theorem mon_val (i : ℤ) (x : R) (hx : x ∈ W (-i).toNat) :
    (mon K W i x hx).val = AddMonoidAlgebra.single i x := rfl

theorem mon_zero (i : ℤ) (h : (0 : R) ∈ W (-i).toNat) :
    mon K W i 0 h = 0 :=
  map_zero ((filtration K W).toIndexedAlgebra.incl i)

theorem mon_add {i : ℤ} {x y : R} (hx : x ∈ W (-i).toNat) (hy : y ∈ W (-i).toNat) :
    mon K W i (x+y) ((W _).add_mem hx hy) = mon K W i x hx + mon K W i y hy :=
  Subtype.ext (AddMonoidAlgebra.single_add i x y)

theorem mon_mul {i j : ℤ} {x y : R} (hx : x ∈ W (-i).toNat) (hy : y ∈ W (-j).toNat)
    (hxy : x*y ∈ W (-(i+j)).toNat) :
    mon K W i x hx * mon K W j y hy = mon K W (i+j) (x*y) hxy :=
  Subtype.ext (AddMonoidAlgebra.single_mul_single i j x y)

theorem mon_one : mon K W 0 1 (mem_zero W _) = 1 :=
  (filtration K W).toIndexedAlgebra.incl_unit

theorem mon_scalar (c : K) :
    mon K W 0 (algebraMap K R c) (mem_zero W _) = algebraMap K (Rees K W) c := by
  rfl

theorem mon_congr {i j : ℤ} {x y : R} {hx : x ∈ W (-i).toNat} {hy : y ∈ W (-j).toNat}
    (hij : i = j) (hxy : x = y) :
    mon K W i x hx = mon K W j y hy := by subst_vars; rfl

@[elab_as_elim] theorem induction {P : Rees K W → Prop} (a : Rees K W)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (term : ∀ i x hx, P (mon K W i x hx)) : P a :=
  (filtration K W).toIndexedAlgebra.induction a zero add fun i x => term i x.val x.prop

/-- The Laurent monomial with coefficient x in order q. -/
def liftTerm (q : ℕ) (x : R) (hx : x ∈ W q) : Rees K W :=
  mon K W (-(q : ℤ)) x (by simpa only [neg_neg,Int.toNat_natCast])

theorem liftTerm_val (q : ℕ) (x : R) (hx : x ∈ W q) :
    (liftTerm K W q x hx).val = AddMonoidAlgebra.single (-(q : ℤ)) x := rfl

theorem liftTerm_mul {i j : ℕ} {x y : R} (hx : x ∈ W i) (hy : y ∈ W j) :
    liftTerm K W i x hx * liftTerm K W j y hy = liftTerm K W (i+j) (x*y) (Symbol.mul_mem hx hy) := by
  apply Subtype.ext
  change AddMonoidAlgebra.single (-(i : ℤ)) x * AddMonoidAlgebra.single (-(j : ℤ)) y = _
  rw [AddMonoidAlgebra.single_mul_single,liftTerm_val,Int.natCast_add,neg_add]

theorem liftTerm_add {i : ℕ} {x y : R} (hx : x ∈ W i) (hy : y ∈ W i) :
    liftTerm K W i (x+y) ((W i).add_mem hx hy) = liftTerm K W i x hx + liftTerm K W i y hy :=
  Subtype.ext (AddMonoidAlgebra.single_add _ x y)

theorem liftTerm_dvd (q : ℕ) (x : R) (hx : x ∈ W q) :
    t K W ∣ liftTerm K W q x hx ↔ x ∈ W (q+1) := by
  rw [← (filtration K W).proj_zero_iff]
  unfold liftTerm mon
  rw [← show ∀ i (y : (filtration K W).space i), (filtration K W).term i y =
    (filtration K W).proj ((filtration K W).toIndexedAlgebra.incl i y) from fun _ _ => rfl]
  rw [Increasing.term_zero_iff]
  change x ∈ W (-(-(q : ℤ)-1)).toNat ↔ _
  rw [show (-(-(q : ℤ)-1)).toNat = q+1 by omega]

end
end CharTwo.Family
