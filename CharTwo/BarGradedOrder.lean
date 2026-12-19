import CharTwo.BarGradedCore
import CharTwo.OrderQuotient

/-!
# The integer order filtration and products of successive classes

Negative orders have zero quotient. The product check includes the case in
which a negative and a positive order add to a nonnegative integer.
-/

noncomputable section

open scoped DirectSum
open CharTwo.Symbol

namespace CharTwo.AffineGroup

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

def orderInto : (i : ℤ) → G.orderQuotient i →ₗ[K] G.GrT
  | .ofNat n => (grade K G.F n).subtype.comp (G.orderEquiv n).toLinearMap
  | .negSucc _ => 0

def orderProject : ℤ → G.GrT →+ G.GrT
  | .ofNat n => Symbol.proj G.F n
  | .negSucc _ => 0

theorem orderInto_nat (n : ℕ) (x : G.orderQuotient n) :
    G.orderInto n x = (G.orderEquiv n x).val := rfl

theorem orderInto_class (n : ℕ) (x : G.T) (hx : x ∈ G.F n) :
    G.orderInto n (G.orderClass n x (G.orderSpace_mem.mpr hx)) =
      term G.F n x hx := rfl

theorem orderInto_negative {i : ℤ} (h : i < 0) (x : G.orderQuotient i) :
    G.orderInto i x = 0 := by
  have := G.orderQuotient_negative h
  rw [Subsingleton.elim x 0, map_zero]

theorem orderInto_injective (i : ℤ) : Function.Injective (G.orderInto i) := by
  cases i with
  | ofNat n =>
    intro x y h
    exact (G.orderEquiv n).injective (Subtype.ext h)
  | negSucc n =>
    have := G.orderQuotient_negative (j := .negSucc n) (by omega)
    exact fun _ _ _ => Subsingleton.elim _ _

theorem orderInto_range (n : ℕ) :
    LinearMap.range (G.orderInto n) = grade K G.F n := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (G.orderEquiv n y).property
  · intro h
    obtain ⟨y,hy⟩ := (G.orderEquiv n).surjective ⟨x,h⟩
    exact ⟨y,congrArg Subtype.val hy⟩

theorem orderProject_nat (n : ℕ) :
    G.orderProject n = Symbol.proj G.F n := rfl

theorem orderProject_negative {i : ℤ} (h : i < 0) : G.orderProject i = 0 := by
  cases i with
  | ofNat n => exact False.elim (not_lt_of_ge (Int.natCast_nonneg n) h)
  | negSucc => rfl

theorem orderProject_orderInto (i j : ℤ) (x : G.orderQuotient j) :
    G.orderProject i (G.orderInto j x) = if i = j then G.orderInto j x else 0 := by
  by_cases hj : j < 0
  · rw [G.orderInto_negative hj, map_zero, ite_self]
  by_cases hi : i < 0
  · rw [G.orderProject_negative hi, AddMonoidHom.zero_apply, ite_eq_right (by omega)]
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, i = ↑m := ⟨i.toNat, by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = ↑n := ⟨j.toNat, by omega⟩
  obtain ⟨a,ha,e⟩ := (mem_grade K G.F).mp (G.orderEquiv n x).property
  rw [G.orderInto_nat, ← e, G.orderProject_nat, Symbol.proj_term]
  simp only [Nat.cast_inj]

theorem orderClass_surjective (i : ℤ) (z : G.orderQuotient i) :
    ∃ x hx, G.orderClass i x hx = z := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (G.higherOrder i) z
  exact ⟨x.val,x.property,rfl⟩

theorem orderMul_mem {i j : ℤ} {x y : G.T} (hx : x ∈ G.orderAt i) (hy : y ∈ G.orderAt j) :
    x*y ∈ G.orderAt (i+j) := G.orderAt_mul i j (Ideal.mul_mem_mul hx hy)

theorem orderInto_multiply {i j : ℤ} {x y : G.T} (hx : x ∈ G.orderAt i) (hy : y ∈ G.orderAt j) :
    G.orderInto (i+j) (G.orderClass (i+j) (x*y) (G.orderMul_mem hx hy)) =
      G.orderInto i (G.orderClass i x hx) * G.orderInto j (G.orderClass j y hy) := by
  by_cases hi : i < 0
  · have hx' : x ∈ G.orderAt (i+1) := by
      rw [G.orderAt_nonpos (by omega)]
      exact Submodule.mem_top
    have hxy : x*y ∈ G.orderAt (i+j+1) := by
      rw [show i+j+1 = i+1+j by omega]
      exact G.orderMul_mem hx' hy
    rw [(G.orderClass_zero_iff _ _ _).mpr hxy, map_zero, G.orderInto_negative hi, zero_mul]
  by_cases hj : j < 0
  · have hy' : y ∈ G.orderAt (j+1) := by
      rw [G.orderAt_nonpos (by omega)]
      exact Submodule.mem_top
    have hxy : x*y ∈ G.orderAt (i+j+1) := by
      rw [add_assoc]
      exact G.orderMul_mem hx hy'
    rw [(G.orderClass_zero_iff _ _ _).mpr hxy, map_zero, G.orderInto_negative hj, mul_zero]
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, i = ↑m := ⟨i.toNat, by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = ↑n := ⟨j.toNat, by omega⟩
  exact (term_mul G.F (G.orderSpace_mem.mp hx) (G.orderSpace_mem.mp hy)).symm

theorem orderUnit_mem : (1 : G.T) ∈ G.orderAt 0 := by
  rw [G.orderAt_nonpos le_rfl]
  exact Submodule.mem_top

def orderPieces : ExternalPieces K G.GrT G.orderQuotient where
  inc := G.orderInto
  inj := G.orderInto_injective
  proj := G.orderProject
  proj_same i x := by rw [G.orderProject_orderInto, ite_eq_left rfl]
  proj_other {i j} h x := by rw [G.orderProject_orderInto, ite_eq_right h]
  unit_mem := ⟨G.orderClass 0 1 G.orderUnit_mem,
    term_one G.F ((G.orderSpace_mem (q := 0)).mp G.orderUnit_mem)⟩
  mul_mem {i j} x y := by
    obtain ⟨x,hx,rfl⟩ := G.orderClass_surjective i x
    obtain ⟨y,hy,rfl⟩ := G.orderClass_surjective j y
    exact ⟨_,G.orderInto_multiply hx hy⟩
  span P hz ha ht b := gr_induction G.F b hz ha
    (fun n x hx => ht n (G.orderClass n x (G.orderSpace_mem.mpr hx)))

end CharTwo.AffineGroup
