import CharTwo.SymbolBiOrderPositiveColumn

/-! # Multiplicative polynomial symbols for each positive step -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

def positiveProduct (m n : ℤ) :
    (d.positiveFamily h).space m →ₗ[K] (d.positiveFamily h).space n →ₗ[K]
      (d.positiveFamily h).space (m+n) :=
  LinearMap.mk₂ K
    (fun x y => ⟨x.val*y.val,(d.positiveFamily h).mul x.property y.property⟩)
    (fun x y z => Subtype.ext (add_mul x.val y.val z.val))
    (fun c x y => Subtype.ext (smul_mul_assoc c x.val y.val))
    (fun x y z => Subtype.ext (mul_add x.val y.val z.val))
    (fun c x y => Subtype.ext (mul_smul_comm c x.val y.val))

theorem positiveProduct_entry {m n j k : ℤ} (x : d.positiveColumn h m j) (y : d.positiveColumn h n k) :
    d.positiveProduct h m n (d.columnEntry h m j x) (d.columnEntry h n k y) =
      d.columnEntry h (m+n) (j+k) (d.columnMul h x y) :=
  Subtype.ext (d.columnEntry_mul h x y).symm

namespace HeightIso
variable {d} (e : d.HeightIso (G.tateUntwist h.smooth))

def positiveSymbol (m : ℤ) : (d.positiveFamily h).space m →ₗ[K] Polynomial d.Cartan :=
  ∑ j ∈ Finset.Icc (-m) m, (d.cartanShift j).comp ((e.columnSymbol h m j).comp
    (d.columnRead h m j))

theorem positiveSymbol_apply (m : ℤ) (x : (d.positiveFamily h).space m) :
    e.positiveSymbol h m x =
    ∑ j ∈ Finset.Icc (-m) m, d.cartanShift j (e.columnSymbol h m j (d.columnRead h m j x)) := by
  rw [positiveSymbol,LinearMap.sum_apply]
  rfl

theorem positiveSymbol_entry {m j : ℤ} (x : d.positiveColumn h m j) :
    e.positiveSymbol h m (d.columnEntry h m j x) = d.cartanShift j (e.columnSymbol h m j x) := by
  rw [e.positiveSymbol_apply,Finset.sum_eq_single j,d.columnRead_same]
  · intro i _ hi
    rw [d.columnRead_other h hi,map_zero,map_zero]
  · intro hj
    rw [d.columnRead_outside h hj,map_zero,map_zero]

theorem positiveSymbol_one :
    e.positiveSymbol h 0 ⟨1,(d.positiveFamily h).one⟩ = 1 := by
  rw [← d.columnEntry_one h,e.positiveSymbol_entry,e.columnSymbol_one,d.cartanShift_one]

theorem positiveSymbol_mul (m n : ℤ) (x : (d.positiveFamily h).space m)
    (y : (d.positiveFamily h).space n) :
    e.positiveSymbol h (m+n) (d.positiveProduct h m n x y) =
      e.positiveSymbol h m x * e.positiveSymbol h n y := by
  induction x using d.column_induction h m with
  | zero => simp only [map_zero,LinearMap.zero_apply,zero_mul]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,add_mul]
  | entry j x =>
    induction y using d.column_induction h n with
    | zero => simp only [map_zero,mul_zero]
    | add y z hy hz => simp only [map_add,hy,hz,mul_add]
    | entry k y =>
      rw [d.positiveProduct_entry,e.positiveSymbol_entry,e.positiveSymbol_entry,
        e.positiveSymbol_entry,e.columnSymbol_mul,
        d.cartanShift_mul (e.columnSymbol_shiftable h x) (e.columnSymbol_shiftable h y)]

theorem positiveSymbol_coeff (m : ℤ) (x : (d.positiveFamily h).space m) (n : ℕ) (i : d.Λ) :
    ((e.positiveSymbol h m x).coeff n).val.coeff i =
      (e.columnSymbol h m (n - d.degree i.val) (d.columnRead h m _ x)).val.coeff i := by
  induction x using d.column_induction h m with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,Polynomial.coeff_add,Subalgebra.coe_add,coeff_add,Finsupp.add_apply,
      hx,hy,map_add,map_add,Subalgebra.coe_add,coeff_add,Finsupp.add_apply]
  | entry j x =>
    rw [e.positiveSymbol_entry,d.cartanShift_coeff (e.columnSymbol_shiftable h x)]
    by_cases hj : (n : ℤ) - d.degree i.val = j
    · rw [ite_eq_left (by omega),hj,d.columnRead_same]
    rw [ite_eq_right (by omega),d.columnRead_other h hj,map_zero]
    rfl

theorem positiveSymbol_support (m : ℤ) (x : (d.positiveFamily h).space m) (n : ℕ) (i : d.Λ)
    (hn : ((e.positiveSymbol h m x).coeff n).val.coeff i ≠ 0) :
    2*d.height i.val - d.degree i.val = m - n := by
  rw [e.positiveSymbol_coeff] at hn
  have := e.columnSymbol_support h _ i hn
  omega

theorem positiveSymbol_zero (m : ℤ) (x : (d.positiveFamily h).space m) :
    e.positiveSymbol h m x = 0 ↔ x.val ∈ (d.positiveFamily h).space (m-1) := by
  rw [d.mem_positiveFamily]
  constructor
  · intro hz j
    change (d.columnRead h m j x).val ∈ d.tateLevel h ((m-1-j)/2)
    apply (e.columnSymbol_zero h _).mp
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    refine Finsupp.ext fun i => ?_
    change (e.columnSymbol h m j (d.columnRead h m j x)).val.coeff i = 0
    by_contra hn
    have hb := (e.columnSymbol_support h _ i hn).2
    have hcoeff := e.positiveSymbol_coeff h m x (j+d.degree i.val).toNat i
    rw [hz,show ((j+d.degree i.val).toNat : ℤ)-d.degree i.val = j by omega] at hcoeff
    exact hn hcoeff.symm
  · intro hz
    rw [e.positiveSymbol_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [(e.columnSymbol_zero h (d.columnRead h m j x)).mpr (hz j),map_zero]

end HeightIso
end CharTwo.AffineGroup.Flag.Data
