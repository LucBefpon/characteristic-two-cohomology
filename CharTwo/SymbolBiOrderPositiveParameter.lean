import CharTwo.SymbolBiOrderPositiveTotal
import CharTwo.SymbolBiOrderPowers

/-! # The polynomial variable is the initial form of the family parameter -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

def parameterColumn (n : ℕ) : d.positiveColumn h n n :=
  ⟨1,by rw [Int.toNat_of_nonpos (by omega : -(n : ℤ) ≤ 0),G.uOrder_zero]; exact Submodule.mem_top,
    by rw [sub_self,Int.zero_ediv]; exact d.W_one _⟩

theorem parameterColumn_val (n : ℕ) :
    (d.columnEntry h n n (d.parameterColumn h n)).val = G.familyParameter ^ n := by
  apply G.uReesEmbed_injective
  have hp : G.uReesEmbed G.familyParameter = single 1 1 :=
    G.uReesEmbed_mon 1 ⟨1,by
      rw [Int.toNat_of_nonpos (by omega : -(1 : ℤ) ≤ 0),G.uOrder_zero]
      exact Submodule.mem_top⟩
  rw [map_pow,hp,single_pow,nsmul_eq_mul,mul_one,one_pow,d.columnEntry_val,G.uReesEmbed_mon]
  rfl

theorem parameter_positive (n : ℕ) : G.familyParameter ^ n ∈ (d.positiveFamily h).space n :=
  (d.parameterColumn_val h n) ▸ (d.columnEntry h n n (d.parameterColumn h n)).property

theorem HeightIso.positive_parameter {d : F.Data} (e : d.HeightIso (G.tateUntwist h.smooth))
    (n : ℕ) :
    e.positiveEquivOf h ((d.positiveFamily h).term n ⟨_,d.parameter_positive h n⟩) =
      Polynomial.X ^ n := by
  have hc : e.columnSymbol h n n (d.parameterColumn h n) = 1 := by
    rw [e.columnSymbol_top h (d.parameterColumn h n) (r := 0) (by omega)
      (d.W_one (G.tateUntwist h.smooth))]
    exact (congrArg e.equiv (d.tateChain h).term_one).trans (map_one _)
  have hp : (⟨_,d.parameter_positive h n⟩ : (d.positiveFamily h).space n) =
      d.columnEntry h n n (d.parameterColumn h n) :=
    Subtype.ext (d.parameterColumn_val h n).symm
  change e.positiveMap h ((d.positiveFamily h).term n ⟨_,d.parameter_positive h n⟩) = _
  rw [hp,e.positiveMap_term,e.positiveSymbol_entry,hc,← d.cartanFamily.incl_unit,
    d.cartanShift_incl,AddSubmonoid.coe_zero,d.degree_zero,add_zero,Int.toNat_natCast,
    d.cartanFamily.incl_unit,Polynomial.X_pow_eq_monomial]

theorem positiveEquiv_parameter (n : ℕ) :
    d.positiveEquiv h ((d.positiveFamily h).term n ⟨_,d.parameter_positive h n⟩) =
      Polynomial.X ^ n := (d.tateRows h).positive_parameter h n

end CharTwo.AffineGroup.Flag.Data
