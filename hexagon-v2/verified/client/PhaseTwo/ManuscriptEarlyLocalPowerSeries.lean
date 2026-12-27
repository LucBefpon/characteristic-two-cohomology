import PhaseTwo.ManuscriptEarlyLocalCoefficients

/-! # Power series expansion is a homomorphism of algebras -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Formal
open PhaseTwo.OrbitFieldGradedLocal

variable {x : A →ₐ[K] K} {y : B →ₐ[K] K} {f : A →ₐ[K] B}
    {S : Type} [CommRing S] [Algebra K S] {z : S →ₐ[K] K} {g : B →ₐ[K] S}
open MvPolynomial
variable (x : A →ₐ[K] K) {n : ℕ}
local notation "Ix" => Fin n
local notation "Poly" => MvPolynomial Ix A
local notation "Dg" => (Ix →₀ ℕ)
local notation "Xo" => Multiplicity.origin x n

theorem expand_complete (p : Poly) (d : Dg) :
    MvPowerSeries.coeff d (expand (complete (Xo) p)) = complete x (p.coeff d) := by
  apply ext_jet
  intro r
  exact expand_coeff (p := p) (t := r+d.degree) (a := complete (Xo) p) rfl d r le_rfl

theorem expand_constant (c : A) :
    expand (complete (Xo) (C c)) = MvPowerSeries.C (complete x c) := by
  apply MvPowerSeries.ext
  intro d
  rw [expand_complete,MvPowerSeries.coeff_C,coeff_C]
  by_cases h : d = 0
  · rw [h,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero]

variable {x}

theorem expand_add (a b : completion (Xo)) :
    expand (a+b) = expand a + expand b := by
  apply MvPowerSeries.ext
  intro d
  apply ext_jet
  intro r
  let t := r+d.degree
  have h : jet (Xo) t (reprAt a t + reprAt b t) = (a+b).val t := by
    rw [map_add,reprAt_jet,reprAt_jet]
    rfl
  rw [expand_coeff h d r le_rfl,map_add,map_add,
    expand_coeff (reprAt_jet a t) d r le_rfl,expand_coeff (reprAt_jet b t) d r le_rfl,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]

theorem expand_mul (a b : completion (Xo)) :
    expand (a*b) = expand a * expand b := by
  apply MvPowerSeries.ext
  intro d
  apply ext_jet
  intro r
  let t := r+d.degree
  have h : jet (Xo) t (reprAt a t * reprAt b t) = (a*b).val t := by
    rw [map_mul,reprAt_jet,reprAt_jet]
    rfl
  rw [expand_coeff h d r le_rfl,MvPowerSeries.coeff_mul,MvPolynomial.coeff_mul,map_sum,map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ huv
  have hd : u.degree + v.degree = d.degree :=
    (map_add Finsupp.degree u v).symm.trans (congrArg Finsupp.degree
      (Finset.mem_antidiagonal.mp huv))
  rw [map_mul,map_mul,
    expand_coeff (reprAt_jet a t) u r (by dsimp [t]; omega),
    expand_coeff (reprAt_jet b t) v r (by dsimp [t]; omega)]

variable (x)

def series (n : ℕ) : completion (Multiplicity.origin x n) →ₐ[K]
    MvPowerSeries (Fin n) (completion x) where
  toFun := expand
  map_zero' := by simpa only [map_zero] using expand_constant (n := n) x 0
  map_one' := by simpa only [map_one] using expand_constant (n := n) x 1
  map_add' := expand_add
  map_mul' := expand_mul
  commutes' c := by
    rw [MvPowerSeries.algebraMap_apply,← (complete x).commutes,
      ← (complete (Multiplicity.origin x n)).commutes]
    exact expand_constant x _

end Formal

end
end PhaseTwo.Manuscript.Local
