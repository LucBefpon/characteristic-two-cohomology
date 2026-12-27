import CharTwo.SymbolBiOrderLaurent
import CharTwo.SymbolBiOrderMonomials

/-! # The polynomial parameter and the lifted highest vectors -/

noncomputable section
namespace CharTwo.AffineGroup
open AddMonoidAlgebra Family
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [IsAlgClosed K] [Algebra.FiniteType K A] (G : AffineGroup K A)

def familyParameter : Untwist K G.tateRees := Untwist.of K G.tateRees (t K G.F)

theorem familyParameter_fixed (s : G.Smooth) (g : G.Point K) :
    (G.familyUntwist s).act g G.familyParameter = G.familyParameter := by
  apply G.uRees_ext
  intro i
  rw [G.familyUntwist_coeff,G.uReesCoeff_apply]
  change (G.tateUntwist s).act g (Untwist.of K _ ((single (1 : ℤ) (1 : G.T)).coeff i)) = _
  change _ = Untwist.of K _ ((single (1 : ℤ) (1 : G.T)).coeff i)
  rw [coeff_single]
  by_cases hi : i = 1
  · subst i
    rw [Finsupp.single_eq_same,map_one,map_one]
  rw [Finsupp.single_eq_of_ne hi,map_zero,map_zero]

namespace Flag
variable {G} (F : G.Flag) (s : G.Smooth)

abbrev familyUpper := (G.familyUntwist s).upperFixed F
abbrev tateUpper := (G.tateUntwist s).upperFixed F

def upperParameter : F.familyUpper s :=
  ⟨G.familyParameter, fun g _ => G.familyParameter_fixed s g⟩

/-- The parameter is unchanged by untwisting. A scalar from the base
field acts through its square in the original Laurent coordinates. -/
@[instance_reducible] def familyPolynomial : Algebra (Polynomial K) ↥(F.familyUpper s) :=
  (Polynomial.aeval (F.upperParameter s)).toRingHom.toAlgebra

attribute [local instance] familyPolynomial

theorem familyScalar (p : Polynomial K) :
    algebraMap (Polynomial K) ↥(F.familyUpper s) p = Polynomial.aeval (F.upperParameter s) p := rfl

theorem familyTower : IsScalarTower K (Polynomial K) ↥(F.familyUpper s) :=
  IsScalarTower.of_algebraMap_eq (fun c => (Polynomial.aeval_C (F.upperParameter s) c).symm)

def rawTate : F.tateUpper s →+* G.T :=
  (Untwist.of K G.T).symm.toRingHom.comp (F.tateUpper s).val.toRingHom

def rawLaurent : F.familyUpper s →+* AddMonoidAlgebra G.T ℤ :=
  G.tateRees.val.toRingHom.comp ((Untwist.of K G.tateRees).symm.toRingHom.comp
    (F.familyUpper s).val.toRingHom)

theorem rawTate_apply (x : F.tateUpper s) : F.rawTate s x = x.val.val := rfl
theorem rawLaurent_apply (x : F.familyUpper s) : F.rawLaurent s x = x.val.val.val := rfl

theorem rawTate_injective : Function.Injective (F.rawTate s) :=
  fun _ _ h => Subtype.ext ((Untwist.of K G.T).symm.injective h)

theorem rawLaurent_injective : Function.Injective (F.rawLaurent s) :=
  fun _ _ h => Subtype.ext ((Untwist.of K G.tateRees).symm.injective (Subtype.ext h))

theorem rawTate_smul (x : F.tateUpper s) (c : K) :
    F.rawTate s (c • x) = algebraMap K G.T (c^2) * F.rawTate s x :=
  (Untwist.val_smul c x.val).trans (Algebra.smul_def _ _)

theorem rawLaurent_parameter : F.rawLaurent s (F.upperParameter s) = single 1 1 := rfl

theorem rawLaurent_scalar (n : ℕ) (c : K) :
    F.rawLaurent s (algebraMap (Polynomial K) ↥(F.familyUpper s) (Polynomial.monomial n c)) =
    single (n : ℤ) (algebraMap K G.T (c^2)) := by
  rw [F.familyScalar,Polynomial.aeval_monomial,map_mul,map_pow,F.rawLaurent_parameter]
  change single (0 : ℤ) (algebraMap K G.T (c^2)) * single (1 : ℤ) 1 ^ n = _
  rw [single_pow,single_mul_single,one_pow,mul_one,zero_add,nsmul_eq_mul,mul_one]

def readUpper (j : ℤ) : F.familyUpper s →ₗ[K] F.tateUpper s :=
  ((G.uReesCoeff j).comp (F.familyUpper s).val.toLinearMap).codRestrict
    (F.tateUpper s).toSubmodule (fun x g hg =>
      (G.familyUntwist_coeff s g x.val j).symm.trans (congrArg (G.uReesCoeff j) (x.property g hg)))

theorem raw_readUpper (j : ℤ) (x : F.familyUpper s) :
    F.rawTate s (F.readUpper s j x) = (F.rawLaurent s x).coeff j := rfl

def upperMon (j : ℤ) (x : F.tateUpper s) (hx : x.val.val ∈ G.orderAt (-j)) : F.familyUpper s := by
  let z : G.uOrder (-j).toNat := ⟨x.val,G.mem_uOrderAt.mpr hx⟩
  refine ⟨G.uReesMon j z,fun g hg => G.uRees_ext (fun i => ?_)⟩
  rw [G.familyUntwist_coeff]
  by_cases hi : i = j
  · subst i
    rw [G.uReesCoeff_same]
    exact x.property g hg
  rw [G.uReesCoeff_other hi,map_zero]

theorem raw_upperMon (j : ℤ) (x : F.tateUpper s) (hx : x.val.val ∈ G.orderAt (-j)) :
    F.rawLaurent s (F.upperMon s j x hx) = single j (F.rawTate s x) := rfl

namespace Data.UpperIso
variable {F} {d : F.Data} (h : G.Reductive) (u : d.UpperIso (G.tateUntwist h.smooth))

def lifted (i : d.Λ) : F.familyUpper h.smooth :=
  F.upperMon h.smooth (-d.degree i.val) (u.monomial i 1)
    ((u.exact_order h i one_ne_zero _).mpr (by rw [neg_neg]))

theorem raw_lifted (i : d.Λ) :
    F.rawLaurent h.smooth (u.lifted h i) =
      single (-d.degree i.val) (F.rawTate h.smooth (u.monomial i 1)) := rfl

theorem lifted_zero : u.lifted h 0 = 1 := by
  apply F.rawLaurent_injective h.smooth
  rw [u.raw_lifted,u.monomial_one,map_one,map_one,AddSubmonoid.coe_zero,
    d.degree_zero,neg_zero,← one_def]

theorem lifted_add (i j : d.Λ) : u.lifted h (i+j) = u.lifted h i * u.lifted h j := by
  apply F.rawLaurent_injective h.smooth
  rw [map_mul,u.raw_lifted,u.raw_lifted,u.raw_lifted,single_mul_single,
    ← map_mul,u.monomial_mul,mul_one,AddSubmonoid.coe_add,d.degree_add,neg_add]

def liftedHom : Multiplicative d.Λ →* F.familyUpper h.smooth where
  toFun x := u.lifted h x.toAdd
  map_one' := u.lifted_zero h
  map_mul' x y := u.lifted_add h x.toAdd y.toAdd

def polyLift : AddMonoidAlgebra (Polynomial K) d.Λ →ₐ[Polynomial K] F.familyUpper h.smooth :=
  AddMonoidAlgebra.lift _ _ _ (u.liftedHom h)

theorem polyLift_single (i : d.Λ) (p : Polynomial K) :
    u.polyLift h (single i p) = p • u.lifted h i :=
  AddMonoidAlgebra.lift_single (u.liftedHom h) i p

theorem polyLift_monomial (i : d.Λ) (n : ℕ) (c : K) :
    F.rawLaurent h.smooth (u.polyLift h (single i (Polynomial.monomial n c))) =
      single (n - d.degree i.val) (F.rawTate h.smooth (u.monomial i c)) := by
  rw [u.polyLift_single,Algebra.smul_def,map_mul,F.rawLaurent_scalar,u.raw_lifted,
    single_mul_single,← F.rawTate_smul,u.monomial_smul,sub_eq_add_neg]

end Data.UpperIso
end Flag
end CharTwo.AffineGroup
