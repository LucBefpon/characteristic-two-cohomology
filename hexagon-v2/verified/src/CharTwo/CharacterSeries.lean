import CharTwo.FormalSum
import CharTwo.IntegralCharacter

/-!
# The character identity in the formal power series ring

The variable is the unique variable of `MvPowerSeries Unit`. Coefficients
are integral characters of the given torus, in its group ring. The sums
on both sides are locally finite. The exponent of each section is exactly
the integral pairing with the sum of the cascade coroots.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
    (d : F.Data)


variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (h : G.Reductive)

def charDegree (i : d.Λ) : ℕ := (d.degree i.val).toNat

include h in
theorem charDegree_eq (i : d.Λ) : (d.charDegree i : ℤ) = d.degree i.val :=
  Int.toNat_of_nonneg ((d.ext_character h).nonnegative i)

include h in
theorem charDegree_iff (i : d.Λ) (q : ℕ) :
    d.charDegree i = q ↔ d.degree i.val = q := by
  rw [←d.charDegree_eq h i]
  exact (Nat.cast_inj (R := ℤ)).symm

include h in
theorem charDegree_finite : Formal.LocallyFinite d.charDegree := by
  intro q
  obtain ⟨L,hl,_⟩ := (d.ext_character h).formula q
  exact L.finite_toSet.subset fun i hi => (hl i).mpr ((d.charDegree_iff h i q).mp hi)

def extChar (q : ℕ) : AddMonoidAlgebra ℤ F.P :=
  d.integralChar (G.extUntwist h.smooth).rep (Untwist.sub (G.FirstExtq q))
    ((d.ext_character h).finite_degree q)

def cupChar (q : ℕ) : AddMonoidAlgebra ℤ F.P :=
  d.integralChar (G.cupUntwist h.smooth).rep (Untwist.sub (G.Hq q))
    ((theoremB K G h F d).character.finite_degree q)

def nablaChar (i : d.Λ) : AddMonoidAlgebra ℤ F.P :=
  d.integralCharOf (Induced.rep (G.separating_of_smooth h.smooth) d.weights i.val)
    ((d.ext_character h).finite_sections i)

theorem extChar_coeff (q : ℕ) (a : F.P) :
    (d.extChar h q).coeff a = Module.finrank K (d.extWeightSpace h q a) := rfl

theorem cupChar_coeff (q : ℕ) (a : F.P) :
    (d.cupChar h q).coeff a = Module.finrank K (d.barWeightSpace h q a) := rfl

theorem nablaChar_coeff (i : d.Λ) (a : F.P) :
    (d.nablaChar h i).coeff a = Module.finrank K
      (d.schemeWeight (Induced.rep (G.separating_of_smooth h.smooth) d.weights i.val) a) :=
  d.integralCharOf_coeff _ _ _

theorem cupChar_eq (q : ℕ) : d.cupChar h q = d.extChar h q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [d.cupChar_coeff,d.extChar_coeff,(d.extToCupWeight h q a).finrank_eq]

theorem extChar_eq (q : ℕ) (L : Finset d.Λ) (hl : ∀ i, i ∈ L ↔ d.charDegree i = q) :
    d.extChar h q = ∑ i ∈ L, d.nablaChar h i := by
  obtain ⟨S,hs,he⟩ := (d.ext_character h).formula q
  have e : L = S := Finset.ext fun i => (hl i).trans ((d.charDegree_iff h i q).trans (hs i).symm)
  subst L
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,d.extChar_coeff,he, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (d.nablaChar_coeff h i a).symm

/-- The actual equality in ℤ[P][[t]]. -/
theorem character_series :
    Formal.sum (d.extChar h) id Formal.locallyFinite_id =
      Formal.sum (d.nablaChar h) d.charDegree (d.charDegree_finite h) := by
  apply Formal.ext
  intro q
  let S := (d.charDegree_finite h q).toFinset
  have hs : ∀ i, i ∈ S ↔ d.charDegree i = q := fun _ => Set.Finite.mem_toFinset _
  rw [Formal.coefficient_id,Formal.coefficient _ _ _ q S hs]
  exact d.extChar_eq h q S hs

theorem cup_character_series :
    Formal.sum (d.cupChar h) id Formal.locallyFinite_id =
      Formal.sum (d.nablaChar h) d.charDegree (d.charDegree_finite h) := by
  rw [funext (d.cupChar_eq h),d.character_series h]

end
end CharTwo.AffineGroup.Flag.Data


#print axioms CharTwo.AffineGroup.Flag.Data.weight_support
#print axioms CharTwo.AffineGroup.Flag.Data.charDegree_eq
#print axioms CharTwo.AffineGroup.Flag.Data.character_series
#print axioms CharTwo.AffineGroup.Flag.Data.cup_character_series

