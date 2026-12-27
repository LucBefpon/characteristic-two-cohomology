import CharTwo.SymbolBiOrderHomology
import CharTwo.SymbolBiOrderGood

/-! # Laurent coefficients and monomials of the actual untwisted family -/

noncomputable section
namespace CharTwo.AffineGroup
open Family
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] (G : AffineGroup K A)

/-- Reading a coefficient lands in the order ideal at minus the exponent. -/
def uReesCoeff (i : ℤ) : Untwist K G.tateRees →ₗ[K] Untwist K G.T where
  toFun x := Untwist.of K _ (x.val.val.coeff i)
  map_add' x y := rfl
  map_smul' c x := by
    rw [Untwist.val_smul,RingHom.id_apply,Untwist.smul_of]
    rfl

theorem uReesCoeff_apply (i : ℤ) (x : Untwist K G.tateRees) :
    G.uReesCoeff i x = Untwist.of K _ (x.val.val.coeff i) := rfl

theorem uReesCoeff_mem (i : ℤ) (x : Untwist K G.tateRees) :
    G.uReesCoeff i x ∈ G.uOrder (-i).toNat := G.mem_uOrder.mpr (x.val.property i)

def uReesRead (i : ℤ) : Untwist K G.tateRees →ₗ[K] G.uOrder (-i).toNat :=
  (G.uReesCoeff i).codRestrict _ (G.uReesCoeff_mem i)

def uReesMon (i : ℤ) : G.uOrder (-i).toNat →ₗ[K] Untwist K G.tateRees where
  toFun x := Untwist.of K _ (mon K G.F i x.val.val (G.mem_uOrder.mp x.property))
  map_add' x y := congrArg (Untwist.of K G.tateRees)
    (mon_add K G.F (G.mem_uOrder.mp x.property) (G.mem_uOrder.mp y.property))
  map_smul' c x := by
    rw [RingHom.id_apply,Untwist.smul_of]
    apply congrArg (Untwist.of K G.tateRees)
    apply Subtype.ext
    rw [mon_val]
    change AddMonoidAlgebra.single i ((c • x.val).val) =
      c^2 • AddMonoidAlgebra.single i x.val.val
    rw [Untwist.val_smul,AddMonoidAlgebra.smul_single]

theorem uReesMon_val (i : ℤ) (x : G.uOrder (-i).toNat) :
    (G.uReesMon i x).val.val = AddMonoidAlgebra.single i x.val.val := rfl

theorem uReesCoeff_same (i : ℤ) (x : G.uOrder (-i).toNat) :
    G.uReesCoeff i (G.uReesMon i x) = x.val := by
  rw [G.uReesCoeff_apply,G.uReesMon_val,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same]
  rfl

theorem uReesCoeff_other {i j : ℤ} (h : i ≠ j) (x : G.uOrder (-j).toNat) :
    G.uReesCoeff i (G.uReesMon j x) = 0 := by
  rw [G.uReesCoeff_apply,G.uReesMon_val,AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne h,map_zero]

theorem uRees_ext {x y : Untwist K G.tateRees}
    (h : ∀ i, G.uReesCoeff i x = G.uReesCoeff i y) : x = y := by
  apply (Untwist.of K G.tateRees).symm.injective
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  exact Finsupp.ext fun i => (Untwist.of K G.T).injective (h i)

theorem uRees_total (x : Untwist K G.tateRees) :
    ∑ i ∈ x.val.val.coeff.support, G.uReesMon i (G.uReesRead i x) = x := by
  apply G.uRees_ext
  intro i
  rw [map_sum,Finset.sum_eq_single i]
  · exact G.uReesCoeff_same _ _
  · exact fun j _ hj => G.uReesCoeff_other hj.symm _
  · intro h
    rw [G.uReesCoeff_same]
    change G.uReesCoeff i x = 0
    rw [G.uReesCoeff_apply,Finsupp.notMem_support_iff.mp h,map_zero]

variable [Algebra.FiniteType K A] [IsAlgClosed K] (s : G.Smooth)

def familyUntwist : G.AlgebraAction (Untwist K G.tateRees) :=
  (G.tateReesAction s).untwist s (G.tateRees_factors s)

theorem familyUntwist_coeff (g : G.Point K) (z : Untwist K G.tateRees) (i : ℤ) :
    G.uReesCoeff i ((G.familyUntwist s).act g z) =
      (G.tateUntwist s).act g (G.uReesCoeff i z) := by
  have ht : (G.familyUntwist s).act g z =
      Untwist.of K _ ((G.tateReesAction s).act g z.val) :=
    (G.tateReesAction s).untwist_act s (G.tateRees_factors s) g z
  rw [ht,G.uReesCoeff_apply,Untwist.val_of]
  exact (congrArg (Untwist.of K G.T) ((G.tateComponentStable s).act_coeff g z.val i)).trans
    (G.tateAction.untwist_act s (G.tate_factors s) g (G.uReesCoeff i z)).symm

theorem familyUntwist_read (h : G.Reductive) (g : G.Point K) (z : Untwist K G.tateRees) (i : ℤ) :
    G.uReesRead i ((G.familyUntwist h.smooth).rep.onPoints g z) =
      (h.orderRep (-i).toNat).onPoints g (G.uReesRead i z) := by
  apply Subtype.ext
  rw [h.orderRep_val,AlgebraAction.act_rep,AlgebraAction.act_rep]
  exact G.familyUntwist_coeff h.smooth g z i

theorem familyUntwist_test (h : G.Reductive) (i : ℤ) :
    Representation.TestMap (G.familyUntwist h.smooth).rep (h.orderRep (-i).toNat)
      (G.uReesRead i) :=
  (Representation.intertwines_test _ _ _).mp
    ((Representation.intertwines_points (G.separating_of_smooth h.smooth) _ _ _).mpr
      fun g x => (G.familyUntwist_read h g x i).symm)

end CharTwo.AffineGroup
