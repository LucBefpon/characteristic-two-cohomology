import CharTwo.SymbolBiOrderPowers

/-! # A polynomial basis for the upper invariants of the actual family -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.UpperIso
open AddMonoidAlgebra
set_option autoImplicit false
attribute [local instance] Flag.familyPolynomial Flag.familyTower
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [IsAlgClosed K] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (h : G.Reductive) (u : d.UpperIso (G.tateUntwist h.smooth))

theorem read_polyLift_monomial (i : d.Λ) (n : ℕ) (c : K) (j : ℤ) :
    F.readUpper h.smooth j (u.polyLift h (single i (Polynomial.monomial n c))) =
      if j = n - d.degree i.val then u.monomial i c else 0 := by
  apply F.rawTate_injective h.smooth
  rw [F.raw_readUpper,u.polyLift_monomial,coeff_single]
  split
  · next he => rw [he,Finsupp.single_eq_same]
  · next he => rw [Finsupp.single_eq_of_ne he,map_zero]

/-- The bidegree (weight, polynomial exponent) can be read from the
actual Laurent coefficient at the translated exponent. -/
theorem polyLift_coeff (p : AddMonoidAlgebra (Polynomial K) d.Λ) (i : d.Λ) (n : ℕ) :
    (u.equiv (F.readUpper h.smooth (n - d.degree i.val) (u.polyLift h p))).coeff i =
      (p.coeff i).coeff n := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,coeff_add,Finsupp.add_apply,hx,hy,
      coeff_add,Finsupp.add_apply,Polynomial.coeff_add]
  | single j p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [single_add,map_add,map_add,map_add,coeff_add,Finsupp.add_apply,hp,hq,
        coeff_add,Finsupp.add_apply,Polynomial.coeff_add]
    | monomial m c =>
      rw [u.read_polyLift_monomial,coeff_single]
      by_cases he : i = j
      · subst j
        rw [Finsupp.single_eq_same,Polynomial.coeff_monomial]
        by_cases hn : n = m
        · subst m
          rw [ite_eq_left rfl,monomial,AlgEquiv.apply_symm_apply,coeff_single,
            Finsupp.single_eq_same,Finsupp.single_eq_same]
        rw [ite_eq_right (by omega),Finsupp.single_eq_of_ne hn,map_zero,coeff_zero,Finsupp.zero_apply]
      rw [Finsupp.single_eq_of_ne he,Polynomial.coeff_zero]
      split
      · rw [monomial,AlgEquiv.apply_symm_apply,coeff_single,Finsupp.single_eq_of_ne he]
      rw [map_zero,coeff_zero,Finsupp.zero_apply]

theorem polyLift_injective : Function.Injective (u.polyLift h) := by
  intro p q he
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun i => AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  rw [← u.polyLift_coeff h,← u.polyLift_coeff h,he]

/-- A preimage of the Laurent coefficient at a fixed exponent. -/
def polySlice (j : ℤ) (x : F.tateUpper h.smooth) : AddMonoidAlgebra (Polynomial K) d.Λ :=
  ∑ i ∈ (u.equiv x).coeff.support,
    single i (Polynomial.monomial (j + d.degree i.val).toNat ((u.equiv x).coeff i))

theorem polySlice_val (j : ℤ) (x : F.tateUpper h.smooth) (hx : x.val.val ∈ G.orderAt (-j)) :
    F.rawLaurent h.smooth (u.polyLift h (u.polySlice h j x)) = single j (F.rawTate h.smooth x) := by
  have ho := (u.upper_order_iff h x (-j)).mp hx
  rw [polySlice,map_sum,map_sum]
  change _ = singleAddHom j (F.rawTate h.smooth x)
  conv_rhs => rw [← u.monomial_total x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := ho i (Finsupp.mem_support_iff.mp hi)
  rw [u.polyLift_monomial,show ((j + d.degree i.val).toNat : ℤ) - d.degree i.val = j by omega]
  rfl

theorem polyLift_surjective : Function.Surjective (u.polyLift h) := by
  intro x
  refine ⟨∑ j ∈ (F.rawLaurent h.smooth x).coeff.support,
    u.polySlice h j (F.readUpper h.smooth j x),F.rawLaurent_injective h.smooth ?_⟩
  rw [map_sum,map_sum]
  refine Eq.trans ?_ (sum_coeff_single (F.rawLaurent h.smooth x))
  refine Finset.sum_congr rfl fun j _ => ?_
  exact u.polySlice_val h j _ ((G.mem_uOrderAt (q := -j)).mp (G.uReesCoeff_mem j x.val))

def reesUpperEquiv :
    AddMonoidAlgebra (Polynomial K) d.Λ ≃ₐ[Polynomial K] F.familyUpper h.smooth :=
  AlgEquiv.ofBijective (u.polyLift h) ⟨u.polyLift_injective h,u.polyLift_surjective h⟩

def reesUpperEquivK : AddMonoidAlgebra (Polynomial K) d.Λ ≃ₐ[K] F.familyUpper h.smooth :=
  (u.reesUpperEquiv h).restrictScalars K

theorem reesUpperEquiv_single (i : d.Λ) (p : Polynomial K) :
    u.reesUpperEquiv h (single i p) = p • u.lifted h i := u.polyLift_single h i p

def reesBasis : Module.Basis d.Λ (Polynomial K) ↥(F.familyUpper h.smooth) :=
  Module.Basis.ofRepr ((u.reesUpperEquiv h).symm.toLinearEquiv.trans (coeffLinearEquiv _))

theorem reesBasis_apply (i : d.Λ) : u.reesBasis h i = u.lifted h i := by
  rw [Module.Basis.apply_eq_iff]
  change ((u.reesUpperEquiv h).symm (u.lifted h i)).coeff = _
  have hi : u.reesUpperEquiv h (single i 1) = u.lifted h i := by
    rw [u.reesUpperEquiv_single,one_smul]
  rw [← hi,AlgEquiv.symm_apply_apply,coeff_single]

theorem reesBasis_mul (i j : d.Λ) :
    u.reesBasis h i * u.reesBasis h j = u.reesBasis h (i + j) := by
  rw [u.reesBasis_apply,u.reesBasis_apply,u.reesBasis_apply,u.lifted_add]

theorem reesBasis_val (i : d.Λ) :
    (u.reesBasis h i).val.val.val = single (-d.degree i.val) (u.monomial i 1).val.val := by
  rw [u.reesBasis_apply]
  rfl

theorem reesBasis_coeff (x : F.familyUpper h.smooth) (i : d.Λ) (n : ℕ) :
    ((u.reesBasis h).repr x i).coeff n =
      (u.equiv (F.readUpper h.smooth (n - d.degree i.val) x)).coeff i := by
  obtain ⟨p,rfl⟩ := (u.reesUpperEquiv h).surjective x
  change (((u.reesUpperEquiv h).symm (u.reesUpperEquiv h p)).coeff i).coeff n = _
  rw [AlgEquiv.symm_apply_apply]
  exact (u.polyLift_coeff h p i n).symm

end CharTwo.AffineGroup.Flag.Data.UpperIso
