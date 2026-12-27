import CharTwo.SymbolBiOrderHighest

/-! # Every weight-normalized multiplicative basis and its filtration -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.UpperIso
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag}
  {d : F.Data}

section General
variable [Infinite K] {X : G.AlgebraAction B} (e : d.UpperIso X)

def monomial (i : d.Λ) (c : K) : X.upperFixed F :=
  e.equiv.symm (single i c)

theorem monomial_mul (i j : d.Λ) (b c : K) :
    e.monomial i b * e.monomial j c = e.monomial (i+j) (b*c) := by
  rw [monomial,monomial,← map_mul,single_mul_single]
  rfl

theorem monomial_one : e.monomial 0 1 = 1 := e.equiv.symm.map_one

theorem monomial_smul (i : d.Λ) (c : K) : c • e.monomial i 1 = e.monomial i c := by
  rw [monomial,← map_smul,smul_single,smul_eq_mul,mul_one]
  rfl

theorem monomial_weight (i : d.Λ) (c : K) :
    (e.monomial i c).val ∈ d.weight X.rep i.val := by
  rw [e.weight,monomial,AlgEquiv.apply_symm_apply,coeff_single]
  exact fun j hj => Finsupp.single_eq_of_ne (fun h => hj (congrArg Subtype.val h))

theorem monomial_highest (i : d.Λ) (c : K) :
    d.weights.Highest X.rep.onPoints i.val (e.monomial i c).val :=
  ⟨e.monomial_weight i c,fun u hu => (X.act_rep u _).trans ((e.monomial i c).property u hu)⟩

theorem monomial_ne (i : d.Λ) {c : K} (hc : c ≠ 0) : (e.monomial i c).val ≠ 0 := by
  intro hz
  have h : e.monomial i c = 0 := Subtype.ext hz
  rw [monomial,map_eq_zero_iff _ e.equiv.symm.injective,single_eq_zero] at h
  exact hc h

theorem monomial_total (x : X.upperFixed F) :
    ∑ i ∈ (e.equiv x).coeff.support, e.monomial i ((e.equiv x).coeff i) = x := by
  unfold monomial
  rw [← map_sum]
  exact (congrArg e.equiv.symm (sum_coeff_single (e.equiv x))).trans
    (e.equiv.symm_apply_apply x)

theorem projected (x : X.upperFixed F) (i : d.Λ) :
    (d.split X.rep).proj i.val x.val = (e.monomial i ((e.equiv x).coeff i)).val := by
  obtain ⟨z,rfl⟩ := e.equiv.symm.surjective x
  rw [AlgEquiv.apply_symm_apply]
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp [monomial]
  | add x y hx hy =>
    rw [map_add,Subalgebra.coe_add,map_add,hx,hy,coeff_add,Finsupp.add_apply]
    simp only [monomial,single_add,map_add,Subalgebra.coe_add]
  | single j c =>
    rw [coeff_single]
    by_cases hi : i = j
    · subst j
      rw [Finsupp.single_eq_same]
      exact (d.split X.rep).proj_same (e.monomial_weight i c)
    rw [Finsupp.single_eq_of_ne hi]
    exact ((d.split X.rep).proj_other (fun h => hi (Subtype.ext h))
      (e.monomial_weight j c)).trans (by simp [monomial])

end General

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (h : G.Reductive)
  (u : d.UpperIso (G.tateUntwist h.smooth))

theorem exact_order (i : d.Λ) {c : K} (hc : c ≠ 0) (j : ℤ) :
    (u.monomial i c).val.val ∈ G.orderAt j ↔ j ≤ d.degree i.val :=
  d.highest_order h (u.monomial_ne i hc) (u.monomial_highest i c) j

/-- Torus projection preserves order, so distinct labels do not cancel. -/
theorem upper_order_iff (x : (G.tateUntwist h.smooth).upperFixed F) (j : ℤ) :
    x.val.val ∈ G.orderAt j ↔ ∀ i, (u.equiv x).coeff i ≠ 0 → j ≤ d.degree i.val := by
  rw [← G.mem_uOrderAt]
  constructor
  · intro hx i hi
    have hp := (d.split (G.tateUntwist h.smooth).rep).proj_mem (S := G.uOrder j.toNat)
      (fun t _ => h.uOrder_stable j.toNat t) hx i.val
    rw [u.projected x i] at hp
    exact (u.exact_order h i hi j).mp ((G.mem_uOrderAt (q := j)).mp hp)
  · intro hp
    change ((G.tateUntwist h.smooth).upperFixed F).val x ∈ G.uOrder j.toNat
    rw [← u.monomial_total x,map_sum]
    exact (G.uOrder j.toNat).sum_mem fun i hi => (G.mem_uOrderAt (q := j)).mpr
      ((u.exact_order h i (Finsupp.mem_support_iff.mp hi) j).mpr
        (hp i (Finsupp.mem_support_iff.mp hi)))

end CharTwo.AffineGroup.Flag.Data.UpperIso
