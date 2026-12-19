import CharTwo.SymbolBiOrderGood

/-! # The entire associated graded of each Tate height quotient

The comparison is defined by the symbols on the order quotients.
The self-Ext section comparison is used only to prove bijectivity.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)
open scoped DirectSum

abbrev orderHeightSum (m : ℤ) := ⨁ q : ℕ, d.orderHeightGrade h m q

instance orderHeightSum_group (m : ℤ) : AddCommGroup (d.orderHeightSum h m) :=
  @DirectSum.instAddCommGroup ℕ (d.orderHeightGrade h m) (fun _ => inferInstance)

def heightAssemble (m : ℤ) :
    d.orderHeightSum h m →ₗ[K] (d.extChain h).stepQuotient m :=
  DirectSum.toModule K ℕ _ fun q =>
    (d.degreeInHeight h m q).subtype.comp (d.jointComparison h m q).toLinearMap

theorem heightAssemble_entry (m : ℤ) (q : ℕ) (x : d.orderHeightGrade h m q) :
    d.heightAssemble h m (DirectSum.lof K ℕ _ q x) = (d.jointComparison h m q x).val := by
  exact DirectSum.toModule_lof K (M := d.orderHeightGrade h m)
    (N := (d.extChain h).stepQuotient m) (φ := fun r =>
      (d.degreeInHeight h m r).subtype.comp (d.jointComparison h m r).toLinearMap) q x

theorem heightAssemble_coeff (m : ℤ) (q : ℕ) (i : d.Λ) (hi : d.degree i.val = q)
    (x : d.orderHeightSum h m) :
    (d.extRows h).sectionsAt m (d.heightAssemble h m x) i = (d.jointSections h m q (x q)).val i := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Submodule.coe_add,DirectSum.add_apply,hx,hy]
  | of r y =>
    rw [← DirectSum.lof_eq_of K,d.heightAssemble_entry,← d.jointSections_val,
      DirectSum.lof_eq_of]
    by_cases hr : q = r
    · subst r
      rw [DirectSum.of_eq_same]
    rw [DirectSum.of_eq_of_ne r q y hr,map_zero]
    exact (d.mem_sectionSupport _ _).mp (d.jointSections h m r y).property i (fun hm =>
      hr (by have := ((d.orderLabels h).mem_jointRow.mp hm).2; omega))

theorem heightAssemble_injective (m : ℤ) : Function.Injective (d.heightAssemble h m) := by
  intro x y he
  apply DirectSum.ext
  intro q
  apply (d.jointSections h m q).injective
  apply Subtype.ext
  apply DirectSum.ext
  intro i
  by_cases hi : d.degree i.val = q
  · rw [← d.heightAssemble_coeff h m q i hi,← d.heightAssemble_coeff h m q i hi,he]
  have hn : i ∉ (d.orderLabels h).jointRow m q :=
    fun hm => hi ((d.orderLabels h).mem_jointRow.mp hm).2
  exact ((d.mem_sectionSupport _ _).mp (d.jointSections h m q (x q)).property i hn).trans
    ((d.mem_sectionSupport _ _).mp (d.jointSections h m q (y q)).property i hn).symm

theorem heightAssemble_surjective (m : ℤ) : Function.Surjective (d.heightAssemble h m) := by
  classical
  intro y
  let e := d.extRows h
  let z := e.sectionsAt m y
  have hz : z ∈ d.sectionPiece d.height m := by
    rw [← e.sectionsAt_range]
    exact LinearMap.mem_range_self _ _
  let f := (e.sectionsAt m).comp (d.heightAssemble h m)
  have hs : z ∈ LinearMap.range f := by
    rw [← DirectSum.sum_support_of z]
    apply Submodule.sum_mem
    intro i hi
    let q := (d.degree i.val).toNat
    have hn : d.degree i.val = q := (Int.toNat_of_nonneg ((d.ext_character h).nonnegative i)).symm
    have hm : d.height i.val = m := by
      by_contra h'
      exact (DFinsupp.mem_support_iff.mp hi) ((d.mem_sectionPiece _ _ _).mp hz i h')
    have ht := d.support_entry ((d.orderLabels h).mem_jointRow.mpr ⟨hm,hn⟩) (z i)
    obtain ⟨x,hx⟩ := (d.jointSections h m q).surjective ⟨_,ht⟩
    refine ⟨DirectSum.lof K ℕ _ q x,?_⟩
    rw [LinearMap.comp_apply,d.heightAssemble_entry]
    exact (d.jointSections_val h m q x).symm.trans (congrArg Subtype.val hx)
  obtain ⟨x,hx⟩ := hs
  exact ⟨x,e.sectionsAt_injective m hx⟩

def heightOrderEquiv (m : ℤ) : d.orderHeightSum h m ≃ₗ[K] (d.extChain h).stepQuotient m :=
  LinearEquiv.ofBijective _ ⟨d.heightAssemble_injective h m,d.heightAssemble_surjective h m⟩

theorem heightOrderEquiv_entry (m : ℤ) (q : ℕ) (x : d.orderHeightGrade h m q) :
    d.heightOrderEquiv h m (DirectSum.lof K ℕ _ q x) = (d.jointComparison h m q x).val :=
  d.heightAssemble_entry h m q x

theorem heightOrderEquiv_formula (m : ℤ) (q : ℕ)
    (x : (d.tateChain h).meetAt (G.uOrder q) m) :
    d.heightOrderEquiv h m (DirectSum.lof K ℕ _ q
      (Submodule.Quotient.mk ((d.tateChain h).meetClass (G.uOrder q) m x))) =
      (d.extChain h).stepClass m ⟨h.initialUntwist q ⟨x.val,x.property.1⟩,
        h.initialUntwist_height d m q _ x.property.2⟩ :=
  (d.heightOrderEquiv_entry h m q _).trans (d.jointComparison_formula h m q x)

end CharTwo.AffineGroup.Flag.Data
