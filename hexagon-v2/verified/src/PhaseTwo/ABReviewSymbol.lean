import PhaseTwo.ABReviewLevi

/-! # A universal property for restriction of the splitting -/

namespace PhaseTwo.ABReview
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.Extension.ConstantRees CharTwo.Symbol
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CharP K 2]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {ι : L.Hom G}


/-- The symbol prescribed for a map into the Tate algebra is an equality
of actual symbols, on every homogeneous component and at its own order. -/
def HasSymbol (redL : L.Reductive) (f : G.FirstExt →ₐ[K] L.T)
    (r : G.FirstExt →ₐ[K] L.FirstExt) : Prop :=
  ∀ q, ∀ x ∈ G.FirstExtq q, ∃ h : f x ∈ L.F q,
    (Direct.maps redL).symbol (L.orderTerm (q : ℤ) (f x) ((L.orderAt_nat q).symm ▸ h)) = r x

/-- Transport to the graded algebra via the canonical splitting. -/
def residue (redL : L.Reductive) (f : G.FirstExt →ₐ[K] L.T) :
    G.FirstExt →ₐ[K] L.FirstExt :=
  (splitting redL).symm.toAlgHom.comp f

theorem residue_over (redL : L.Reductive) {f : G.FirstExt →ₐ[K] L.T}
    (hf : L.tateAction.Over G.extAction ι f) :
    L.extAction.Over G.extAction ι (residue redL f) := by
  apply AlgebraAction.over_action.mpr
  intro u b
  exact (AlgebraAction.equivariant_action.mp (splitting_spec redL).equivariant.backward u (f b)).trans
    (congrArg (splitting redL).symm (AlgebraAction.over_action.mp hf u b))

theorem lift_over (redL : L.Reductive) {r : G.FirstExt →ₐ[K] L.FirstExt}
    (hr : L.extAction.Over G.extAction ι r) :
    L.tateAction.Over G.extAction ι ((splitting redL).toAlgHom.comp r) := by
  apply AlgebraAction.over_action.mpr
  intro u b
  exact (AlgebraAction.equivariant_action.mp (splitting_spec redL).equivariant.forward u (r b)).trans
    (congrArg (splitting redL) (AlgebraAction.over_action.mp hr u b))

theorem HasSymbol.unique {redL : L.Reductive} {f : G.FirstExt →ₐ[K] L.T}
    {r s : G.FirstExt →ₐ[K] L.FirstExt} (h : HasSymbol redL f r)
    (h' : HasSymbol redL f s) : r = s := by
  apply AlgHom.ext
  intro x
  obtain ⟨S,hS⟩ := extInternal_decompose_nat x
  rw [← hS,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_,hr⟩ := h i _ (extInternal_proj_mem_FirstExtq i x)
  obtain ⟨_,hs⟩ := h' i _ (extInternal_proj_mem_FirstExtq i x)
  exact hr.symm.trans hs

variable (redL : L.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
include redG hι

/-- Every equivariant algebra map, without an a priori filtration condition,
has a graded symbol and is exactly its canonical lift. -/
theorem hasSymbol_residue {f : G.FirstExt →ₐ[K] L.T}
    (hf : L.tateAction.Over G.extAction ι f) :
    HasSymbol redL f (residue redL f) := by
  obtain ⟨_,_,_,_,_,h⟩ := theoremA_levi redL redG ι hι
  have hg := (h _ (residue_over redL hf)).1
  intro q x hx
  have hl := (splitting_spec redL).lifts q _ (hg q x hx)
  have e : splitting redL (residue redL f x) = f x := (splitting redL).apply_symm_apply _
  rw [e] at hl
  exact hl

/-- An L-equivariant map on cohomology admits a unique L-equivariant lift
to the Tate algebra with its prescribed symbols. -/
theorem unique_lift (r : G.FirstExt →ₐ[K] L.FirstExt) (hr : L.extAction.Over G.extAction ι r) :
    ∃! f : G.FirstExt →ₐ[K] L.T, L.tateAction.Over G.extAction ι f ∧ HasSymbol redL f r := by
  obtain ⟨_,_,_,_,_,h⟩ := theoremA_levi redL redG ι hι
  refine ⟨(splitting redL).toAlgHom.comp r, ⟨lift_over redL hr,?_⟩,?_⟩
  · exact fun q x hx => (splitting_spec redL).lifts q _ ((h r hr).1 q x hx)
  rintro f ⟨hf,hh⟩
  rw [hh.unique (hasSymbol_residue redL redG hι hf)]
  exact AlgHom.ext fun x => ((splitting redL).apply_symm_apply (f x)).symm

/-- Restriction of the canonical splitting is uniquely characterized among
all equivariant algebra maps by the ordinary Levi restriction on symbols. -/
theorem unique_restriction (f : G.FirstExt →ₐ[K] L.T) :
    (L.tateAction.Over G.extAction ι f ∧ HasSymbol redL f ι.pullExt) ↔
      f = ι.pullT.comp (splitting redG).toAlgHom := by
  have e : ι.pullT.comp (splitting redG).toAlgHom =
      (splitting redL).toAlgHom.comp ι.pullExt :=
    AlgHom.ext (splitting_levi redL redG ι hι)
  have hs : HasSymbol redL ((splitting redL).toAlgHom.comp ι.pullExt) ι.pullExt :=
    fun q x hx => (splitting_spec redL).lifts q _ (ι.pullExt_degree hx)
  rw [e]
  have h : L.tateAction.Over G.extAction ι ((splitting redL).toAlgHom.comp ι.pullExt) ∧
      HasSymbol redL ((splitting redL).toAlgHom.comp ι.pullExt) ι.pullExt :=
    ⟨lift_over redL ι.ext_over, hs⟩
  exact ⟨fun hf => (unique_lift redL redG hι _ ι.ext_over).unique hf h, fun hf => hf.symm ▸ h⟩


end
end PhaseTwo.ABReview
