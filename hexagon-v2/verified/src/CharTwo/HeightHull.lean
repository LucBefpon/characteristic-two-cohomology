import CharTwo.HeightProduct

/-! # The height-graded comparison and its precise surjectivity criterion -/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} [Infinite K] {d : F.Data} {X : G.AlgebraAction B}
  {e : B →ₐ[K] K}

namespace Peaks
variable (p : d.Peaks X e)

theorem hull_leading (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) :
    p.hull (d.leading X m x hx) = p.top m ⟨x,hx⟩ :=
  p.hull_term m _

theorem hull_component (m : ℤ) (z : d.GrW X) (i : d.Λ) :
    (p.hull ((d.heightFiltration X).component m z)).val.coeff i =
      if d.height i.val = m then (p.hull z).val.coeff i else 0 := by
  induction z using (d.heightFiltration X).induction with
  | zero => rw [map_zero, map_zero]; split <;> rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      hx, hy]
    split <;> simp only [add_zero]
  | hom n x =>
    by_cases he : m = n
    · subst n
      rw [Increasing.component_term]
      erw [p.hull_term m x, p.top_coeff m x]
      split <;> rfl
    · rw [Increasing.component_other _ he, map_zero]
      split
      · next hi =>
        erw [p.hull_term n x, p.top_coeff n x, ite_eq_right (show d.height i.val ≠ n from hi.symm ▸ he)]
        rfl
      · rfl

theorem hull_injective : Function.Injective p.hull := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply (d.heightFiltration X).component_ext
  intro m
  rw [map_zero]
  obtain ⟨x,hx⟩ := (d.heightFiltration X).component_mem m z
  rw [← hx]
  apply ((d.heightFiltration X).term_zero_iff x).mpr
  apply (p.top_zero m x).mp
  erw [← p.hull_term, hx]
  apply d.cartan_ext
  intro i
  rw [p.hull_component, hz]
  split <;> rfl

theorem hull_grade (m : ℤ) (z : d.GrW X) :
    p.hull z ∈ d.cartanPiece d.height m ↔ z ∈ (d.heightFiltration X).grade m := by
  constructor
  · intro h
    apply (d.heightFiltration X).mem_grade_iff.mpr
    apply p.hull_injective
    apply d.cartan_ext
    intro i
    rw [p.hull_component]
    split
    · rfl
    · next hi => exact (h i hi).symm
  · rintro ⟨x,rfl⟩
    erw [p.hull_term]
    exact p.top_mem m x

/-- Every row is filled, separately at each integer height. -/
def Full : Prop := ∀ m, Function.Surjective (p.rows m)

theorem top_image (full : p.Full) {m : ℤ} (z : d.Cartan) (hz : z ∈ d.cartanPiece d.height m) :
    ∃ x, p.top m x = z := by
  obtain ⟨x,hx⟩ := full m (fun i => d.cartanFamily.component i.val z)
  refine ⟨x, d.cartan_ext fun i => ?_⟩
  by_cases he : d.height i.val = m
  · let j : p.expansion.row m := ⟨i,p.expansion.mem_row.mpr he⟩
    exact (p.top_row m x j).trans (congrArg Subtype.val (congrFun hx j))
  · exact (p.top_mem m x i he).trans (hz i he).symm

theorem hull_surjective (full : p.Full) : Function.Surjective p.hull := by
  intro z
  induction z using d.cartanFamily.induction with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add _ _ _⟩
  | hom i f =>
    have he : d.cartanFamily.incl i f ∈ d.cartanPiece d.height (d.height i.val) := by
      intro j hj
      rw [IndexedAlgebra.incl_val, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (show j ≠ i from fun h => hj (h ▸ rfl))]
    obtain ⟨x,hx⟩ := p.top_image full _ he
    exact ⟨(d.heightFiltration X).term _ x, (p.hull_term _ _).trans hx⟩

/-- The isomorphism in Theorem B with the specified action and height. -/
def heightIso (full : p.Full) : d.HeightIso X where
  equiv := AlgEquiv.ofBijective p.hull ⟨p.hull_injective,p.hull_surjective full⟩
  height := p.hull_grade
  action m x hx g i y := by
    change (p.hull (d.leading X m _ _)).val.coeff i y =
      (p.hull (d.leading X m _ _)).val.coeff i (g⁻¹*y)
    rw [p.hull_leading, p.hull_leading]
    exact p.top_act m ⟨x,hx⟩ g i y

theorem heightIso_apply (full : p.Full) (z : d.GrW X) :
    (p.heightIso full).equiv z = p.hull z := rfl

end Peaks
end
end CharTwo.AffineGroup.Flag.Data
