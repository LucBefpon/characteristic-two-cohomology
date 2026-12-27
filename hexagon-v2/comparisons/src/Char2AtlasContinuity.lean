import Char2AtlasDiagonal

/-! Continuity from open regularity loci and a closed diagonal. -/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
  {L : Y → Subalgebra K E} {T : ι → Subalgebra K E} {c : ∀ i, Affine L (T i)}

theorem isOpen_regular (cover : ∀ y, ∃ i, y ∈ (c i).domain) (z : E) :
    IsOpen {y | z ∈ L y} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨i, p, rfl⟩ := cover y
  obtain ⟨b, a, hb, he⟩ := ((c i).localRing p z).mp hy
  exact ⟨(c i).basic b, fun _ h => (c i).fraction_mem he h,
    ((c i).basic b).isOpen, (c i).mem_basic.mpr hb⟩

variable [∀ y, IsLocalRing (L y)]

theorem Affine.basic_iff {B : Subalgebra K E} [IsFractionRing B E] (d : Affine L B)
    {b : B} (hb : (b : E) ≠ 0) (y : Y) :
    y ∈ d.basic b ↔ y ∈ d.domain ∧ (b : E)⁻¹ ∈ L y := by
  constructor
  · exact fun h => ⟨d.basic_le b h, d.fraction_mem (a := 1) (inv_mul_cancel₀ hb) h⟩
  rintro ⟨⟨p, rfl⟩, h⟩
  have hu : IsUnit (⟨b, d.base_mem p b⟩ : L (d.pt p)) :=
    isUnit_iff_exists_inv.mpr ⟨⟨_, h⟩, Subtype.ext (mul_inv_cancel₀ hb)⟩
  exact d.mem_basic.mpr fun ht =>
    IsLocalRing.notMem_maximalIdeal.mpr hu (((d.marked p).base b).choose_spec.mpr ht)

variable [PreirreducibleSpace Y] [∀ i, IsFractionRing (T i) E]
    [∀ i, Algebra.FiniteType K (T i)]

/-- The proof derives continuity. It does not require a continuous action as input. -/
theorem continuous_of_regular {S : Type} [TopologicalSpace S] (sep : ClosedDiagonal c)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) {f : S → Y}
    (h : ∀ z : E, IsOpen {x | z ∈ L (f x)}) : Continuous f := by
  have hopen (i : ι) : IsOpen (f ⁻¹' ((c i).domain : Set Y)) := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := T i)
    have he : f ⁻¹' ((c i).domain : Set Y) =
        ⋂ a ∈ s, {x | (a : E) ∈ L (f x)} := by
      ext x
      rw [Set.mem_preimage, SetLike.mem_coe, sep.chart_iff cover, Set.mem_iInter₂]
      refine ⟨fun ht a _ => ht a.property, fun hx => ?_⟩
      have hh : Algebra.adjoin K (s : Set (T i)) ≤ (L (f x)).comap (T i).val :=
        Algebra.adjoin_le fun a ha => hx a ha
      rw [hs] at hh
      exact fun a ha => hh (show (⟨a, ha⟩ : T i) ∈ (⊤ : Subalgebra K (T i)) from trivial)
    rw [he]
    exact isOpen_biInter_finset fun _ _ => h _
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨i, p, hp⟩ := cover (f x)
  have hp' : (c i).pt p ∈ (⟨U, hU⟩ : Opens Y) := hp.symm ▸ (show f x ∈ U from hx)
  obtain ⟨b, hb, hi⟩ := (c i).smaller hp'
  have he : f ⁻¹' ((c i).basic b : Set Y) =
      (f ⁻¹' ((c i).domain : Set Y)) ∩ {x | (b : E)⁻¹ ∈ L (f x)} :=
    Set.ext fun y => (c i).basic_iff (ne_zero_of_avoids hb) (f y)
  refine ⟨f ⁻¹' ((c i).basic b : Set Y), fun _ h' => hi h', ?_, ?_⟩
  · rw [he]
    exact (hopen i).inter (h _)
  · change f x ∈ (c i).basic b
    exact hp ▸ (c i).mem_basic.mpr hb

end
end Char2Atlas
