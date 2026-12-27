import CharTwo.VertexRestriction

/-!
# From the error columns to an isomorphism of rings

The degree-zero kernel endpoint uses only that the section ring is
nonzero. Its negative-degree cokernel endpoint is isolated as
`NoNegative`. All sums needed to pass from homogeneous elements to the
whole section ring are proved finite using finite Laurent supports.
-/

noncomputable section
namespace CharTwo.Vertex

open Cover MvPolynomial

set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] [DecidableEq ι]
    {D : Differential K (Poly ι K)}

/-- The negative-degree endpoint of the cokernel calculation. -/
def NoNegative (D : Differential K (Poly ι K)) : Prop :=
  ∀ q : ℤ, q < 0 → ∀ y : Puncture D, SectionHom D q y → y = 0

theorem SectionHom.zero (D : Differential K (Poly ι K)) (q : ℤ) :
    SectionHom D q 0 := fun _ => localHom_zero _ _ _

theorem SectionHom.global {q : ℤ} {z : D.cycles} (hz : Hom q z.val) :
    SectionHom D q (restrict D (D.cls z)) := fun _ => localHom_global D _ hz

theorem constant_detect [Nontrivial ↥(Puncture D)] {z : D.cycles}
    (hz : Hom 0 z.val) (he : restrict D (D.cls z) = 0) : D.cls z = 0 := by
  let a : K := z.val.coeff 0
  have h : z = algebraMap K D.cycles a := by
    apply Subtype.ext
    rw [hz.constant, C_eq_algebraMap]
    rfl
  by_cases ha : a = 0
  · rw [h, ha, map_zero, map_zero]
  have hu : IsUnit z := h.symm ▸ (isUnit_iff_ne_zero.mpr ha).map (algebraMap K D.cycles)
  exact ((hu.map D.cls).map (restrict D)).ne_zero he |>.elim

variable [Fintype ι]

omit [DecidableEq ι] in
theorem project_global (h : Quadratic D) (s : Finset ι) (q : ℤ) (z : D.cycles) :
    project h s q (localize D s (D.cls z)) =
      localize D s (D.cls ⟨component q z.val,h.component_cycle q z⟩) := by
  have hp := (rep_global D s z).project h q
  rw [part_frac, add_zero, map_zero, Nat.cast_zero, add_zero] at hp
  exact hp.unique (rep_global D s ⟨component q z.val,h.component_cycle q z⟩)

/-- Homogeneous projection on the ring of compatible local sections. -/
def sectionPart (h : Quadratic D) (q : ℤ) (y : Puncture D) : Puncture D :=
  ⟨fun i => project h {i} q (y.val i), by
    intro i j
    rw [← project_change, ← project_change, compatible _ y i j]⟩

theorem sectionPart_hom (h : Quadratic D) (q : ℤ) (y : Puncture D) :
    SectionHom D q (sectionPart h q y) := fun _ => project_hom _ _ _ _

theorem sectionPart_global (h : Quadratic D) (q : ℤ) (z : D.cycles) :
    sectionPart h q (restrict D (D.cls z)) =
      restrict D (D.cls ⟨component q z.val,h.component_cycle q z⟩) :=
  Subtype.ext (funext fun i => project_global h {i} q z)

theorem sectionPart_zero (h : Quadratic D) (q : ℤ) : sectionPart h q 0 = 0 :=
  Subtype.ext (funext fun i => map_zero (project h {i} q))

/-- Every section is a finite sum of homogeneous sections, even before
any positivity, finiteness over cohomology, or vanishing hypothesis. -/
theorem sections_sum (h : Quadratic D) (y : Puncture D) :
    ∃ T : Finset ℤ, ∑ q ∈ T, sectionPart h q y = y := by
  classical
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun i => rep_of_local D (y.val i))
  let T := Finset.univ.biUnion (fun i : ι =>
    (f i).support.image (fun e : ι → ℤ => ∑ j, e j))
  refine ⟨T,?_⟩
  apply Subtype.ext
  change (Puncture D).val (∑ q ∈ T, sectionPart h q y) = y.val
  rw [map_sum]
  funext i
  rw [Finset.sum_apply]
  have he : ∑ q ∈ T, part q (f i) = f i :=
    sum_part _ (fun e he => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨e,Finsupp.mem_support_iff.mpr he,rfl⟩⟩)
  have hr := Rep.sum T (a := fun q => part q (f i))
    (b := fun q => project h {i} q (y.val i)) (fun q _ => (hf i).project h q)
  rw [he] at hr
  exact hr.unique (hf i)

theorem restriction_injective [Nontrivial ↥(Puncture D)] (h : Quadratic D)
    (hu : HighColumns D) : Function.Injective (restrict D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨z,rfl⟩ := D.cls_surjective a
  rw [← h.sum_cls z]
  apply Finset.sum_eq_zero
  intro n _
  have he := sectionPart_global h (n : ℤ) z
  rw [ha,sectionPart_zero] at he
  by_cases hn : n = 0
  · subst n
    exact constant_detect (component_hom 0 _) he.symm
  exact ((two_columns h hu).1 n (by omega)).detect (component_hom _ _) he.symm

theorem homogeneous_extension (h : Quadratic D) (hu : HighColumns D)
    (hneg : NoNegative D) {q : ℤ} {y : Puncture D} (hy : SectionHom D q y) :
    ∃ z : D.cycles, Hom q z.val ∧ restrict D (D.cls z) = y := by
  by_cases hn : q < 0
  · exact ⟨0,hom_zero _,by rw [hneg q hn y hy,map_zero,map_zero]⟩
  exact ((two_columns h hu).2 q (by omega)).extend hy

theorem restriction_surjective (h : Quadratic D) (hu : HighColumns D)
    (hneg : NoNegative D) : Function.Surjective (restrict D) := by
  intro y
  obtain ⟨T,hT⟩ := sections_sum h y
  have hm (q : ℤ) : sectionPart h q y ∈ (restrict D).range := by
    obtain ⟨z,_,hz⟩ := homogeneous_extension h hu hneg (sectionPart_hom h q y)
    exact ⟨D.cls z,hz⟩
  have hy : y ∈ (restrict D).range := by
    rw [← hT]
    exact (restrict D).range.sum_mem (fun q _ => hm q)
  exact hy

/-- The vertex proposition with exactly the two geometric vanishing
inputs separated from the nonempty-puncture condition. -/
theorem vertex [Nontrivial ↥(Puncture D)] (h : Quadratic D) (hu : HighColumns D)
    (hneg : NoNegative D) : Function.Bijective (restrict D) :=
  ⟨restriction_injective h hu,restriction_surjective h hu hneg⟩

/-- Restriction is an isomorphism over the cohomology ring. -/
def restrictionEquiv [Nontrivial ↥(Puncture D)] (h : Quadratic D) (hu : HighColumns D)
    (hneg : NoNegative D) : D.H ≃ₐ[D.H] ↥(Puncture D) :=
  AlgEquiv.ofBijective (Algebra.ofId D.H ↥(Puncture D)) (vertex h hu hneg)

theorem restrictionEquiv_apply [Nontrivial ↥(Puncture D)] (h : Quadratic D)
    (hu : HighColumns D) (hneg : NoNegative D) (x : D.H) :
    restrictionEquiv h hu hneg x = restrict D x := rfl

/-- The isomorphism identifies each integer graded component. -/
theorem restriction_graded [Nontrivial ↥(Puncture D)] (h : Quadratic D)
    (hu : HighColumns D) (hneg : NoNegative D) (q : ℤ) (x : D.H) :
    SectionHom D q (restrict D x) ↔ ∃ z : D.cycles, Hom q z.val ∧ D.cls z = x := by
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := homogeneous_extension h hu hneg hx
    exact ⟨z,hz,restriction_injective h hu he⟩
  rintro ⟨z,hz,rfl⟩
  exact SectionHom.global hz

theorem restriction_piece [Nontrivial ↥(Puncture D)] (h : Quadratic D)
    (hu : HighColumns D) (hneg : NoNegative D) (n : ℕ) (x : D.H) :
    SectionHom D n (restrict D x) ↔ x ∈ D.piece (homogeneousSubmodule ι K n) := by
  rw [restriction_graded h hu hneg, D.mem_piece]
  simp only [hom_nat, mem_homogeneousSubmodule]

end CharTwo.Vertex
