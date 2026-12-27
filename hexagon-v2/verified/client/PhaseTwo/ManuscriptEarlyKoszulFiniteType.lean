import PhaseTwo.ManuscriptEarlyKoszulLabel

/-! # Noetherianity in the extra color -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem generated_family (E : IndexedAlgebra K A (Label I))
    (hf : ∀ z, Module.Finite K (E.space z))
    (zero : E.space 0 = Submodule.span K {1})
    (pos : ∀ z, ∀ x ∈ E.space z, x ≠ 0 → 0 ≤ z.1)
    (mul : ∀ z w, 0 ≤ z.1 → 0 ≤ w.1 → E.space (z+w) = E.space z * E.space w) :
    Algebra.FiniteType K E.sums := by
  let (z : Label I) : Module.Finite K (E.space z) := hf z
  let B (i : Option I) := Module.finBasis K (E.space (place i))
  let T := Finset.univ.biUnion fun i : Option I =>
    Finset.univ.image fun j => E.incl (place i) (B i j)
  let U := Algebra.adjoin K (T : Set E.sums)
  have hgen (i : Option I) (x : E.space (place i)) : E.incl (place i) x ∈ U := by
    rw [← (B i).sum_repr x,map_sum]
    apply U.sum_mem
    intro j _
    rw [map_smul]
    exact U.smul_mem (Algebra.subset_adjoin (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)) _
  have h (z : Label I) (x : E.space z) : E.incl z x ∈ U := by
    revert x
    refine (measure count).wf.induction z (C := fun z => ∀ x, E.incl z x ∈ U) ?_
    · intro z ih x
      by_cases hx : x.val = 0
      · rw [show x = 0 from Subtype.ext hx,map_zero];exact U.zero_mem
      by_cases hz : z = 0
      · subst z
        obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (zero.le x.property)
        rw [show x = c • (⟨1,E.one⟩ : E.space 0) from Subtype.ext hc.symm,
          map_smul,E.incl_unit]
        exact U.smul_mem U.one_mem c
      obtain ⟨i,w,rfl,hw,hl⟩ := place_decompose z (pos z _ x.property hx) hz
      exact piece_closed E U _ _ (hgen i) (ih w hl) (mul _ _ (place_nonneg i) hw) x
  refine ⟨T,eq_top_iff.mpr ?_⟩
  intro y _
  exact E.induction (P := fun z => z ∈ U) y U.zero_mem (fun _ _ => U.add_mem) h

theorem Series.finiteType (S : Series d R) (q : d.SectionData)
    (red : G.Reductive) (hμ : d.Dominant μ) : Algebra.FiniteType K (S.family q μ).sums := by
  apply generated_family _ (S.family_finite q μ) _ (fun _ _ => family_pos)
    (fun _ _ => family_mul red hμ)
  change S.twist q ((0:ℕ) • direction d μ) 0 = _
  rw [zero_smul,S.twist_zero q,R.reg_apply,R.zero]

end
end PhaseTwo.Manuscript.Koszul
