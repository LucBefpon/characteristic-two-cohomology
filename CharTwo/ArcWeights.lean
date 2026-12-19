import CharTwo.ArcDensity

/-!
# From the two-sided calculation to the two rank lower bounds

All section and finiteness conditions used here are derived from the
ordinary rows. The enlargement of the height by a central term is
removed on passage to the two untwisted algebras.
-/
namespace CharTwo.AffineGroup
open Symbol Vertex
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

section
variable [Infinite K] {e : d.Expansion} (b : TwoSided e.doubled)

include b in
theorem TwoSided.finite_sections : d.FiniteSections := by
  intro i
  have hi := (Int.toNat_of_nonneg (d.height_nonneg i)).symm
  exact b.finite (d.height i.val).toNat ⟨i,e.mem_row.mpr hi⟩

include b in
theorem TwoSided.has_sections : d.HasSections := by
  intro i
  have hi := (Int.toNat_of_nonneg (d.height_nonneg i)).symm
  let f := b.sectionAt (d.height i.val).toNat ⟨i,e.mem_row.mpr hi⟩
  exact ⟨f.f,f.norm⟩

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  (s : G.Smooth) (c : G.Arc K) {e : d.Expansion}

theorem square_roots (K : Type) [Field K] [IsAlgClosed K] (x : K) : ∃ z, z^2 = x :=
  IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)

namespace Arc
abbrev tateRoot := (G.involutionAction s).orbitRoot c.involution (G.evalTFirst s) s
abbrev cupRoot := (G.coneAction s).orbitRoot c.coneVelocity (G.evalHFirst s) s

theorem tateRoot_eq (x : Untwist K G.T) :
    c.tateRoot s x ^ 2 = c.pullTate s (Untwist.val x) :=
  AlgebraAction.orbitRoot_sq _ _ _ _ _

theorem cupRoot_eq (x : Untwist K G.H) :
    c.cupRoot s x ^ 2 = c.pullCup s (Untwist.val x) :=
  AlgebraAction.orbitRoot_sq _ _ _ _ _

theorem tateRoot_act (g : G.Point K) (x : Untwist K G.T) :
    c.tateRoot s ((G.tateUntwist s).act g x) = G.regularL g (c.tateRoot s x) :=
  (G.involutionAction s).orbitRoot_act _ (G.evalTFirst s) s _ _ (G.evalT_rational s) g x

theorem cupRoot_act (g : G.Point K) (x : Untwist K G.H) :
    c.cupRoot s ((G.cupUntwist s).act g x) = G.regularL g (c.cupRoot s x) :=
  (G.coneAction s).orbitRoot_act _ (G.evalHFirst s) s _ _ (G.evalH_rational s) g x

theorem tate_lower (p : d.Peaks (G.tateUntwist s) (G.ε.comp (c.tateRoot s)))
    {b : TwoSided e.doubled} (hb : b.At (c.specialize 1)) : p.LowerBound := by
  let := s.reduced
  have hi := (G.involutionAction s).orbitRoot_injective _ (G.evalTFirst s) s
    (c.tate_injective s hb)
  let u : d.boundedWeights.Split G.regularL := d.regular_split
  apply p.lower_of_layers b.finite_sections hi (c.tateRoot_act s) u
  intro n
  refine ⟨b.source n,fun x hx => ?_,(hb.size (square_roots K) (c.specialize_inv 1) n).2⟩
  rw [c.tateRoot_eq, Untwist.val_of]
  exact c.tate_level s b u hx

variable [IsDomain A] [IsReduced ↥(Puncture G.polyD)]
  {B : BigCell d.boundedWeights} {o : BigCell.Opposition e.doubled}
  (D : B.Ordinary o) (h : B.TestOrbit c) (high : SectionHigh G.polyD)

include s D h high in
theorem vertex_bijective : Function.Bijective G.restrictPoly := by
  let := c.puncture_domain h.tangent h.dense.dominant
  exact c.orbit.restrict_bijective s (c.orbit.threshold_detect h.dense.dominant)
    (Vertex.restriction_injective G.model.quadratic (high_iff_sectionHigh.mpr high))
    (D.section_bijective h s (square_roots K)).2

def sectionEquiv (bv : Function.Bijective G.restrictPoly) : G.H ≃ₐ[K] ↥(Puncture G.polyD) :=
  G.comparison.trans (AlgEquiv.ofBijective G.restrictPoly bv)

omit [IsReduced ↥(Puncture G.polyD)] in
theorem pullCup_sections (bv : Function.Bijective G.restrictPoly) (ht : c.tangent ≠ 0) (x : G.H) :
    c.pullCup s x = c.evSections ht (sectionEquiv bv x) :=
  (c.pullCup_compare s x).trans (c.evSections_restrict ht _).symm

include h in
theorem cup_injective (bv : Function.Bijective G.restrictPoly) :
    Function.Injective (c.pullCup s) := by
  intro x y hxy
  rw [c.pullCup_sections s bv h.tangent, c.pullCup_sections s bv h.tangent] at hxy
  exact (sectionEquiv bv).injective (c.evSections_injective h.tangent h.dense.dominant hxy)

include D h in
theorem cup_lower (p : d.Peaks (G.cupUntwist s) (G.ε.comp (c.cupRoot s)))
    (bv : Function.Bijective G.restrictPoly) : p.LowerBound := by
  have hi := (G.coneAction s).orbitRoot_injective _ (G.evalHFirst s) s (c.cup_injective s h bv)
  apply p.lower_of_layers D.twoSided.finite_sections hi (c.cupRoot_act s) B.split
  let k := (sectionEquiv bv).toLinearEquiv
  intro n
  let U := c.target h.tangent B.split n
  refine ⟨U.map k.symm.toLinearMap,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [c.cupRoot_eq, Untwist.val_of, c.pullCup_sections s bv h.tangent]
    change c.evSections h.tangent (k (k.symm x)) ∈ _
    rw [k.apply_symm_apply]
    exact hx
  · exact (k.symm.submoduleMap U).finrank_eq.symm.trans (D.target_size h s (square_roots K) n)

end Arc
end
end CharTwo.AffineGroup
