import CharTwo.SymbolPuncture
import CharTwo.Vertex

/-!
# Intrinsic comparison from a dominant velocity family

This combines the finite-jet inversion calculation, the actual bar model,
leading coefficients along an arc, the finite-dimensional count on each
layer, and the two-column vertex argument. The hypotheses concern the
family, geometry away from zero, dimensions, and higher Čech cohomology
of its section ring. No lifting statement or conclusion about the global
kernel and cokernel is assumed.
-/

namespace CharTwo.AffineGroup
open Symbol MvPolynomial Vertex Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] (G : AffineGroup K A)

/-- Restriction to the puncture, as an algebra map over the ground field. -/
def restrictPoly : G.polyD.H →ₐ[K] ↥(Puncture G.polyD) where
  __ := Vertex.restrict G.polyD
  commutes' c := (IsScalarTower.algebraMap_apply K G.polyD.H ↥(Puncture G.polyD) c).symm

namespace Arc

variable {G} (c : G.Arc B) (smooth : G.Smooth) [IsReduced B]
  {r : ℕ} (det : c.Detect r)

/-- Detection in every degree follows from the high columns and a nonzero
velocity when high-degree detection has already been established. -/
theorem detect_all (det : c.Detect r) {i : G.Index}
    (hi : (c.family (G.coordLift i)).coeff 1 ≠ 0) (high : SectionHigh G.polyD) :
    c.Detect 0 := by
  let := c.nontrivial_puncture hi
  exact c.detect_of_restriction det
    (restriction_injective G.model.quadratic (high_iff_sectionHigh.mpr high))

theorem lower_range (inj : Function.Injective (Vertex.restrict G.polyD)) (x : Gr c.order) :
    ∃ y, Vertex.restrict G.polyD y = c.lower smooth det x := by
  refine gr_range (c.lower smooth det).toRingHom (Vertex.restrict G.polyD) ?_ x
  intro n t ht
  have eq := c.order_eq smooth (c.detect_of_restriction det inj)
  have ht' : t ∈ G.F n := by rw [eq]; exact ht
  obtain ⟨a, ha, rfl⟩ := mem_F.mp ht'
  exact ⟨_, (c.lower_symbol smooth det a ha).symm⟩

/-- Surjectivity of restriction follows directly from the lower map once
its kernel vanishes. -/
theorem restrict_bijective (inj : Function.Injective (Vertex.restrict G.polyD))
    (onto : Function.Surjective (c.lower smooth det)) :
    Function.Bijective G.restrictPoly := by
  refine ⟨inj, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := onto y
  exact c.lower_range smooth det inj x

/-- The canonical symbol map after resolving the puncture and vertex. -/
def compareOfLower (inj : Function.Injective (Vertex.restrict G.polyD))
    (bij : Function.Bijective (c.lower smooth det)) : G.SymbolIso smooth := by
  let i := AlgEquiv.ofBijective (changeFiltration K (W := G.F) (V := c.order) c.filtered)
    (changeFiltration_bijective _ (c.order_eq smooth (c.detect_of_restriction det inj)))
  let j := AlgEquiv.ofBijective (c.lower smooth det) bij
  let k := AlgEquiv.ofBijective G.restrictPoly (c.restrict_bijective smooth det inj bij.2)
  refine ⟨((i.trans j).trans k.symm).trans G.comparison.symm, ?_⟩
  intro n a ha
  apply G.comparison.injective
  change G.comparison (G.comparison.symm (k.symm (j (i _)))) = _
  rw [G.comparison.apply_symm_apply, G.initialClass_poly smooth a ha]
  apply k.injective
  rw [k.apply_symm_apply]
  exact (congrArg (c.lower smooth det) (changeFiltration_term (K := K)
    (W := G.F) (V := c.order) c.filtered (cls_mem_F ha))).trans
      (c.lower_symbol smooth det a ha)

variable [IsDomain B]

/-- The finite height count on the curve side and the punctured section
ring proves bijectivity without any vertex vanishing hypothesis. -/
theorem lower_bijective (inj : Function.Injective c.evaluate) {i : G.Index}
    (hi : (c.family (G.coordLift i)).coeff 1 ≠ 0) (L : Layers K (c.lower smooth det)) :
    Function.Bijective (c.lower smooth det) :=
  let il := c.lower_injective smooth det hi
  ⟨il, L.surjective (fun _ hx => c.separated inj hx) il⟩

/-- Reduction to the higher-column hypothesis and finite-dimensional layers. -/
def compare (inj : Function.Injective c.evaluate) {i : G.Index}
    (hi : (c.family (G.coordLift i)).coeff 1 ≠ 0) (L : Layers K (c.lower smooth det))
    (high : SectionHigh G.polyD) : G.SymbolIso smooth := by
  let := c.nontrivial_puncture hi
  exact c.compareOfLower smooth det
    (restriction_injective G.model.quadratic (high_iff_sectionHigh.mpr high))
    (c.lower_bijective smooth det inj hi L)

/-- A canonical admissible high-degree threshold constructed from dominance
and reducedness of the puncture. -/
def threshold (dom : Function.Injective c.coneVelocity) [IsReduced ↥(Puncture G.polyD)] : ℕ :=
  Classical.choose (c.detects_high dom)

omit [IsDomain B] in
theorem threshold_detect (dom : Function.Injective c.coneVelocity)
    [IsReduced ↥(Puncture G.polyD)] : c.Detect (c.threshold dom) :=
  Classical.choose_spec (c.detects_high dom)

def sectionMap (smooth : G.Smooth) (dom : Function.Injective c.coneVelocity)
    [IsReduced ↥(Puncture G.polyD)] : Gr c.order →ₐ[K] ↥(Puncture G.polyD) :=
  c.lower smooth (c.threshold_detect dom)

/-- The bridge to the bar cohomology ring. All comparisons so obtained are
identical, graded, natural under homomorphisms, and conjugation-equivariant. -/
def symbolIso (smooth : G.Smooth) (dom : Function.Injective c.coneVelocity)
    [IsReduced ↥(Puncture G.polyD)]
    (inj : Function.Injective c.evaluate) {i : G.Index}
    (hi : (c.family (G.coordLift i)).coeff 1 ≠ 0) (L : Layers K (c.sectionMap smooth dom))
    (high : SectionHigh G.polyD) : G.SymbolIso smooth :=
  c.compare smooth (c.threshold_detect dom) inj hi L high

/-- The sufficient higher vanishing condition also follows from a finite
homogeneous parameter basis on the section ring. -/
def symbolIsoOfParameters (smooth : G.Smooth) (dom : Function.Injective c.coneVelocity)
    [IsReduced ↥(Puncture G.polyD)] (inj : Function.Injective c.evaluate) {i : G.Index}
    (hi : (c.family (G.coordLift i)).coeff 1 ≠ 0) (L : Layers K (c.sectionMap smooth dom))
    {J : Finset G.Index} {β : Type} [Fintype β] (params : SectionParameters G.polyD J β) :
    G.SymbolIso smooth :=
  c.symbolIso smooth dom inj hi L
    (high_iff_sectionHigh.mp (high_of_parameters G.model.quadratic params))

end Arc
end
end CharTwo.AffineGroup
