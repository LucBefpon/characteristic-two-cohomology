import CharTwo.SymbolOrbitVelocity
import CharTwo.SymbolSectionExtension

/-!
# Evaluation of punctured sections on a conjugated velocity

A nonzero tangent vector gives an actual algebra homomorphism from the
equalizer of localized cohomology to the coordinate ring of the group.
For a dense velocity orbit and a reduced puncture it is injective. On the
image of the lower map it computes the initial coefficient of the
conjugated curve, including in undetected low degrees.
-/

namespace CharTwo.AffineGroup.Arc
open Symbol Polynomial Vertex
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  (c : G.Arc K)

theorem velocity_conjugate (g : G.Point K) (x : G.Adic) :
    c.orbit.velocity ((conjugate g).pullAdic x) = leftPull g (c.orbit.velocity x) := by
  induction x using gr_induction (adic G.m) with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hom n x hx =>
    rw [Hom.pullAdic_term, Curve.velocity_term, Curve.velocity_term, c.orbit_conjugate]
    exact coeff_map _ _

variable [CharP K 2] [Algebra.FiniteType K A]

theorem derivative_conjugate (g : G.Point K) (p : G.Q) :
    c.orbit.derivative ((conjugate g).pullQ p) = leftPull g (c.orbit.derivative p) := by
  have he := DFunLike.congr_fun (conjugate g).fromPolynomial_natural p
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at he
  rw [derivative, AlgHom.comp_apply, ← he, c.velocity_conjugate]
  rfl

variable [IsReduced A]

theorem polyEv_conjugate (g : G.Point K) (x : G.polyD.H) :
    c.orbit.polyEv (G.polyD.map G.polyD (conjugate g).pullQ (conjugate g).pullQ_d x) =
      leftPull g (c.orbit.polyEv x) := by
  obtain ⟨z, rfl⟩ := G.polyD.cls_surjective x
  rw [Differential.map_cls, polyEv_cls, polyEv_cls]
  exact c.derivative_conjugate g z.val

/-- Evaluation on punctured sections, before any vertex theorem. -/
def evSections (ht : c.tangent ≠ 0) : ↥(Puncture G.polyD) →ₐ[K] A :=
  SectionPull.pull (squareClass G.polyD) c.orbit.polyEv (c.coordinate_cover ht)

theorem evSections_restrict (ht : c.tangent ≠ 0) (x : G.polyD.H) :
    c.evSections ht (Vertex.restrict G.polyD x) = c.orbit.polyEv x :=
  SectionPull.pull_res _ _ _ _

theorem evSections_injective (ht : c.tangent ≠ 0) (dom : Function.Injective c.orbit.coneVelocity)
    [IsReduced ↥(Puncture G.polyD)] : Function.Injective (c.evSections ht) := by
  apply SectionPull.pull_injective
  intro x hx
  have he : G.polyD.eval x = 0 := dom (hx.trans (map_zero _).symm)
  exact (IsNilpotent.map ((G.polyD.eval_eq_zero_iff x).mp he) (Vertex.restrict G.polyD)).eq_zero

theorem evSections_lower (ht : c.tangent ≠ 0) (smooth : G.Smooth) {r : ℕ}
    (det : c.orbit.Detect r) {q : ℕ} {x : G.T} (hx : x ∈ c.orbit.order q) :
    c.evSections ht (c.orbit.lower smooth det (term c.orbit.order q x hx)) =
      (c.orbit.evaluate x).coeff q := by
  apply SectionPull.pull_eq
  intro i
  obtain ⟨u, _, hu, he⟩ := c.orbit.lower_rep smooth det hx i
  exact ⟨r, u, hu, he⟩

theorem evSections_sectionMap (ht : c.tangent ≠ 0) (smooth : G.Smooth)
    (dom : Function.Injective c.orbit.coneVelocity) [IsReduced ↥(Puncture G.polyD)]
    {q : ℕ} {x : G.T} (hx : x ∈ c.orbit.order q) :
    c.evSections ht (c.orbit.sectionMap smooth dom (term c.orbit.order q x hx)) =
      (c.orbit.evaluate x).coeff q :=
  c.evSections_lower ht smooth (c.orbit.threshold_detect dom) hx

/-- If the first-order orbit is dominant, reducedness of the puncture alone
makes it integral and gives an embedding in the group coordinate ring. -/
theorem puncture_domain [IsDomain A] (ht : c.tangent ≠ 0)
    (dom : Function.Injective c.orbit.coneVelocity) [IsReduced ↥(Puncture G.polyD)] :
    IsDomain ↥(Puncture G.polyD) :=
  Function.Injective.isDomain (c.evSections ht) (c.evSections_injective ht dom)

end
end CharTwo.AffineGroup.Arc
