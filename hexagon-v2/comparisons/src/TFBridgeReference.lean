import TFBridgeOpen
import SpinAllRanks

/-!
# Any open label of the verified orthogonal reference orbit

This application uses the independent rank-ideal proof. It does not use
a claim that a particular Borel makes a given signed normalizer open.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.AffineGroup.Representation CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {n r : ℕ} {alt : Bool} {π : G.Hom (special K n alt)}
    {a : Axis π} {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P}

attribute [local instance] special_finite

theorem any_reference (e : Identification a) (hs : Semisimple G)
    (hc : SimplyConnected G) (hp : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (y : Null G)
    (href : (SpinComparison.natural K n alt).coneMatrix (basis K n alt)
      ((coneEval y.val y.property).comp π.pullN) = SO.reference alt n r K)
    (d : F.Data) {g : G.Point K} (hw : F.Implements g w.toLinearMap)
    (ho : OpenCell F (expPoint hs.reductive y).val g) :
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
      (SchemeKernel.equations π).ideal := by
  have hn : 0 < n := by omega
  have h₂ : alt = true → 2 ≤ n := by
    intro h
    obtain ⟨s,hs'⟩ := he h
    omega
  have redS := Direct.reductive K hn h₂
  have h := Direct.full K n alt
  have hI := orbit_above hs.reductive redS hp (coneEval y.val y.property) href h hl hr he
    (e.rank_torsor hs hc hp redS h hr).cover.injective (e.normal hs hc hp redS h hl hr he).1
  exact open_image a hs hc redS hp d y (rankIdeal K n r alt) hI hw ho

/-- One actual lift of the reference matrix, with a nonvacuous open-cell
test on *every* flag and the result for *every* label passing that test. -/
def ReferenceImage (e : Identification a) (red : G.Reductive) (r : ℕ) : Prop :=
  ∃ y : Null G, (SpinComparison.natural K n alt).coneMatrix (basis K n alt)
      ((coneEval y.val y.property).comp π.pullN) = SO.reference alt n r K ∧
    Ideal.map π.pullN (rankIdeal K n r alt) = RingHom.ker (pull red y).toRingHom ∧
    ∀ (F : G.Flag) (d : F.Data),
      (∃ (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
        F.Implements g w.toLinearMap ∧ g⁻¹ = g ∧ WeylInvolution d w ∧
        OpenAt F g ∧ IsConj (expPoint red y).val g ∧ OpenCell F (expPoint red y).val g) ∧
      ∀ (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
        F.Implements g w.toLinearMap → OpenCell F (expPoint red y).val g →
        RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
          (SchemeKernel.equations π).ideal ∧
        LieTranslation.minus π F w = π.tangent.ker ∧
        (∀ (S : Type) [CommRing S] [Algebra K S],
          Translation.minus π F w S = (π.point (R := S)).ker) ∧
        ∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S),
          x ∈ Translation.minus π F w S ↔ ∃! s : S, s^2 = 1 ∧
            (e.equiv S x).val = algebraMap S (Clifford.algebra n alt S) s

theorem reference_image (e : Identification a) (hs : Semisimple G)
    (hc : SimplyConnected G) (hp : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ReferenceImage e hs.reductive r := by
  have h₂ : alt = true → 2 ≤ n := by
    intro h
    obtain ⟨s,hs'⟩ := he h
    omega
  have redS := Direct.reductive K (by omega : 0 < n) h₂
  obtain ⟨y,hy,hI⟩ := e.reference_orbit hs hc hp redS (Direct.full K n alt) hl hr he
  refine ⟨y,hy,hI,fun F d => ⟨?_,?_⟩⟩
  · obtain ⟨g,hg,hi,ho,w,hw,_⟩ := exists_open_normalizer hs.reductive d _
      (expPoint hs.reductive y).property
    refine ⟨g,w,hw,hi,weyl_of_normalizer hs.reductive d hw hi,ho,hg,
      1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨hg,ho⟩
  intro g w hw ho
  have h := open_image a hs hc redS hp d y (rankIdeal K n r alt) hI hw ho
  exact ⟨h,(lie_iff w a).mpr h,(minus_eq_iff π w).mpr h,fun S _ _ x => scalar_test w e h x⟩

#print axioms any_reference
#print axioms reference_image
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
