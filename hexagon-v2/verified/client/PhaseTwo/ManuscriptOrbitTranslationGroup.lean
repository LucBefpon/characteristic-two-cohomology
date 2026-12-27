import PhaseTwo.ManuscriptOrbitTranslationCriterion

/-!
# Corollary 8.9 on group orbit closures

Both ordinary orbit rings are the ranges of their ambient orbit
pullbacks. The canonical isomorphism to the quotient presentation
is `identify`. The normality assertion itself uses the quotient rings.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}
open CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Span

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {redY : Y.Reductive} {y : Null Y} {t : Y.Point R}
variable [Algebra.FiniteType K C] {red : G.Reductive} {x : Null G}

theorem cor_translations_group (red : G.Reductive) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hc : IsConj (expPoint redY y).val n)
    (he : π.point (expPoint redY y).val = (expPoint red x).val) :
    ∃ (U : Y.SubgroupEquations) (E : Subalgebra K A)
        (i : ordinary red x →ₐ[K] E) (q : E →ₐ[K] ordinary redY y),
      (∀ (R : Type) [CommRing R] [Algebra K R], U.points R = minus π F w R) ∧
      q.comp i = projection red redY he ∧
      Torsor π F w (fromOrbit redY y).rangeRestrict q ∧
      Function.Injective i ∧ i.toRingHom.Finite ∧
      (∀ a : E, ∃ b c : ordinary red x, c ≠ 0 ∧ a * i c = i b) ∧
      Torsor π F w (ambient redY y) (inclusion red redY π x y he) ∧
      (∀ {R : Type} [CommRing R] [Algebra K R] (z : Y.Point R),
        π.point z = 1 → (z ∈ U.points R ↔ OnClosure redY y (z * base R n))) ∧
      (∀ {R : Type} [CommRing R] [Algebra K R],
        (∀ z : Y.Point R, z ∈ SchemeCenter.points Y R → z^2 = 1 → π.point z = 1) →
        ∀ z : Y.Point R, z ∈ SchemeCenter.points Y R →
          (z ∈ U.points R ↔ OnClosure redY y (z * base R n))) ∧
      (Function.Bijective i ↔
        groupTangent (expPoint redY y).val ⊓ π.tangent.ker = tangent U) ∧
      (IsIntegrallyClosed (GroupCoord red x) ↔ IsIntegrallyClosed (GroupCoord redY y) ∧
        groupTangent (expPoint redY y).val ⊓ π.tangent.ker = tangent U) := by
  let m : Mark red redY π x y F w := ⟨hπ,d,n,hn,hi,ho,hc,he⟩
  have hinj := birational_injective red redY he hπ
  exact ⟨m.equations,intermediate red redY π x y,birational red redY he hπ,
    quotientIncl (fiber red π x).incl (ordinary redY y),fun _ _ _ => rfl,
    factorization red redY he hπ,m.ordinary,hinj,birational_finite red redY he hπ,
    birational_fractions red redY he hπ,normalized_torsor red redY hπ d hn hi ho hc he,
    fun _ hk => m.stabilizes hk,fun hker _ hz => m.full_stabilizer hker hz,
    (and_iff_right hinj).trans m.tangent_criterion,m.normal_criterion⟩

end PhaseTwo.ManuscriptOrbit.Translation
