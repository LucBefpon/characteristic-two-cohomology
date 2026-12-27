import PhaseTwo.ManuscriptOrbitLieLongest

/-!
# Corollary 8.9 on Lie orbit closures

The source and target of the ordinary map use the images of orbit
pullback. The ambient tangent calculation and normality use the
quotient coordinate rings through the canonical isomorphism `identify`.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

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


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open _root_.PhaseTwo.ManuscriptOrbit.Translation (quotientIncl quotient_iff
  quotientIncl_iff quotientIncl_injective)
open _root_.PhaseTwo.Span

theorem cor_translations_lie (red : G.Reductive) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hc : IsConj (expPoint redY y).val n) (he : lieImage π y = x) :
    ∃ (E : Subalgebra K A) (i : ordinary red x →ₐ[K] E) (q : E →ₐ[K] ordinary redY y),
      (∀ v : Y.lie, v ∈ minus π F w ↔ step v ∈ Translation.minus π F w (Trunc K 2)) ∧
      q.comp i = projection red redY he ∧
      Torsor (minus π F w) (pull redY y).rangeRestrict q ∧
      Function.Injective i ∧ i.toRingHom.Finite ∧
      (∀ a : E, ∃ b c : ordinary red x, c ≠ 0 ∧ a * i c = i b) ∧
      Torsor (minus π F w) (ambient redY y) (inclusion red redY he) ∧
      (∀ {R : Type} [CommRing R] [Algebra K R] (u : Module.Dual K Y.lie →ₗ[K] R),
        VerticalPoint π u →
          (first (minus π F w) u ↔ OnClosure redY y (obs redY y (atMark redY y R) + u))) ∧
      (KillsCenterTwo π → ∀ {R : Type} [CommRing R] [Algebra K R]
          (u : Module.Dual K Y.lie →ₗ[K] R), (∀ l, coeff u l ∈ adCenter Y) →
        (first (minus π F w) u ↔
          ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S) (h : Y.Point S),
            ∃ g : Y.Point S, values (pos redY y g) = values (pos redY y h) + e.toLinearMap.comp u)) ∧
      (Function.Bijective i ↔
        (lieDifferential redY y).range ⊓ π.tangent.ker = minus π F w) ∧
      (IsIntegrallyClosed (Coord x.property) ↔ IsIntegrallyClosed (Coord y.property) ∧
        (lieDifferential redY y).range ⊓ π.tangent.ker = minus π F w) := by
  let m : Mark red redY π x y F w := ⟨hπ,d,n,hn,hi,ho,hc,he⟩
  have hinj := birational_injective red redY he hπ
  exact ⟨intermediate red redY π x y,birational red redY he hπ,
    quotientIncl (fiber red π x).incl (ordinary redY y),fun _ => step_minus,
    factorization red redY he hπ,m.ordinary_torsor,hinj,birational_finite red redY he hπ,
    birational_fractions red redY he hπ,m.normalized_torsor,fun _ hk => m.stabilizes hk,
    fun hker _ _ _ _ hz => m.full_orbit hker hz,
    (and_iff_right hinj).trans m.tangent_criterion,m.normal_criterion⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
