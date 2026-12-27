import PhaseTwo.ManuscriptOrbitTranslationBirational
import PhaseTwo.ManuscriptOrbitTranslationTorsor

/-!
# The group side of Corollary 8.9 before normalization

The quotient by central translations is finite over the reduced target
and every element of its ring has an explicit lower denominator.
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

open CharTwo.OrbitOpen
variable {P : Type} [CommRing P] [Algebra K P] [IsAlgClosed K]
    {L : Subalgebra K A} {φ : A →ₐ[K] L} {f : P →ₐ[K] L}

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {x : Null G} {y : Null Y}

include x y in
theorem ordinary_torsor (red : G.Reductive) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hc : IsConj (expPoint redY y).val n)
    (he : π.point (expPoint redY y).val = (expPoint red x).val) :
    Torsor π F w (fromOrbit redY y).rangeRestrict
      (quotientIncl (fiber red π x).incl (ordinary redY y)) := by
  let := intermediate_ft red redY he hπ
  let := Algebra.FiniteType.isNoetherianRing K (intermediate red redY π x y)
  exact torsor red redY hπ d hn hi ho hc he (fun _ => rfl) (ordinary_le redY y)
    (quotientIncl_injective _ _) (quotientIncl_iff _ _)
    (fun m => project_ordinary (central_fiber red hπ x he) m.μ)

theorem group_projection (red : G.Reductive) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hc : IsConj (expPoint redY y).val n)
    (he : π.point (expPoint redY y).val = (expPoint red x).val) :
    ∃ (E : Subalgebra K A) (i : ordinary red x →ₐ[K] E) (q : E →ₐ[K] ordinary redY y),
      q.comp i = projection red redY he ∧ Torsor π F w (fromOrbit redY y).rangeRestrict q ∧
      Function.Injective i ∧ i.toRingHom.Finite ∧
      (∀ a : E, ∃ b c : ordinary red x, c ≠ 0 ∧ a * i c = i b) ∧
      Torsor π F w (ambient redY y) (inclusion red redY π x y he) :=
  ⟨_,_,_,factorization red redY he hπ,ordinary_torsor red redY hπ d hn hi ho hc he,
    birational_injective red redY he hπ,birational_finite red redY he hπ,
    birational_fractions red redY he hπ,normalized_torsor red redY hπ d hn hi ho hc he⟩

end PhaseTwo.ManuscriptOrbit.Translation
