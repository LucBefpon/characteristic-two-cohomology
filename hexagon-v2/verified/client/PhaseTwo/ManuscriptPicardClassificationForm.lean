import PhaseTwo.ManuscriptPicardTransport
import PhaseTwo.ManuscriptPicardDetWeight

/-!
# Identification of the canonical class under the descent isomorphism
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal _root_.PhaseTwo.DefectGood

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

namespace Label

variable (m : Mark red redY π x y F w)
    [IsDomain R] [Algebra.FiniteType K R] (e : R ≃ₐ[K] orbit_normal red x)

theorem classified (hs : Semisimple Y) (hc : SimplyConnected Y)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (ho : OpenAt F (expPoint redY y).val) :
    ∃ ϕ : ClassGroup R ≃* X m,
      (∀ z χ, ϕ z = χ ↔ (transferred m e.toRingEquiv).Classifies z χ) ∧
      ringKrullDim R = ↑(Fintype.card (Toral.Index m)) ∧
      ∀ ρ : F.P, (2 : ℤ) • ρ = ∑ b ∈ m.data.roots, b →
        ∃ I : Grading.FractionUnits R,
          Nonempty (I.val ≃ₗ[R] canonical K (Toral.Index m) R) ∧
          ϕ (Grading.classMap I) = restrict m ρ := by
  let := redY.domain
  obtain ⟨r,hd⟩ := root_structure K Y redY F m.data
  let q := r.rootGroups hd
  have hq : q.RootSpaces := r.spaces hd
  obtain ⟨ϕ,hϕ⟩ := descent m e.toRingEquiv hs hc hn
  refine ⟨ϕ,hϕ,?_,fun ρ hρ => ?_⟩
  · rw [Toral.total_rank m hn ho hq,ringKrullDim_eq_of_ringEquiv e.toRingEquiv,Toral.krull m]
  let f := (morphism red π x).comp e.toAlgHom
  let E : Grading f.toRingHom (X m) := transferred m e.toRingEquiv
  have he : Saturated E := fun a b hb h h' => saturated m a b hb h h'
  have hw := (Toral.determinant m hn ho hq).pull e
  exact canonical_class he hw (c := restrict m ρ)
    (fun s => Toral.weight m hn ho hρ hq (e ∘ s)) hϕ

end Label
end PhaseTwo.ManuscriptPicard
