import PhaseTwo.ManuscriptOrbitTranslationOrdinary
import PhaseTwo.ManuscriptOrbitTranslationLocus

/-!
# Equations and translation stabilizers of the reduced group orbits

Translation into the closure at a single open representative detects
the stabilizer. The converse holds after every extension of the test
algebra. The equations used for the tangent space represent C₋ itself.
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

structure Mark (red : G.Reductive) (redY : Y.Reductive) (π : Y.Hom G) (x : Null G)
    (y : Null Y) (F : Y.Flag) (w : F.P ≃ₗ[ℤ] F.P) where
  isogeny : CentralIsogeny π
  data : F.Data
  point : Y.Point K
  label : F.Implements point w.toLinearMap
  square : point^2 = 1
  isOpen : OpenAt F point
  conjugate : IsConj (expPoint redY y).val point
  related : π.point (expPoint redY y).val = (expPoint red x).val

namespace Mark
variable (m : Mark red redY π x y F w)

def equations : Y.SubgroupEquations where
  ideal := RingHom.ker (shift (fiber red π x).incl (expPoint redY y).val).eval.toRingHom
  points := minus π F w
  test _ _ _ z := minus_ideal red redY m.isogeny m.data m.label m.square m.isOpen
    m.conjugate m.related z

include m

theorem ordinary : Torsor π F w (fromOrbit redY y).rangeRestrict
    (quotientIncl (fiber red π x).incl (Translation.ordinary redY y)) :=
  ordinary_torsor red redY m.isogeny m.data m.label m.square m.isOpen m.conjugate m.related

theorem translate (hz : t ∈ minus π F w R) {g : Y.Point R} (hg : OnClosure redY y g) :
    OnClosure redY y (t*g) := by
  obtain ⟨p,rfl⟩ := OnClosure.iff.mp hg
  obtain ⟨q,hq,_⟩ := m.ordinary.translate p t hz
  exact OnClosure.iff.mpr ⟨q,hq.1⟩

theorem stabilizes (hk : π.point t = 1) :
    t ∈ minus π F w R ↔ OnClosure redY y (t * base R m.point) :=
  ⟨fun h => m.translate h (OnClosure.open_point m.conjugate),fun h => ⟨hk,
    toral_commutator redY m.data m.label m.square m.isOpen (m.isogeny.central _ _ hk)
      (commutator_of_closure m.conjugate h)⟩⟩

theorem stabilizes_closure (hk : π.point t = 1) :
    t ∈ minus π F w R ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S) (g : Y.Point S),
        OnClosure redY y g → OnClosure redY y (Point.extend e t * g) := by
  constructor
  · intro h S _ _ e g hg
    exact m.translate (m.equations.extend e _ h) hg
  intro h
  exact (m.stabilizes hk).mpr (h R (AlgHom.id K R) _ (OnClosure.open_point m.conjugate))

theorem full_stabilizer (hker : ∀ v : Y.Point R,
    v ∈ SchemeCenter.points Y R → v^2 = 1 → π.point v = 1)
    (hc : t ∈ SchemeCenter.points Y R) :
    t ∈ minus π F w R ↔ OnClosure redY y (t * base R m.point) := by
  refine ⟨fun h => (m.stabilizes h.1).mp h,fun h => ?_⟩
  have ht : Commute t (base R m.point) :=
    (Subgroup.mem_center_iff.mp (hc R (AlgHom.id K R)) _).symm
  have hs := h.square
  rw [ht.mul_pow,(OnClosure.open_point m.conjugate).square,mul_one] at hs
  exact (m.stabilizes (hker _ hc hs)).mpr h

end Mark
end PhaseTwo.ManuscriptOrbit.Translation
