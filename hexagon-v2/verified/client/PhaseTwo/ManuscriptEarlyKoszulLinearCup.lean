import PhaseTwo.ManuscriptEarlyKoszulFull
import PhaseTwo.ManuscriptEarlyKoszulHalf

/-! # Koszulity of the cup ring in the halved grading -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] 
  [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ} {J : Finset F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Orbit PhaseTwo.ManuscriptLate.Generators
open CharTwo.Extension.OrbitGeometry CharTwo.Extension2C.PoincareOrbits
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines

variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {B : Type} [CommRing B] [Algebra K B] {Y : G.AlgebraAction B}
  {H : ℤ → B → Prop} {L : Regular.Grading (algebraMap K B) H}
open AddMonoidAlgebra
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension2C.PoincareAlgebra
open CharTwo.Vertex.Free CharTwo.Extension

variable [CharP K 2]

/-- The degree-zero part is the ground field, which has a graded free
resolution generated in internal degree n in homological degree n. We
also record diagonal support of Tor for all graded free resolutions. -/
def IsKoszul (K B : Type) [Field K] [CommRing B] [Algebra K B] (H : ℤ → B → Prop) : Prop :=
  Connected K H ∧ ∃ (L : Regular.Grading (algebraMap K B) H) (ε : B →ₐ[K] K),
    (∀ b, algebraMap K B (ε b) = L.proj 0 b) ∧
    (∃ P : Resolution ε.toRingHom H, ∀ n i, (P.term n).wt i = n) ∧
    ∀ P : Resolution ε.toRingHom H, ∀ n p, P.Supported n p → p = n

def HalvedKoszul (G : AffineGroup K A) : Prop :=
  EntirelyEven (fun p x => x ∈ G.cupDegree p) ∧
    IsKoszul K G.H (fun p x => x ∈ G.cupDegree (2*p))

theorem halved_of_coordinates [Fintype I] (red : G.Reductive) (C : Coordinates d ∅ I)
    (hd : ∀ a, 0 ≤ a → C.deg a = 2*size a) : HalvedKoszul G := by
  obtain ⟨M⟩ := full_model red d
  let q := d.orderSectionData red
  let Dg := M.filtered C q
  let Dh := Dg.halved hd
  have he : EntirelyEven (fun p x => x ∈ G.cupDegree p) := Dg.even hd
  let L := halfGrading G.internalGrading he
  have hc : Connected K (Half fun p x => x ∈ G.cupDegree p) := by
    intro x hx
    rw [Half,mul_zero] at hx
    exact cup_connected red x hx
  let _ := ((CharTwo.theoremA K).at_group G red).cohomology_ring.domain
  obtain ⟨ε,hε⟩ := augmentation L hc
  have hz (x : Untwist K G.H) : ε x.val = 0 ↔ Dh.grading.proj 0 x = 0 := by
    change ε x.val = 0 ↔ L.proj 0 x.val = 0
    rw [← hε]
    exact ⟨fun h => (congrArg (algebraMap K G.H) h).trans (map_zero _),
      fun h => (algebraMap K G.H).injective (h.trans (map_zero _).symm)⟩
  have hs := multisection_next red (seriesOf q C.weight C.dominant)
  refine ⟨he,hc,L,ε,hε,⟨Dh.resolution hs ε.toRingHom hz,?_⟩,?_⟩
  · intro n i
    obtain ⟨a,_,ha,hh⟩ := Dh.resolution_weights hs ε.toRingHom hz n i
    exact hh.trans ha
  exact (Dh.support hs ε.toRingHom hz (fun n p => p = n) fun _ _ _ h => h).2

end
end PhaseTwo.Manuscript.Koszul
