import PhaseTwo.ManuscriptPicardSectionPoint

/-!
# Verification of the regular flag data in every positive characteristic

The chosen point is a conjugate of a Steinberg section point with all
simple coordinates nonzero. Both the ordinary flag and the infinitesimal
flag are proved unique. The simple coroot coordinates identify the weight
lattice, as for a semisimple simply connected group.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem regular (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G) (g : Geometry d)
    (hc : Function.Bijective (restriction d)) :
    ∃ x : (Hull.scheme (F.T.rising d.twiceRho)).Point K,
      Incidence.Regular p (Hull.incl (F.T.rising d.twiceRho)) (Hull.incl (F.T.half d.twiceRho)) x := by
  let := hs.domain p
  let := hs.normal p
  let := CrossSection.domain p hs g
  have hr := ManuscriptBound.root_rank g
  obtain ⟨D,hD⟩ := based g hc
  obtain ⟨V⟩ := family g D hD
  obtain ⟨z,hp,hd,hχ,hf⟩ := regular_value (p := p) g hr V
  obtain ⟨c⟩ := oppositeCharts g hr
  obtain ⟨k,hk⟩ := Bruhat.regular_conjugate hs g c hp hd
  obtain ⟨r⟩ := rotation g hc D
  have hu := ManuscriptSubgroups.upper p g
  have he := Hull.rational _ (F.T.rising_closed d.twiceRho)
  have hB := Hull.rational _ (F.T.half_closed d.twiceRho)
  obtain ⟨x,hx⟩ := he.ge hk.1
  have hstd : Incidence.Standard (Hull.incl (F.T.rising d.twiceRho))
      (Hull.incl (F.T.half d.twiceRho)) (k*D.cells z*k⁻¹) :=
    fun _ hy => hB.ge (hk.standard g hr (he.le hy))
  refine ⟨x,hu,Hull.immersion _,ManuscriptSubgroups.smooth g,
    ManuscriptSubgroups.normalizes d,?_,?_,?_⟩
  · rw [hx]
    exact Bruhat.dense_conjugate hd k
  · rwa [hx]
  rw [hx]
  exact r.rigid g hr hp hχ hf hu hstd

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
