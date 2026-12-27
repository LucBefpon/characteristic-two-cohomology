import PhaseTwo.ManuscriptOrbitModelsDense
import PhaseTwo.RepOrder

/-!
# Choosing positive roots adapted to an arbitrary involution

The torus and the Weyl element stay fixed throughout. Choose a
cocharacter separating all signed roots, subtract its transform and
then perturb to a regular cocharacter. Every root moved by the
involution changes sign in the resulting chamber.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}

open CharTwo.Lattice

theorem regular_signs (red : G.Reductive) (d : F.Data) (hw : WeylInvolution d w) :
    ∃ η : F.Y, F.T.RegularLine η ∧ ∀ a ∈ d.signedRoots, w a ≠ a →
      0 < Lattice.pair a η → Lattice.pair (w a) η < 0 := by
  obtain ⟨ν,hν⟩ := Lattice.separates d.signedRoots
  let μ := ν - dualMap w.toLinearMap ν
  let S := insert 0 d.signedRoots
  obtain ⟨η,hη,ho⟩ := refine_order μ S
  have hz : 0 ∈ S := Finset.mem_insert_self _ _
  have hm (a : F.P) : Lattice.pair a μ = Lattice.pair a ν - Lattice.pair (w a) ν := by
    rw [show μ = _ from rfl,pair_sub (F := F),dual_pair]
    rfl
  refine ⟨η,?_,?_⟩
  · intro a hn v hv hwt h
    have ha := (d.signed_roots red a).mpr ⟨hn,v,hv,hwt⟩
    exact hn (hη (Finset.mem_insert_of_mem ha) hz (h.trans (zero_pair η).symm))
  intro a ha hn hp
  have ha' := hw.signed_mem ha
  have hne : Lattice.pair (w a) ν ≠ Lattice.pair a ν := fun h => hn (hν ha' ha h)
  have hlt : Lattice.pair (w a) ν < Lattice.pair a ν := by
    by_contra! h
    have hk := ho a (Finset.mem_insert_of_mem ha) 0 hz (by rw [hm,zero_pair]; omega)
    rw [zero_pair] at hk
    omega
  have hk := ho (w a) (Finset.mem_insert_of_mem ha') 0 hz
    (by rw [hm,hw.involutive,zero_pair]; omega)
  rwa [zero_pair] at hk

def chamber (F : G.Flag) {P N : Subgroup (G.Point K)}
    (hP : G.Borel P) (hN : G.Borel N) (he : P ⊓ N = F.T.τ.range) : G.Flag :=
  ⟨F.rank,F.T,F.maximal,P,N,hP,hN,he⟩

theorem chamber_signs (red : G.Reductive) (d : F.Data) (hw : WeylInvolution d w) :
    ∃ (P N : Subgroup (G.Point K)) (hP : G.Borel P) (hN : G.Borel N)
      (he : P ⊓ N = F.T.τ.range) (d' : (chamber F hP hN he).Data),
      (∀ a ∈ d'.roots, w a = a ∨ -w a ∈ d'.roots) ∧
      d'.signedRoots = d.signedRoots ∧ p_w d' w = p_w d w := by
  obtain ⟨η,hη,hw'⟩ := regular_signs red d hw
  obtain ⟨P,N,hP,hN,he,hpos⟩ := inherited_chamber red F.T F.maximal hη
  let D := chamber F hP hN he
  obtain ⟨d'⟩ := D.data_exists red
  have hs : d'.signedRoots = d.signedRoots := by
    ext a
    exact (d'.signed_roots red a).trans (d.signed_roots red a).symm
  have hp (a) (ha : a ∈ d'.roots) : 0 < Lattice.pair a η := by
    obtain ⟨hn,v,hv,hne,hwt⟩ := (d'.positive _).mp ha
    exact hpos a hn v hv hne hwt
  refine ⟨P,N,hP,hN,he,d',?_,hs,?_⟩
  · intro a ha
    by_cases hn : w a = a
    · exact Or.inl hn
    have hu : a ∈ d.signedRoots := hs ▸ (d'.mem_signedRoots a).mpr (.inl ha)
    have hneg := hw' a hu hn (hp _ ha)
    have hu' : w a ∈ d'.signedRoots := hs.symm ▸ hw.signed_mem hu
    exact Or.inr (((d'.mem_signedRoots _).mp hu').resolve_left fun h =>
      hneg.not_ge (hp _ h).le)
  unfold p_w fixedRoots
  rw [hs]
  rfl

end PhaseTwo.ManuscriptOrbit.Models
