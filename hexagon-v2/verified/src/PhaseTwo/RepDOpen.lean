import PhaseTwo.RepDOpenCharts
import PhaseTwo.RepDGood

/-!
# The orbit forms of Theorem D using actual open subschemes

The five alternative descriptions are dominant rational maps, the
specified isomorphism on geometric points, its extension to all affine
test schemes, matching principal charts and equality of the scheme
stabilizers. The last test includes every nonreduced algebra.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

open CharTwo.OrbitOpen

def EqualSchemeStabilizers (red : G.Reductive) (x : Null G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R],
    ((groupAction red x).schemeStabilizer (groupPoint red x)).points R =
      ((closureAction red.smooth x.property).schemeStabilizer (atRep x.property)).points R

theorem open_orbit_tests (red : G.Reductive) (x : Null G) :
    List.TFAE [OpenOrbitRational red x, OpenExpIso red x, FixesKernelAt red x,
      OrbitRational red x, OrbitIso red x,
      TestOrbitIso (groupAction red x) (groupPoint red x)
        (closureAction red.smooth x.property) (atRep x.property),
      MatchedOrbitCharts (groupAction red x) (groupPoint red x)
        (closureAction red.smooth x.property) (atRep x.property),
      EqualSchemeStabilizers red x] := by
  let := red.domain
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  have c := cone_model red.smooth x.property
  have b := group_model red x
  let : Algebra.FiniteType K (Coord x.property) := Algebra.FiniteType.of_surjective _ c.onto
  let : Algebra.FiniteType K (GroupCoord red x) := Algebra.FiniteType.of_surjective _ b.onto
  tfae_have 1 ↔ 4 := or_congr (open_rational_iff b.inj c.inj) (open_rational_iff c.inj b.inj)
  tfae_have 4 ↔ 3 := orbit_rational_iff red x
  tfae_have 5 ↔ 3 := orbit_iso_iff red x
  tfae_have 5 → 6 := test_orbit_iso red b.inj c.inj
  tfae_have 6 → 2 := fun h => (open_exp_marked red x).mpr h.ground
  tfae_have 2 → 5 := fun h =>
    ((open_exp_marked red x).mp h).regular red b.inj c.inj
  tfae_have 5 → 7 := matched_charts red b.inj c.inj
  tfae_have 7 → 5 := fun h => ⟨h.regular red,h.symm.regular red⟩
  tfae_have 5 → 8 := fun h _ _ _ =>
    le_antisymm (scheme_kernel_of_regular h.2) (scheme_kernel_of_regular h.1)
  tfae_have 8 → 6 := by
    intro h
    have hb := OrbitOpen.quotient _ _ red b.inj
    have hc := OrbitOpen.quotient _ _ red c.inj
    obtain ⟨p,hp,_⟩ := hc.quotient (φ := projection _ _ (orbit_cover _ _ red b.inj))
      (fun {_} _ _ g j hj => hb.invariant g j (by rw [h]; exact hj))
    obtain ⟨q,hq,_⟩ := hb.quotient (φ := projection _ _ (orbit_cover _ _ red c.inj))
      (fun {_} _ _ g j hj => hc.invariant g j (by rw [← h]; exact hj))
    exact ⟨p,q,fun _ _ _ u => open_inverse hc.cover hp hq u,
      fun _ _ _ u => open_inverse hb.cover hq hp u,marked_of_projection hp,marked_of_projection hq⟩
  tfae_finish

end PhaseTwo.Rep
