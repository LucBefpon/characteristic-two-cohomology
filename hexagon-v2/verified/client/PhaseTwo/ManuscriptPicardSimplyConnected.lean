import PhaseTwo.ManuscriptPicardWeights
import PhaseTwo.RepOrbitProjection

/-!
# Picard groups of normalized involution closures upstairs

The two matrix factors over the reduced orbit cover lie in the ordinary
normalization. The resulting factorization also trivializes pullbacks of
line bundles from a central quotient.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood

variable {A : Type} [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive} {x : Null G}

set_option synthInstance.maxHeartbeats 180000

open _root_.PhaseTwo.DerivedCover

variable {I J : Submodule R L}

omit [Algebra K R] in
theorem split_open (hs : Semisimple G) (hc : SimplyConnected G) (red : G.Reductive)
    (x : Null G) (d : F.Data) (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (ho : OpenAt F (expPoint red x).val) (h : I*J = 1) (f : R →+* orbit_normal red x) :
    ∃ (u : I → orbit_normal red x) (v : J → orbit_normal red x),
      ∀ i j, f (pair h i j) = u i * v j := by
  obtain ⟨u,v,hu,hv,he⟩ := factors red x h f
  have hm (i : I) : u i ∈ orbit_normal red x :=
    flat_mem hs hc red x d hn ho (fun m => (m.kill h f hu hv he).1 i) (hu i)
  have hm' (j : J) : v j ∈ orbit_normal red x :=
    flat_mem hs hc red x d hn ho (fun m => (m.kill h f hu hv he).2 j) (hv j)
  exact ⟨fun i => ⟨_,hm i⟩,fun j => ⟨_,hm' j⟩,fun i j => Subtype.ext (he i j)⟩

omit [Algebra K R] in
theorem split_upstairs (hs : Semisimple G) (hc : SimplyConnected G) (red : G.Reductive)
    (x : Null G) (h : I*J = 1) (f : R →+* orbit_normal red x) :
    ∃ (u : I → orbit_normal red x) (v : J → orbit_normal red x),
      ∀ i j, f (pair h i j) = u i * v j := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨g,hg,w,hn,_⟩ := exists_unobstructed red d x
  let e : orbit_normal red x ≃ₐ[K] orbit_normal red (tr x g) := (model_motion red x g).equiv
  obtain ⟨u,v,he⟩ := split_open hs hc red (tr x g) d hn hg h (e.toRingHom.comp f)
  refine ⟨fun i => e.symm (u i),fun j => e.symm (v j),fun i j => ?_⟩
  apply e.injective
  rw [map_mul,e.apply_symm_apply,e.apply_symm_apply]
  exact he i j

theorem simply_connected (hs : Semisimple G) (hc : SimplyConnected G) (red : G.Reductive)
    (x : Null G) :
    letI := (group_normalization red x).target
    Subsingleton (ClassGroup (orbit_normal red x)) := by
  let := (group_normalization red x).target
  have he (c : ClassGroup (orbit_normal red x)) : c = 1 := by
    refine ClassGroup.induction (FractionRing (orbit_normal red x)) ?_ c
    intro I
    obtain ⟨u,v,h⟩ := split_upstairs hs hc red x (inverse I) (RingHom.id _)
    exact ClassGroup.mk_eq_one_iff.mpr (principal (inverse I) (u := u) (v := v) h)
  exact ⟨fun a b => (he a).trans (he b).symm⟩

end PhaseTwo.ManuscriptPicard
