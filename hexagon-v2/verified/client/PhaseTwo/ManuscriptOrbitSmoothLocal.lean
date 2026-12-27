import PhaseTwo.ManuscriptOrbitSmoothInvariantRing
import PhaseTwo.OrbitFieldGradedLocalParameter
import PhaseTwo.OrbitFieldGradedLocalSmoothOrbit

/-!
# Smooth principal neighbourhoods

At closed points of affine integral varieties, the dimension test
is equivalent to square-zero lifting on a principal neighbourhood.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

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
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity


def SmoothNear (x : R →ₐ[K] K) : Prop :=
  ∃ t : R, x t ≠ 0 ∧ Algebra.FiniteType K (Localization.Away t) ∧
    InfSmooth K (Localization.Away t)

omit [CharP K 2] [IsAlgClosed K] in
theorem lifts_smooth {f : R →ₐ[K] B} (hf : Etale.Lifts f) (hs : InfSmooth K R) :
    InfSmooth K B := by
  intro C D _ _ _ _ p hp hq g
  have hn : IsNilpotent (RingHom.ker p) := by
    refine ⟨2,?_⟩
    rw [sq]
    exact bot_unique (Ideal.mul_le.mpr (fun a ha b hb => hq a b ha hb))
  obtain ⟨a,ha⟩ := hs p hp hq (g.comp f)
  obtain ⟨v,⟨hv,_⟩,_⟩ := hf hp hn a g ha
  exact ⟨v,hv⟩

variable [Algebra.FiniteType K R] [IsDomain R]

omit [CharP K 2] in
theorem regular_iff (x : R →ₐ[K] K) : OrbitFieldGradedLocal.Regular x ↔ SmoothAt x := by
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj x)
  unfold OrbitFieldGradedLocal.Regular SmoothAt
  rw [CharTwo.Local.closed_point_dim K]

theorem smooth_iff (x : R →ₐ[K] K) : SmoothNear x ↔ SmoothAt x := by
  rw [← regular_iff]
  constructor
  · rintro ⟨t,ht,_,hs⟩
    exact OrbitFieldGradedLocal.regular_away x ht hs
  intro h
  let := (point_rational x).finite_piece 1
  let b := finBasis K (piece K (RingHom.ker x) 1)
  obtain ⟨f,_,hj,_⟩ := OrbitFieldGradedLocal.regular_parameters x b h
  obtain ⟨d,hd,hu⟩ := Etale.near hj
  exact ⟨d,by rw [hd]; exact one_ne_zero,loc_type K d,lifts_smooth hu (polynomial_infSmooth K _)⟩

end PhaseTwo.ManuscriptOrbit.Smooth
