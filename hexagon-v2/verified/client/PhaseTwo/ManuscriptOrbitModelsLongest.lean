import PhaseTwo.ManuscriptOrbitModelsChamber
import PhaseTwo.ManuscriptOrbitJetLongest
import PhaseTwo.SpectrumTransfer

/-!
# The dense orbit and its residual longest element

For the ambient longest element the restricted orbit ring is the
whole involution ring. The same holds after passing to the fixed root
subsystem in the interval construction.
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

theorem longest_bijective (red : G.Reductive) (d : F.Data) (a : Null G)
    (hn : F.Implements (expPoint red a).val d.w₀.toLinearMap) :
    Function.Bijective (groupRes red a) := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨hi,_,ho,_⟩ := r.manuscript red
  obtain ⟨g,hg⟩ := isConj_iff.mp (conjugate_lifts red d hn (r.formulas red).representative
    ((invol_iff _).mp (expPoint red a).property) ((invol_iff _).mp hi))
  refine ⟨?_,(group_model red a).onto⟩
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨c,rfl⟩ := Inversion.restrict_surjective G.σ b
  have hf := (Span.group_zero red a c).mp hb
  apply orbit_separates red.smooth ho.group.locus_embedding
  intro u
  have he := DFunLike.congr_fun (involution_orbit_test r.n hi red.smooth u) c
  refine he.trans ?_
  change (u*r.n*u⁻¹).eval c = 0
  rw [← hg,show u*(g*(expPoint red a).val*g⁻¹)*u⁻¹ =
    (u*g)*(expPoint red a).val*(u*g)⁻¹ by group]
  exact hf _

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {m : M.Point K} {u : D.P ≃ₗ[ℤ] D.P} {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P}

theorem residual_longest (red : G.Reductive) (redM : M.Reductive)
    (b : FixedBase d w e dM ρ) (hw : WeylInvolution d w)
    (hv : WeylInvolution d d.w₀) (hm : D.Implements m u.toLinearMap)
    (hn : ∀ a, w a = -a → d.w₀ a = -a) (hu : ∀ a, ρ (d.w₀ a) = u (ρ a)) :
    u = dM.w₀ := by
  apply Longest.unique redM _ dM.longest
  apply (dM.longest_iff_signs redM _).mpr
  refine ⟨⟨m,hm⟩,?_⟩
  intro a ha
  obtain ⟨c,hc,hfix,rfl⟩ := (b.positive _).mp ha
  have he := nested_fixed hw hv hn
    (b := c + d.w₀ c) (by rw [map_add,hv.involutive,add_comm])
  rw [map_add,hfix] at he
  have hf := add_left_cancel he
  exact (b.positive _).mpr ⟨-d.w₀ c,((d.longest_iff_signs red _).mp d.longest).2 c hc,
    by rw [map_neg,hf],by rw [map_neg,hu]⟩

end PhaseTwo.ManuscriptOrbit.Models
