import PhaseTwo.ManuscriptGorensteinLattice
import PhaseTwo.ABDegreeFinite

/-!
# The canonical weight and the upper invariants on the simply connected cover
-/
namespace PhaseTwo.ManuscriptGorenstein
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
open _root_.PhaseTwo.Manuscript.Cartan CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open _root_.PhaseTwo.DerivedCover CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.ManuscriptIdeal

variable {J : Finset F.P}

theorem half_sum (hs : Semisimple G) (hc : SimplyConnected G) (d : F.Data) :
    ∃ ρ : F.P, (2 : ℤ) • ρ = ∑ α ∈ d.roots, α := by
  obtain ⟨h,hd,_⟩ := reductive_root_hypotheses d hs.reductive
  obtain ⟨ρ,hρ⟩ := (coordinates hs hc d).surjective (fun _ => 1)
  refine ⟨ρ,(coordinates hs hc d).injective ?_⟩
  funext i
  rw [map_smul,hρ,Pi.smul_apply]
  change (2 : ℤ) • (1 : ℤ) = pair (∑ α ∈ d.roots, α) (d.coroot i.val)
  rw [pair_sum_roots_simple h hd i.property,smul_eq_mul,mul_one]

theorem delta (hs : Semisimple G) (hc : SimplyConnected G) (hj : OppositionStable d J)
    (hw : ∀ h : d.RootSupport, ∀ a, w a = d.w₀ (w_J h hj.1 a)) :
    deltaFace d J ∈ moving w := by
  obtain ⟨ρ,hρ⟩ := half_sum hs hc d
  obtain ⟨h,_,_,_⟩ := reductive_root_hypotheses d hs.reductive
  let p := d.orderSectionData hs.reductive
  refine (mem_moving _).mpr ⟨ρ,?_⟩
  rw [hw h]
  exact (deltaFace_eq_one_sub_w_rho h p.opposes p.representative hj).2 ρ hρ

theorem lines (red : G.Reductive) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (ho : OpenAt F (expPoint red x).val) (hw : Function.Involutive w)
    (he : antiFixed w = faceLattice d J) :
    OpenLines d (orbit_normal_action red x) (G.ε.comp (orbit_normal red x).val)
      (Cut d J (moving w)) := by
  have h := at_open red d x hn ho
  constructor
  · intro a v hv hh
    refine ⟨?_,(cut_iff he hw a).mpr ((h.support a).mp ⟨v,hv,hh⟩)⟩
    exact open_counit red (expPoint red x).property ho ((right_fixed red x _).mp v.property.1)
      ((high_normal red x v).mpr hh) (fun h0 => hv (Subtype.ext h0))
  · exact fun a => (h.support a.val).mpr ((cut_iff he hw _).mp a.property)

end
end PhaseTwo.ManuscriptGorenstein
