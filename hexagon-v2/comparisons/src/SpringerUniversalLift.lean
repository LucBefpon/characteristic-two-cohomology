import SpringerCorollary
import PhaseTwo.CoverUniversalField

/-!
# The universal mapping property against arbitrary central isogenies

We can lift any homomorphism out of a manuscript covering source.
The group above the target of this homomorphism need not be smooth,
connected, or reductive. Only one projection of the neutral reduced
fibre product must be an isomorphism.
-/
noncomputable section
namespace SpringerUniversalLift
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptDetect _root_.PhaseTwo.Cover _root_.PhaseTwo.CoverField
open _root_.PhaseTwo.Rep
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C} {H : AffineGroup K D}
    {π : Y.Hom G} {ρ : Z.Hom G} {σ : Y.Hom H} {p : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra.FiniteType K B] [Algebra.FiniteType K C]

attribute [local instance] tensor_finiteType

theorem lift_closed [IsAlgClosed K] (hy : SmoothConnected Y) (rad : Radical p Y)
    (hp : _root_.commutator (Y.Point K) = ⊤)
    (test : ∀ ⦃U : Type⦄ [CommRing U] [Algebra K U] [Algebra.FiniteType K U]
      ⦃W : AffineGroup K U⦄ (f : W.Hom Y), SmoothConnected W → CentralIsogeny f →
        ∃ e : W.Isomorphism Y, e.hom = f)
    (π : Y.Hom G) (hρ : CentralIsogeny ρ) : ∃! f : Y.Hom Z, ρ.comp f = π := by
  let := hy.domain p
  let := Hull.domain (component π ρ) (neutral_connected _)
  obtain ⟨_,_,gy⟩ := ManuscriptOpposition.geometry hy rad
  have sl : Function.Surjective ((left π ρ).point (R := K)) := by
    apply SpringerOddUnique.neutral_onto (SpringerOddUnique.no_finite gy) _ (closed_equal _ _)
    intro x
    obtain ⟨y,e⟩ := hρ.point_surjective (π.point x)
    obtain ⟨t,ht,hx,_⟩ := exists_pair _ _ e.symm
    exact ⟨t,ht,hx⟩
  have hl : CentralIsogeny (left π ρ) :=
    ⟨left_finite hρ,SpringerSmoothMaps.faithful Y.separating_of_reduced sl,
      fun _ _ _ => kernel_central (square π ρ) hρ (fun {_} _ _ {_ _} => joint π ρ)⟩
  obtain ⟨e,he⟩ := test _ (SpringerSmoothMaps.smooth_connected p _) hl
  let u := (right π ρ).comp e.inv
  have hu : ρ.comp u = π := by
    change (ρ.comp (right π ρ)).comp e.inv = _
    rw [← square,← he]
    change π.comp (e.hom.comp e.inv) = _
    rw [e.right]
    rfl
  refine ⟨u,hu,fun f hf => ?_⟩
  have heq : f.point (R := K) = u.point (R := K) :=
    CoverCommutator.unique hρ hp fun x =>
      congrArg (fun v : Y.Hom G => v.point x) (hf.trans hu.symm)
  exact Hom.ext (AlgHom.ext fun a => Y.separating_of_reduced fun x =>
    congrArg (fun z : Z.Point K => z.eval a) (DFunLike.congr_fun heq x))

theorem lift [Algebra.FiniteType K D] (h : DerivedIsogeny p σ)
    (π : Y.Hom G) (hρ : CentralIsogeny ρ) : ∃! f : Y.Hom Z, ρ.comp f = π := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hy := h.source.group.extend L
  let := hy.domain p
  have hp := SpringerGeometricComparison.perfect h.source h.target h.finite h.central h.image L
  obtain ⟨f,hf,hu⟩ := lift_closed hy (h.source.radical L) hp
    (fun {_} _ _ _ {_} => SpringerCoverComparison.geometric_test h)
    (π.scalarExtension L) ((centralIsogeny_extension_iff L ρ).mpr hρ)
  obtain ⟨u,he⟩ := lift_descends hρ hf hp (Y.extendField L).separating_of_reduced
  refine ⟨u,field_hom_injective L ?_,fun v hv => field_hom_injective L ?_⟩
  · change (ρ.comp u).scalarExtension L = π.scalarExtension L
    rw [field_comp,he,hf]
  change v.scalarExtension L = u.scalarExtension L
  rw [he]
  exact hu (v.scalarExtension L) ((field_comp L v ρ).symm.trans
    (congrArg (fun e => e.scalarExtension L) hv))

#print axioms lift_closed
#print axioms lift
end SpringerUniversalLift
