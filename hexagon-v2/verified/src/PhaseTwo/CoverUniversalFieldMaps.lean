import PhaseTwo.CoverUniversalFieldSemisimple
import PhaseTwo.DerivedCoverComparison

/-!
# Lifting arbitrary homomorphisms from a simply connected semisimple group

For the existence of the lift one projection of the connected reduced
fibre product suffices. When the original homomorphism is itself a cover,
the other projection shows that the lift is again a cover.
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C]
section Closed
open _root_.PhaseTwo.Cover
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
attribute [local instance] tensor_finiteType

variable [IsAlgClosed K] [CharP K 2]

theorem lift_closed (π : Y.Hom H) (hy : Y.Reductive) (hs : SimplyConnected Y)
    (hρ : CentralIsogeny ρ) : ∃! f : Y.Hom Z, ρ.comp f = π := by
  let W := Hull.scheme (Cover.component π ρ)
  let := Hull.domain (Cover.component π ρ) (neutral_connected _)
  have hl : CentralIsogeny (left π ρ) := left_isogeny hy hρ
  have hw : W.Reductive :=
    reductive_of_isogeny hy hl W.smooth_of_domain W.separating_of_reduced.geometric
  obtain ⟨e,he⟩ := hs (left π ρ) hw hl
  have h : ρ.comp ((right π ρ).comp e.inv) = π := by
    change (ρ.comp (right π ρ)).comp e.inv = _
    rw [← square,← he]
    change π.comp (e.hom.comp e.inv) = _
    rw [e.right]
    rfl
  exact ⟨_,h,fun f hf => Cover.hom_ext hy hρ (hf.trans h.symm)⟩

theorem lift_closed_isogeny (hπ : SchemeCover π) (hz : Z.Reductive)
    (hρ : CentralIsogeny ρ) {f : Y.Hom Z} (hf : ρ.comp f = π) : SchemeCover f := by
  have hc := Cover.reductive hπ.reductive hz hπ.isogeny hρ
  obtain ⟨e,he⟩ := hπ.simply (left π ρ) hc (left_isogeny hπ.reductive hρ)
  have h : f = (right π ρ).comp e.inv := by
    apply Cover.hom_ext hπ.reductive hρ
    change ρ.comp f = (ρ.comp (right π ρ)).comp e.inv
    rw [hf,← square,← he]
    change π = π.comp (e.hom.comp e.inv)
    rw [e.right]
    rfl
  rw [h]
  exact ⟨hπ.reductive,Rep.central_comp hπ.reductive (right_isogeny hz hπ.isogeny)
    (isogeny_of_iso (reverse e)),hπ.simply⟩

end Closed

section Ground
variable [IsAlgClosed L] [CharP L 2]

theorem lift_map (π : Y.Hom H) (hy : Semisimple Y)
    (hs : SimplyConnected (Y.extendField L)) (hρ : CentralIsogeny ρ) :
    ∃! f : Y.Hom Z, ρ.comp f = π := by
  have hy' := hy.extendField L
  obtain ⟨f,hf,hu⟩ := lift_closed (π.scalarExtension L) hy'.reductive hs
    (Clauses.centralIsogeny_scalarExtension L hρ)
  obtain ⟨u,he⟩ := lift_descends hρ hf hy'.perfect
    ((Y.extendField L).separating_of_smooth hy'.reductive.smooth)
  refine ⟨u,field_hom_injective L ?_,fun v hv => field_hom_injective L ?_⟩
  · change (ρ.comp u).scalarExtension L = π.scalarExtension L
    rw [field_comp,he,hf]
  change v.scalarExtension L = u.scalarExtension L
  rw [he]
  exact hu (v.scalarExtension L) ((field_comp L v ρ).symm.trans
    (congrArg (fun e => e.scalarExtension L) hv))

theorem lift_isogeny (hπ : SchemeCover (π.scalarExtension L)) (hz : Z.Reductive)
    (hρ : CentralIsogeny ρ) {f : Y.Hom Z} (hf : ρ.comp f = π) :
    SchemeCover (f.scalarExtension L) :=
  lift_closed_isogeny hπ (hz.extendField L) (Clauses.centralIsogeny_scalarExtension L hρ)
    ((field_comp L f ρ).symm.trans (congrArg (fun e => e.scalarExtension L) hf))

end Ground


theorem lift_ground_cover [IsAlgClosed L] [CharP L 2] (hπ : SchemeCover π)
    (hs : SimplyConnected (Y.extendField L)) (hz : Z.Reductive)
    (hρ : CentralIsogeny ρ) {f : Y.Hom Z} (hf : ρ.comp f = π) :
    SchemeCover f :=
  ⟨hπ.reductive,Rep.centralIsogeny_of_extension L
    (lift_isogeny (hπ.extend hs) hz hρ hf).isogeny,hπ.simply⟩

theorem universal_derived_cover [CharP K 2] [Algebra.FiniteType K A] (red : H.Reductive)
    {p : Y.Hom (Commutator.group red)} {r : Z.Hom (Commutator.group red)} (h : SchemeCover p)
    (hs : SimplyConnected (Y.extendField (AlgebraicClosure K)))
    (hz : Z.Reductive) (hr : CentralIsogeny r) :
    ∃! f : Y.Hom Z, r.comp f = p ∧ SchemeCover f := by
  obtain ⟨f,hf,hu⟩ := universal_derived red h hs hz hr
  exact ⟨f,⟨hf,lift_ground_cover h hs hz hr hf⟩,fun g hg => hu g hg.1⟩

end PhaseTwo.CoverField
