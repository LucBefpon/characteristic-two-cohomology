import PhaseTwo.CommExtension
import PhaseTwo.RepDEtaleDescent
import PhaseTwo.DerivedCover
import PhaseTwo.DerivedCoverDescent

/-!
# Transport of central covers through group isomorphisms
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open _root_.PhaseTwo.Rep

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : AffineGroup K B} {Z : AffineGroup K C}

def reverse (e : Y.Isomorphism G) : G.Isomorphism Y :=
  ⟨e.inv,e.hom,e.right,e.left⟩

theorem isogeny_of_iso (e : Y.Isomorphism G) : CentralIsogeny e.hom := by
  let := e.hom.pull.toRingHom.toAlgebra
  let u : A ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := e.coordinates.toRingEquiv) fun _ => rfl
  refine ⟨Module.Finite.equiv u.toLinearEquiv,
    Clauses.faithfulOfEquiv u ⟨OrbitOpen.flat_of_free,OrbitOpen.pure_of_split .id rfl⟩,?_⟩
  intro R _ _ x hx
  have hx' : x = 1 := (Commutator.iso_points e R).injective (hx.trans (map_one _).symm)
  exact hx' ▸ Subgroup.one_mem _

theorem lifts_of_equiv (e : A ≃ₐ[K] B) : Etale.Lifts e.toAlgHom := by
  intro D E _ _ _ _ z _ _ a u ha
  refine ⟨a.comp e.symm.toAlgHom,⟨?_,?_⟩,?_⟩
  · apply AlgHom.ext
    intro b
    exact (DFunLike.congr_fun ha _).trans (congrArg u (e.apply_symm_apply b))
  · exact AlgHom.ext fun a' => congrArg a (e.symm_apply_apply a')
  rintro w ⟨_,hw⟩
  apply AlgHom.ext
  intro b
  exact (congrArg w (e.apply_symm_apply b)).symm.trans (DFunLike.congr_fun hw _)

theorem etale_of_iso [Algebra.FiniteType K A] [Algebra.FiniteType K B] (e : Y.Isomorphism G) :
    Etale.Certificate e.hom.pull := Etale.Lifts.certificate (lifts_of_equiv e.coordinates)

variable [CharP K 2] [IsAlgClosed K]

theorem SimplyConnected.iso (h : SimplyConnected Y) (e : Y.Isomorphism G) :
    SimplyConnected G := by
  intro U _ _ _ X ρ redX hρ
  obtain ⟨i,hi⟩ := h (e.inv.comp ρ) redX
    (central_comp redX (isogeny_of_iso (reverse e)) hρ)
  refine ⟨⟨ρ,i.inv.comp e.inv,?_,?_⟩,rfl⟩
  · change i.inv.comp (e.inv.comp ρ) = _
    rw [← hi,i.left]
  have hr : ρ = e.hom.comp i.hom := by
    rw [hi]
    change _ = (e.hom.comp e.inv).comp ρ
    rw [e.right]
    rfl
  rw [hr]
  change e.hom.comp ((i.hom.comp i.inv).comp e.inv) = _
  rw [i.right]
  exact e.right

theorem SchemeCover.target [Algebra.FiniteType K B] {π : Y.Hom G} (h : SchemeCover π)
    (e : G.Isomorphism Z) : SchemeCover (e.hom.comp π) :=
  ⟨h.reductive,central_comp h.reductive (isogeny_of_iso e) h.isogeny,h.simply⟩

theorem SchemeCover.source [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {π : Y.Hom G} (h : SchemeCover π) (e : Y.Isomorphism Z) :
    SchemeCover (π.comp e.inv) := by
  have hz := Commutator.reductive_iso e h.reductive
  exact ⟨hz,central_comp hz h.isogeny (isogeny_of_iso (reverse e)),h.simply.iso e⟩

end
end PhaseTwo.DerivedCover

