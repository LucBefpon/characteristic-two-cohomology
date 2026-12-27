import SpringerAscent
import SpringerUniversalComparison

/-!
# Base change and reflection for the actual derived cover

The comparison is valid after every field extension, including
transcendental ones. To reflect a cover, construct one over the
ground field, lift to the test isogeny there and use uniqueness to
see that this particular lift becomes an isomorphism.
-/
noncomputable section
namespace SpringerBaseChange
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptSpringer _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptDetect _root_.PhaseTwo.Rep
open SpringerUniversalComparison
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C} {Z : AffineGroup K D}
    {j : H.Hom G} {π : Y.Hom H} {ρ : Z.Hom H} {σ : Y.Hom G} {p : ℕ}

variable (L : Type) [Field L] [Algebra K L]

theorem iso_reflect (u : Y.Hom Z) (e : (Y.extendField L).Isomorphism (Z.extendField L))
    (he : e.hom = u.scalarExtension L) : ∃ v : Y.Isomorphism Z, v.hom = u := by
  have hi : Function.Injective u.pull := by
    intro a b hab
    apply (Scalar.Extends.original K L D).injective
    apply e.coordinates.injective
    change e.hom.pull (1 ⊗ₜ[K] a) = e.hom.pull (1 ⊗ₜ[K] b)
    rw [he,Hom.scalarExtension_pull,Hom.scalarExtension_pull,hab]
  have hs : Function.Surjective u.pull := by
    intro a
    obtain ⟨b,hb⟩ := e.coordinates.surjective (Scalar.incl K L C a)
    change e.hom.pull b = _ at hb
    rw [he] at hb
    exact (Scalar.Extends.original K L D).range_descend (Scalar.Extends.original K L C)
      u.pull (u.scalarExtension L).pull (extensionMap_right L u.pull) hb
  exact tower_iso (Hom.id Y) u (fun _ _ t => t) hi
    (le_antisymm (fun a _ => hs a) (fun a _ => ⟨a,rfl⟩))

theorem image_reflect (σ : Y.Hom G) (he : RingHom.ker (σ.scalarExtension L).pull.toRingHom =
    Commutator.ideal (G.extendField L)) :
    RingHom.ker σ.pull.toRingHom = Commutator.ideal G := by
  apply Ideal.ext
  intro a
  rw [←(Scalar.Extends.original K L A).map_mem_iff (I := Commutator.ideal G),
    Commutator.ideal_extend,←he]
  change σ.pull a = 0 ↔ extensionMap L σ.pull (1 ⊗ₜ[K] a) = 0
  rw [extensionMap_right]
  exact ⟨fun h => (congrArg (Scalar.incl K L C) h).trans (map_zero _),fun h =>
    (Scalar.Extends.original K L C).injective (h.trans (map_zero _).symm)⟩

section Derived
variable (hj : j.ClosedImmersion) (he : RingHom.ker j.pull.toRingHom = Commutator.ideal G)
include hj he

theorem ideal : RingHom.ker (j.scalarExtension L).pull.toRingHom =
    Commutator.ideal (G.extendField L) := by
  have h := SpringerDerivedSubgroup.scalar_criterion hj he L
  apply le_antisymm
  · intro a ha
    rw [Commutator.mem]
    intro S _ _ x hx
    have hm := (h S x).mpr (fun _ hu => Commutator.mem.mp hu S x hx)
    exact ((ABReview.closed_scalar L hj).points x).mp hm ha
  exact (h _ _).mp ⟨(H.extendField L).generic,rfl⟩

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    (h : ConnectedReductive p G)
include h

theorem cover (hπ : SchemeCover π) : SchemeCover (π.scalarExtension L) :=
  ⟨hπ.reductive.extendField L,(centralIsogeny_extension_iff L π).mpr hπ.isogeny,
    SpringerAscent.ascend (SpringerSchemeComparison.derived hj he h hπ) L⟩

theorem cover_iff : SchemeCover (π.scalarExtension L) ↔ SchemeCover π := by
  refine ⟨fun hπ => ?_,cover L hj he h⟩
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have ci := (centralIsogeny_extension_iff L π).mp hπ.isogeny
  obtain ⟨D,_,_,_,Z,ρ,hρ⟩ := SpringerCorollary.exists_cover hj he h
  obtain ⟨u,hu,_⟩ := universal hj he h hρ ci
  have hl := cover L hj he h hρ
  have hj' := ABReview.closed_scalar L hj
  have he' := ideal L hj he
  have h' := SpringerAscent.extend h L
  obtain ⟨e,heq,_⟩ := SpringerUniversalComparison.compare hj' he' h' hl hπ
  have hv : e.hom = u.scalarExtension L := by
    apply (universal hj' he' h' hl hπ.isogeny).unique heq
    rw [← FrobeniusAction.scalar_comp,hu]
  obtain ⟨v,hv⟩ := iso_reflect L u e hv
  have eq : ρ.comp v.inv = π := by
    rw [←hu,←hv]
    change π.comp (v.hom.comp v.inv) = _
    rw [v.right]
    rfl
  rw [←eq]
  exact SpringerGroundComparison.source hρ v

end Derived

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [Algebra.FiniteType K C]

theorem derived (hs : DerivedIsogeny p σ) : DerivedIsogeny p (σ.scalarExtension L) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨U,hU⟩ := SpringerDerivedSubgroup.equations p hs.target.group
  have he := U.kernel.trans hU
  obtain ⟨π,⟨hπ,rfl⟩,_⟩ := SpringerSchemeComparison.factor U.immersion he hs
  rw [FrobeniusAction.scalar_comp]
  exact SpringerSchemeComparison.derived (ABReview.closed_scalar L U.immersion)
    (ideal L U.immersion he) (SpringerAscent.extend hs.target L) (cover L U.immersion he hs.target hπ)

theorem derived_iff (h : ConnectedReductive p G) :
    DerivedIsogeny p (σ.scalarExtension L) ↔ DerivedIsogeny p σ := by
  refine ⟨fun hs => ?_,derived L⟩
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨U,hU⟩ := SpringerDerivedSubgroup.equations p h.group
  have he := U.kernel.trans hU
  have hi := image_reflect L σ (SpringerSchemeComparison.scheme_image hs)
  obtain ⟨π,hπ,_⟩ := U.immersion.factor σ (by
    rw [U.immersion.points]
    exact le_of_eq (he.trans hi.symm))
  have h' := ABReview.closed_scalar L U.immersion
  obtain ⟨ρ,⟨hρ,e⟩,_⟩ := SpringerSchemeComparison.factor h' (ideal L U.immersion he) hs
  have eq : ρ = π.scalarExtension L := by
    obtain ⟨_,_,hu⟩ := h'.factor (σ.scalarExtension L) ⟨ρ.point (Y.extendField L).generic,
      congrArg (fun f : (Y.extendField L).Hom (G.extendField L) => f.point (Y.extendField L).generic) e⟩
    exact (hu ρ e).trans (hu _ ((FrobeniusAction.scalar_comp L π U.incl).symm.trans
      (congrArg (fun f => f.scalarExtension L) hπ))).symm
  rw [eq] at hρ
  rw [←hπ]
  exact SpringerSchemeComparison.derived U.immersion he h ((cover_iff L U.immersion he h).mp hρ)

#print axioms iso_reflect
#print axioms image_reflect
#print axioms ideal
#print axioms cover
#print axioms cover_iff
#print axioms derived
#print axioms derived_iff
end SpringerBaseChange
