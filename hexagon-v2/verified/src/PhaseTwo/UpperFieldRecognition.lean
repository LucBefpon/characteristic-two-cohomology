import PhaseTwo.UpperFieldChoice

/-! # Recognizing a split maximal torus from its geometric chart -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] {σ : (splitTorus K r).Hom G}

theorem closed_descent {f : H.Hom G} (hc : (f.scalarExtension L).ClosedImmersion) :
    f.ClosedImmersion := by
  let b := Scalar.Extends.original K L A
  let h := Scalar.Extends.original K L B
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  intro x
  obtain ⟨y,hy⟩ := hc (Scalar.incl K L B x)
  refine ⟨b.part p y,?_⟩
  have he : ∀ a, (f.scalarExtension L).pull (Scalar.incl K L A a) = Scalar.incl K L B (f.pull a) :=
    f.scalarExtension_pull L 1
  rw [← b.part_natural h f.pull (f.scalarExtension L).pull he,hy,h.part_apply,hp,one_smul]

variable [IsAlgClosed L]

theorem parameter_chart (K : Type) [Field K] [Algebra K L] (r : ℕ) :
    ∃ U : ((splitTorus K r).extendField L).Torus r,
      ∀ t, U.τ t = parameter K t := by
  have hc : (Hom.id (splitTorus K r)).ClosedImmersion := fun x => ⟨x,rfl⟩
  refine ⟨(HeightConjugate.scalar_closed L (asSplit_closed hc)).torus,fun t => ?_⟩
  rw [geometric_torus hc]
  apply ((splitTorus K r).restrictPoint L L).injective
  rw [(Hom.id (splitTorus K r)).scalarExtension_point L]
  rfl

theorem of_geometric_chart [CharP L 2] {T : (G.extendField L).Torus r} (hm : T.Maximal)
    (ht : ∀ t, (σ.scalarExtension L).point (parameter K t) = T.τ t) :
    SplitMaximal L σ := by
  have hr : ((σ.scalarExtension L).point (R := L)).range = T.τ.range := by
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨t,rfl⟩ := parameter_onto K p
      exact ⟨t,(ht t).symm⟩
    rintro ⟨t,rfl⟩
    exact ⟨_,ht t⟩
  refine ⟨closed_descent (L := L) ?_,?_⟩
  · let := splitTorus_finiteType K r
    have sep := ((splitTorus K r).extendField L).separating_of_smooth
      (Smooth.extendField (G := splitTorus K r) L (splitTorus_smooth K r))
    obtain ⟨U,hu⟩ := parameter_chart (L := L) K r
    intro x
    obtain ⟨y,hy⟩ := T.splitMap_closed.surjective (U.splitMap.pull x)
    refine ⟨y,sep fun p => ?_⟩
    obtain ⟨t,rfl⟩ := parameter_onto K p
    rw [← Hom.point_eval,ht,← hu,← T.splitMap_ground,← U.splitMap_ground,
      T.splitMap.hom_eval,U.splitMap.hom_eval,hy]
  intro n S hs
  rw [hr] at hs ⊢
  exact hm S hs

end PhaseTwo.UpperField
