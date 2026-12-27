import SpringerDerivedReductive

/-!
# Comparison at the morphism level

A manuscript map factors uniquely through the scheme commutator,
and the factor is a finite faithfully flat central cover. Conversely a
scheme cover composed with that closed immersion gives a manuscript
map. The characteristic-two direction uses the release's original
theorem via the unique identification of the commutator schemes.
-/
noncomputable section
namespace SpringerSchemeComparison
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptSpringer _root_.PhaseTwo.ManuscriptDetect
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Rep
open SpringerGroundComparison
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option synthInstance.maxHeartbeats 155000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C}
    {j : H.Hom G} {ρ : Y.Hom H} {π : Y.Hom G} {p : ℕ}

theorem target (hρ : SchemeCover ρ) (e : H.Isomorphism G) : SchemeCover (e.hom.comp ρ) := by
  have he : (trivial Y).map (along e) ρ = e.hom.comp ρ := Hom.ext (AlgHom.ext fun _ => rfl)
  rw [←he]
  exact (trivial Y).cover (along e) hρ

theorem legacy_two (h : ConnectedReductive 2 G) : G.Reductive := by
  refine ⟨h.group.smooth,h.group.connected,?_⟩
  intro L _ _ _ U hn he hc hu
  let e := (G.restrictPoint L L).symm
  have hh : (G.extendField L).Closed (U.map e.toMonoidHom : Set ((G.extendField L).Point L)) := by
    rw [Subgroup.map_equiv_eq_comap_symm']
    exact he.restrictPoint L
  have hb : U.map e.toMonoidHom = ⊥ := by
    apply h.radical L _ (hn.map e.toMonoidHom e.surjective) hh (hc.restrictPoint_symm_image L)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := hu x hx
    exact ⟨n,by rw [←map_pow,hn,map_one]⟩
  exact Subgroup.map_injective (f := e.toMonoidHom) e.injective (hb.trans (Subgroup.map_bot _).symm)

variable [Fact p.Prime] [CharP K p]

theorem legacy [Algebra.FiniteType K A] (h : ConnectedReductive p G) : G.Reductive := by
  by_cases ho : p = 2
  · subst p
    exact legacy_two h
  exact SpringerLegacyRadical.reductive ho h.group

variable [Algebra.FiniteType K A] [Algebra.FiniteType K C]

theorem scheme_image (h : DerivedIsogeny p π) :
    RingHom.ker π.pull.toRingHom = Commutator.ideal G := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (h.source.group.extend L).domain p
  let := (h.target.group.extend L).domain p
  have e := (π.scalarExtension L).ker_eq_vanish (Y.extendField L).separating_of_reduced
  rw [h.image L,←Commutator.ideal_hull (G.extendField L).separating_of_reduced] at e
  apply Ideal.ext
  intro a
  rw [←(Scalar.Extends.original K L A).map_mem_iff (I := Commutator.ideal G),
    Commutator.ideal_extend,←e]
  change π.pull a = 0 ↔ extensionMap L π.pull (1 ⊗ₜ[K] a) = 0
  rw [extensionMap_right]
  exact ⟨fun he => (congrArg (Scalar.incl K L C) he).trans (map_zero _),fun he =>
    (Scalar.Extends.original K L C).injective (he.trans (map_zero _).symm)⟩

variable (hj : j.ClosedImmersion) (he : RingHom.ker j.pull.toRingHom = Commutator.ideal G)
include hj he

theorem factor_isogeny (h : DerivedIsogeny p (j.comp ρ)) : CentralIsogeny ρ := by
  let := hj.finite_type
  refine ⟨RingHom.Finite.of_comp_finite (f := j.pull.toRingHom) (g := ρ.pull.toRingHom) h.finite,
    ?_,?_⟩
  · let L := AlgebraicClosure K
    let := charP_of_injective_algebraMap (algebraMap K L).injective p
    let := (h.source.group.extend L).domain p
    let := SpringerDerivedSubgroup.domain hj he h.target L
    have hs : Function.Surjective ((ρ.scalarExtension L).point (R := L)) := by
      intro y
      have hy : (j.scalarExtension L).point y ∈ (((j.comp ρ).scalarExtension L).point (R := L)).range := by
        rw [h.image L,←(SpringerDerivedSubgroup.image hj he h.target L).derived]
        exact ⟨y,rfl⟩
      rw [FrobeniusAction.scalar_comp] at hy
      obtain ⟨z,hz⟩ := hy
      exact ⟨z,(ABReview.closed_scalar L hj).injective hz⟩
    exact faithful_of_extensionMap L ρ.pull
      (SpringerSmoothMaps.faithful (H.extendField L).separating_of_reduced hs)
  intro R _ _ x hx
  apply h.central R
  change j.point (ρ.point x) = 1
  rw [hx,map_one]

theorem factor (h : DerivedIsogeny p π) :
    ∃! ρ : Y.Hom H, SchemeCover ρ ∧ j.comp ρ = π := by
  obtain ⟨ρ,hρ,hu⟩ := hj.factor π (by
    rw [hj.points]
    change RingHom.ker j.pull.toRingHom ≤ RingHom.ker π.pull.toRingHom
    rw [he,scheme_image h])
  have hc : DerivedIsogeny p (j.comp ρ) := hρ.symm ▸ h
  exact ⟨ρ,⟨⟨legacy h.source,factor_isogeny hj he hc,
    (SpringerCoverComparison.categorical h).2⟩,hρ⟩,fun f hf => hu f hf.2⟩

omit [Algebra.FiniteType K C] [Fact p.Prime] [CharP K p] in
theorem identify_two [CharP K 2] (red : G.Reductive) :
    ∃ e : H.Isomorphism (Commutator.group red), (Commutator.incl red).comp e.hom = j := by
  obtain ⟨u,v,h,_,hl,hr⟩ := hj.unique_of_range (Commutator.closed red) (by
    intro S _ _
    apply Subgroup.ext
    intro x
    rw [hj.points,he,Commutator.points])
  exact ⟨⟨u,v,hl,hr⟩,h⟩

theorem derived (h : ConnectedReductive p G) (hρ : SchemeCover ρ) : DerivedIsogeny p (j.comp ρ) := by
  by_cases ho : p = 2
  · subst p
    have red := legacy_two h
    obtain ⟨e,he⟩ := identify_two hj he red
    have hc := DerivedIsogeny.two red (target hρ e)
    change DerivedIsogeny 2 (((Commutator.incl red).comp e.hom).comp ρ) at hc
    rwa [he] at hc
  exact SpringerDerivedReductive.derived hj he h ho hρ

/-- No finiteness, image, centrality, root coordinates or perfectness
is presumed of π on the right. All are part of the equivalence. -/
theorem comparison : DerivedIsogeny p π ↔ ConnectedReductive p G ∧
    ∃! ρ : Y.Hom H, SchemeCover ρ ∧ j.comp ρ = π := by
  refine ⟨fun h => ⟨h.target,factor hj he h⟩,?_⟩
  rintro ⟨h,ρ,⟨hρ,rfl⟩,_⟩
  exact derived hj he h hρ

#print axioms target
#print axioms legacy_two
#print axioms scheme_image
#print axioms factor_isogeny
#print axioms factor
#print axioms derived
#print axioms comparison
end SpringerSchemeComparison
