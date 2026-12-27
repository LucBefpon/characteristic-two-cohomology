import SpringerUniversalLift

/-!
# Characterizing the derived cover by its mapping property

The initial object test against all central isogenies implies the
smoothness and connectedness of the source. If smooth connectedness
is given, existence of maps to the other scheme covers suffices.
-/
noncomputable section
namespace SpringerUniversalComparison
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptSpringer _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptDetect _root_.PhaseTwo.CoverField _root_.PhaseTwo.Rep
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C} {Z : AffineGroup K D}
    {j : H.Hom G} {π : Y.Hom H} {ρ : Z.Hom H} {p : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [Algebra.FiniteType K C]

/-- The only endomorphism over the base is the identity. -/
theorem rigid (p : ℕ) [Fact p.Prime] [CharP K p]
    (hy : SmoothConnected Y) (hπ : CentralIsogeny π)
    (u : Y.Hom Y) (hu : π.comp u = π) : u = Hom.id Y := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let V := Y.extendField L
  let := (hy.extend L).domain p
  let v := u.scalarExtension L
  have he : (π.scalarExtension L).comp v = π.scalarExtension L :=
    (field_comp L u π).symm.trans (congrArg (fun f => f.scalarExtension L) hu)
  have hv : v = Hom.id V := by
    have h : (π.scalarExtension L).point (v.point V.generic) =
        (π.scalarExtension L).point V.generic := congrArg (fun f => f.point V.generic) he
    have ho : Point.extend V.ε V.generic = 1 := by
      apply Point.ext
      exact AlgHom.ext fun a => by rw [Point.one_eval,Algebra.algebraMap_self_apply]; rfl
    have heq : Point.extend V.ε (v.point V.generic) = Point.extend V.ε V.generic := by
      change v.point (Point.extend V.ε V.generic) = Point.extend V.ε V.generic
      rw [ho,map_one]
    have hv := finite_lift_unique ((centralIsogeny_extension_iff L π).mpr hπ) h V.ε heq
    exact Hom.ext (congrArg Point.eval hv)
  apply field_hom_injective L
  change v = _
  rw [hv]
  exact Hom.ext (Scalar.ext L fun a => by
    rw [Hom.scalarExtension_pull]
    rfl)

variable (hj : j.ClosedImmersion) (he : RingHom.ker j.pull.toRingHom = Commutator.ideal G)
    (h : ConnectedReductive p G)
include hj he h

theorem universal [Algebra.FiniteType K D] (hπ : SchemeCover π) (hρ : CentralIsogeny ρ) :
    ∃! f : Y.Hom Z, ρ.comp f = π :=
  SpringerUniversalLift.lift (SpringerSchemeComparison.derived hj he h hπ) π hρ

theorem from_lift [Algebra.FiniteType K D] (hπ : CentralIsogeny π) (hρ : SchemeCover ρ)
    (hs : ∀ u : Y.Hom Y, π.comp u = π → u = Hom.id Y) (f : Y.Hom Z) (hf : ρ.comp f = π) :
    SchemeCover π := by
  obtain ⟨g,hg,_⟩ := universal hj he h hρ hπ
  have hl : g.comp f = Hom.id Y := by
    apply hs
    change (π.comp g).comp f = _
    rw [hg,hf]
  have hr : f.comp g = Hom.id Z := by
    apply (universal hj he h hρ hρ.isogeny).unique
    · change (ρ.comp f).comp g = _
      rw [hf,hg]
    rfl
  let e : Z.Isomorphism Y := ⟨g,f,hr,hl⟩
  rw [←hf]
  exact SpringerGroundComparison.source hρ e

theorem universal_iff :
    SchemeCover π ↔ CentralIsogeny π ∧
      ∀ ⦃D : Type⦄ [CommRing D] [Algebra K D] [Algebra.FiniteType K D] ⦃Z : AffineGroup K D⦄
        (ρ : Z.Hom H), CentralIsogeny ρ → ∃! f : Y.Hom Z, ρ.comp f = π := by
  refine ⟨fun hπ => ⟨hπ.isogeny,fun {_} _ _ _ {_} _ => universal hj he h hπ⟩,?_⟩
  rintro ⟨hπ,lift⟩
  obtain ⟨D,_,_,_,Z,ρ,hρ⟩ := SpringerCorollary.exists_cover hj he h
  obtain ⟨f,hf,_⟩ := lift ρ hρ.isogeny
  exact from_lift hj he h hπ hρ (fun _ hu => (lift π hπ).unique hu rfl) f hf

theorem exists_only_iff :
    SchemeCover π ↔ SmoothConnected Y ∧ CentralIsogeny π ∧
      ∀ ⦃D : Type⦄ [CommRing D] [Algebra K D] [Algebra.FiniteType K D] ⦃Z : AffineGroup K D⦄
        (ρ : Z.Hom H), SchemeCover ρ → ∃ f : Y.Hom Z, ρ.comp f = π := by
  refine ⟨fun hπ => ⟨⟨hπ.reductive.smooth,hπ.reductive.connected⟩,hπ.isogeny,
    fun {_} _ _ _ {_} _ hρ => (universal hj he h hπ hρ.isogeny).exists⟩,?_⟩
  rintro ⟨hy,hπ,lift⟩
  obtain ⟨D,_,_,_,Z,ρ,hρ⟩ := SpringerCorollary.exists_cover hj he h
  obtain ⟨f,hf⟩ := lift ρ hρ
  exact from_lift hj he h hπ hρ (rigid p hy hπ) f hf

theorem compare [Algebra.FiniteType K D] (hπ : SchemeCover π) (hρ : SchemeCover ρ) :
    ∃! e : Y.Isomorphism Z, ρ.comp e.hom = π := by
  obtain ⟨u,hu,hU⟩ := universal hj he h hπ hρ.isogeny
  obtain ⟨v,hv,_⟩ := universal hj he h hρ hπ.isogeny
  have hl : v.comp u = Hom.id Y := by
    apply (universal hj he h hπ hπ.isogeny).unique
    · change (π.comp v).comp u = _
      rw [hv,hu]
    rfl
  have hr : u.comp v = Hom.id Z := by
    apply (universal hj he h hρ hρ.isogeny).unique
    · change (ρ.comp u).comp v = _
      rw [hu,hv]
    rfl
  exact ⟨⟨u,v,hl,hr⟩,hu,fun e he => iso_hom_injective (hU e.hom he)⟩

#print axioms rigid
#print axioms universal
#print axioms universal_iff
#print axioms exists_only_iff
#print axioms compare
end SpringerUniversalComparison
