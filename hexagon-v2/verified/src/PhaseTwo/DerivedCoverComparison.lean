import PhaseTwo.DerivedCoverSemisimple

/-!
# Simply connectedness tested on arbitrary smooth connected central covers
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

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {π : Y.Hom G}

/-- Over the algebraic closure the connected normal unipotent subgroup
lands in a finite kernel. Its generic point is then constant. -/
theorem trivial_radical_cover [IsAlgClosed K] (red : G.Reductive)
    (hπ : CentralIsogeny π) : Hull.RationalRadical Y := by
  intro S hn he hc hu
  let := Hull.domain S hc
  let z : Y.Point (Hull.Coord S) := ⟨Hull.π S⟩
  have hz : π.point z = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply Hull.separating S
    intro x
    have hx : (Hull.incl S).point x ∈ S :=
      (Hull.rational S he).le ⟨x,rfl⟩
    have h := Cover.kill_unipotent red hπ.point_surjective hn hu hx
    change x.eval (Hull.π S (π.pull a)) = _
    rw [Point.one_eval,x.eval.commutes]
    exact congrArg (fun t => t.eval a) h
  have he' : Point.extend (Hull.scheme S).ε z = 1 :=
    (Hull.incl S).point.map_one
  have hz' := finite_lift_constant hπ hz (Hull.scheme S).ε he'
  apply (Subgroup.eq_bot_iff_forall S).mpr
  intro x hx
  change Point.extend (Hull.member S hx).eval z = 1
  rw [hz',map_one]

theorem reductive_of_isogeny (red : G.Reductive) (hπ : CentralIsogeny π)
    (hs : Y.Smooth) (hc : Y.GeometricallyConnected) : Y.Reductive := by
  let L := AlgebraicClosure K
  apply Reductive.descend (L := L)
  apply ((Y.extendField L).reductive_iff_closed).mpr
  exact ⟨Smooth.reduced (G := Y.extendField L) (Smooth.extendField (G := Y) L hs),
    hc.extendField L L,trivial_radical_cover (red.extendField L)
      ((centralIsogeny_extension_iff L π).mpr hπ)⟩

omit [Algebra.FiniteType K B] in
theorem simplyConnected_iff_smooth (red : G.Reductive) :
    SimplyConnected G ↔
      ∀ ⦃U : Type⦄ [CommRing U] [Algebra K U] [Algebra.FiniteType K U]
        ⦃X : AffineGroup K U⦄ (ρ : X.Hom G),
        X.Smooth → X.GeometricallyConnected → CentralIsogeny ρ →
        ∃ e : X.Isomorphism G, e.hom = ρ := by
  constructor
  · intro h U _ _ _ X ρ hs hc hρ
    exact h ρ (reductive_of_isogeny red hρ hs hc) hρ
  intro h U _ _ _ X ρ redX hρ
  exact h ρ redX.smooth redX.connected hρ

omit [Algebra.FiniteType K B] in
theorem simplyConnected_iff_semisimple (hs : Semisimple G) :
    SimplyConnected G ↔
      ∀ ⦃U : Type⦄ [CommRing U] [Algebra K U] [Algebra.FiniteType K U]
        ⦃X : AffineGroup K U⦄ (ρ : X.Hom G),
        Semisimple X → CentralIsogeny ρ →
        ∃ e : X.Isomorphism G, e.hom = ρ := by
  constructor
  · intro h U _ _ _ X ρ hX hρ
    exact h ρ hX.reductive hρ
  intro h U _ _ _ X ρ redX hρ
  exact h ρ ((semisimple_isogeny_iff hs.reductive redX hρ).mpr hs) hρ
end
end PhaseTwo.DerivedCover

