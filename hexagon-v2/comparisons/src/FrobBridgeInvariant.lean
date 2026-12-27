import Char2AtlasBaseCase
import QuotAtlasAmbient

/-! Return to the two actual algebras M_V and their restriction maps.
All the affine splitting results below retain the coordinate operators. -/
namespace FrobBridge
open Char2Atlas QuotAtlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 150000

variable {K A R S T M : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing M] [Algebra K M] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Move the equality through the square of actual algebra maps. -/
theorem restriction_eq {u : R →ₐ[K] T} {v : T →ₐ[K] S} {e : R ≃ₐ[K] M} {p : M →ₐ[K] S}
    {C : R →+ R} {D : T →+ T} {B : M →+ M} {V : S →+ S}
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (square : p.comp e.toAlgHom = v.comp u) (hc : ∀ a, D (u a) = u (C a))
    (he : ∀ a, B (e a) = e (C a)) (hl : ∀ t, V (v t) = v (D t)) :
    Function.Surjective p ∧ (∀ m, V (p m) = p (B m)) := by
  have eq (a : R) : p (e a) = v (u a) := DFunLike.congr_fun square a
  constructor
  · intro s
    obtain ⟨t,rfl⟩ := hv s
    obtain ⟨a,rfl⟩ := hu t
    exact ⟨e a,eq a⟩
  intro m
  obtain ⟨a,rfl⟩ := e.surjective m
  rw [he,eq,eq,hl,hc]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}

theorem equiv_charts [Algebra.FiniteType K R] [IsIntegrallyClosed R]
    (red : G.Reductive) {C : R →+ R} (h : OnCharts d X C)
    (e : R ≃ₐ[K] S) (he : X.Equivariant Y e.toAlgHom) :
    ∃ B : S →+ S, (∀ r, B (e r) = e (C r)) ∧ OnCharts d Y B ∧ Base.Splits d Y B := by
  let := h.all.choose
  let : Algebra.FiniteType K S := Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  let := Algebra.FiniteType.isNoetherianRing K R
  let := Algebra.FiniteType.isNoetherianRing K S
  let := Function.Injective.isDomain e.symm.toAlgHom e.symm.injective
  let := IsIntegrallyClosed.of_equiv e.toRingEquiv
  obtain ⟨B,hb,hs⟩ := quotient_charts red he e.surjective (upper_onto he e.bijective F) h
  exact ⟨B,hb,hs,(simultaneous red (Atlas.splitting red hs)).base⟩

abbrev coneM (red : G.Reductive) :=
  Untwist K (G.coneAction red.smooth).firstInvariants

abbrev involutionM (red : G.Reductive) :=
  Untwist K (G.involutionAction red.smooth).firstInvariants

abbrev coneRestriction (red : G.Reductive) (x : Null G) :=
  restrictionM (cone_model red.smooth x.property).equiv

abbrev involutionRestriction (red : G.Reductive) (x : Null G) :=
  restrictionM (group_model red x).equiv

theorem ambient_choices (red : G.Reductive) (p : d.RootGroups)
    {C : Untwist K G.T →+ Untwist K G.T} (h : OnCharts d (G.tateUntwist red.smooth) C) :
    let N := firstUntwist (G.coneAction red.smooth) red.smooth
    let I := firstUntwist (G.involutionAction red.smooth) red.smooth
    Base.Splits d (G.tateUntwist red.smooth) C ∧
    ∃ (P : coneM red →+ coneM red) (Q : involutionM red →+ involutionM red),
      (∀ a, P (coneV red a) = coneV red (C a)) ∧
      (∀ a, Q (involutionV red a) = involutionV red (C a)) ∧
      OnCharts d N P ∧ OnCharts d I Q ∧ Base.Splits d N P ∧ Base.Splits d I Q := by
  let := h.all.choose
  let := finite_untwist_tate red p
  let : IsIntegrallyClosed (Untwist K G.T) := ((CharTwo.theoremA K).at_group G red).tate_ring.normal
  obtain ⟨P,hp,cp,bp⟩ := equiv_charts red h (coneV red) (coneV_equivariant red)
  obtain ⟨Q,hq,cq,bq⟩ := equiv_charts red h (involutionV red) (involutionV_equivariant red)
  exact ⟨(simultaneous red (Atlas.splitting red h)).base,P,Q,hp,hq,cp,cq,bp,bq⟩

#print axioms restriction_eq
#print axioms equiv_charts
#print axioms ambient_choices

end
end FrobBridge
