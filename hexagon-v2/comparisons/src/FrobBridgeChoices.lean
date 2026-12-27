import FrobBridgeRows
import QuotAtlasMatched

/-! Retain the common operators through the Tate-to-cup isomorphism and
both families of quotient maps, then apply the sheaf results to them. -/
namespace FrobBridge
open Char2Atlas QuotAtlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.FaceData CharTwo.Extension.OrbitGeometry
open PhaseTwo.Orbit PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Keep the equation suppressed by the existential cup_charts. -/
theorem cup_targets (red : G.Reductive) {C : Untwist K G.T →+ Untwist K G.T}
    (h : OnCharts d (G.tateUntwist red.smooth) C) :
    ∃ D : Untwist K G.H →+ Untwist K G.H,
      (∀ r, D (cupMap red r) = cupMap red (C r)) ∧ OnCharts d (G.cupUntwist red.smooth) D := by
  have ha := (CharTwo.theoremA K).at_group G red
  let := ha.cohomology_ring.finite
  let := ha.tate_ring.finite
  let : IsDomain (Untwist K G.H) := ha.cohomology_ring.domain
  let : IsNoetherianRing (Untwist K G.H) := Algebra.FiniteType.isNoetherianRing K G.H
  let : IsNoetherianRing (Untwist K G.T) := Algebra.FiniteType.isNoetherianRing K G.T
  let : IsIntegrallyClosed (Untwist K G.T) := ha.tate_ring.normal
  exact quotient_charts red (cup_equivariant red) (cup_bijective red).2
    (upper_onto (cup_equivariant red) (cup_bijective red) F) h

omit [CharP K 2] [IsAlgClosed K] in
theorem quotient_triangle {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T]
    {p : R →ₐ[K] S} {q : R →ₐ[K] T} {e : S →ₐ[K] T}
    {D : R →+ R} {V : S →+ S} {W : T →+ T}
    (hp : Function.Surjective p) (he : e.comp p = q)
    (hv : ∀ r, V (p r) = p (D r)) (hw : ∀ r, W (q r) = q (D r)) :
    ∀ s, W (e s) = e (V s) := by
  intro s
  obtain ⟨r,rfl⟩ := hp s
  have eq (a : R) : e (p a) = q a := DFunLike.congr_fun he a
  rw [hv,eq,eq,hw]

def Paired (red : G.Reductive) (d : F.Data) (D : Untwist K G.H →+ Untwist K G.H)
    (x : Null G) : Prop :=
  let L := firstUntwist (lieAct red x) red.smooth
  let I := firstUntwist (groupAction red x) red.smooth
  ∃ (V : Untwist K (lieRing red x) →+ Untwist K (lieRing red x))
    (W : Untwist K (groupRing red x) →+ Untwist K (groupRing red x))
    (e : Untwist K (lieRing red x) ≃ₐ[K] Untwist K (groupRing red x)),
    Matched L I (lieRoot red x) (groupRoot red x) e ∧ e.toAlgHom.comp (lieU red x) = groupU red x ∧
    (∀ a, V (lieU red x a) = lieU red x (D a)) ∧
    (∀ a, W (groupU red x a) = groupU red x (D a)) ∧
    (∀ a, W (e a) = e (V a)) ∧ OnCharts d L V ∧ OnCharts d I W ∧
    SourceAndTargets red d L (lieRoot red x) V (orbits L) ∧
    SourceAndTargets red d I (groupRoot red x) W (orbits I)

theorem paired_targets (red : G.Reductive) {D : Untwist K G.H →+ Untwist K G.H}
    (h : OnCharts d (G.cupUntwist red.smooth) D) (x : Null G) : Paired red d D x := by
  obtain ⟨_,⟨_,hl,hg⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨V,hv,cv⟩ := face_charts (lieU_equiv red x) hl h
  obtain ⟨W,hw,cw⟩ := face_charts (groupU_equiv red x) hg h
  obtain ⟨e,⟨hm,he⟩,_⟩ := paired_iso red d x
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,_,rl,_,rg,_⟩ := paired_rows red d x
  obtain ⟨al,ag⟩ := Char2Atlas.theorem8_6 red d x
  exact ⟨V,W,e,hm,he,hv,hw,quotient_triangle (lieU_surj red x) he hv hw,cv,cw,
    marked_targets red rl cv al.2.2.2,marked_targets red rg cw ag.2.2.2⟩

/-- One initial operator, every dense parameter, and both sides at all
marks. The group and flag data are the only inputs. -/
theorem coordinated (red : G.Reductive) (d : F.Data) :
    ∃ (_ : d.RootGroups) (C : Untwist K G.T →+ Untwist K G.T)
      (D : Untwist K G.H →+ Untwist K G.H),
      OnCharts d (G.tateUntwist red.smooth) C ∧ OnCharts d (G.cupUntwist red.smooth) D ∧
      (∀ a, D (cupMap red a) = cupMap red (C a)) ∧
      (∀ p : d.RootGroups, ∃ hn : p.n^2 = 1,
        let X := G.tateUntwist red.smooth
        Chart p X (G.σ.comp (tateRoot red hn)) ∧
        SourceAndTargets red d X (tateRoot red hn) C (splittingOnly X)) ∧
      ∀ x : Null G, Paired red d D x := by
  obtain ⟨p,_,C,_,hc⟩ := PhaseTwo.ManuscriptEmbedding.lemma8_1 red d
  obtain ⟨D,hcd,hd⟩ := cup_targets red hc
  exact ⟨p,C,D,hc,hd,hcd,dense_targets red hc,paired_targets red hd⟩

#print axioms cup_targets
#print axioms quotient_triangle
#print axioms paired_targets
#print axioms coordinated

end
end FrobBridge
