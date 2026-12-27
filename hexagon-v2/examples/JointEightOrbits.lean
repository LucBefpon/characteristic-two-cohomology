import JointEightTheorem
import FrobBridgeMain

/-! Named applications for Theorem 8.6.
The quotient data are independent of the chosen coordinate operator.
The paired operators and both target families come from one realization. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep
attribute [local instance] ProjBridge.ProjectiveIdeal.fraction ProjBridge.ProjectiveSpace.nonempty
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {B : G.Flag}

/-- Use the upper open, and retain the operator on that open before every target. -/
def OrbitAt {S : Type} [CommRing S] [Algebra K S] (red : G.Reductive) (d : B.Data)
    (Z : G.AlgebraAction S) (z : S →ₐ[K] K) (n : ℕ)
    (C : Untwist K Z.firstInvariants →+ Untwist K Z.firstInvariants) : Prop :=
  let X := firstUntwist Z red.smooth
  let j := firstRoot red Z z
  Z.firstInvariants = Z.lieInvariants ∧ QuotientConclusion Z z X j n ∧
  Base.Splits d X C ∧
    ∃ m : SourceAndTargets red d X j C (orbits X),
      letI := m.choose
      let O := openSpec K (zariski (charts j))
      let Q := FractionRing (Untwist K Z.firstInvariants)
      let ρ₀ := translatedOpen Q (onSource_spec m Q).choose
      FrobBridge.Canonical d ρ₀ (algebraMap K (O.obj ⊤)) (marked m) ∧
      ∀ (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D] (P : LRS K Y) (M : LRS K D)
        [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
        (b : Binary P (Spec K A) M) (a : LRS.Hom M P) (i : LRS.Hom O P)
        (aff : AffineOpens P), Separated P → i.IsOpenImmersion → TargetBridge.Equivariant X b a i →
        let h := aff.locally
        let g := h.generic
        let c := g.cover h
        letI := local_of_cover c.charts c.cover
        ∃ (ρ : G.Point K → (absoluteSpace P ≅ absoluteSpace P))
          (ψ : (absoluteSpace P).FromFrob),
          (∀ v, arrow i ≫ (ρ v).hom = (ρ₀ v).hom ≫ arrow i ∧
            ∀ t, arrow (g.slice h b a t v) = arrow (g.chartMap h t) ≫ (ρ v).hom) ∧
          (∀ φ, Along (arrow i) (marked m) φ ↔ φ = ψ) ∧
          FrobBridge.Canonical d ρ (algebraMap K (P.obj ⊤)) ψ ∧
          (∀ Z : Set Y, IsClosed Z → (∀ v : G.Point K, Set.MapsTo (atGroup b a v) Z Z) → Stable ψ Z) ∧
          (∀ Z : IrreducibleCloseds Y, Order.coheight Z = 1 →
            (∀ v ∈ B.plus, Set.MapsTo (atGroup b a v) (Z : Set Y) (Z : Set Y)) →
            Stable ψ (Z : Set Y)) ∧
          (∀ y : Y,
            let W := Set.range fun v : G.Point K => atGroup b a v y
            let Z := FrobBridge.Closed.space (representatives c.charts c.cover)
              (show IsClosed (closure W) from isClosed_closure)
            ∀ z : Z.pts, IsDomain (Z.stalk z) ∧ IsIntegrallyClosed (Z.stalk z)) ∧
          ∀ (ι : Type) [Finite ι] (J : ProjBridge.ProjectiveSpace ι K) (k : J.Active)
            (f : LRS.Hom P (model (J.cover k))), f.IsOpenImmersion → Function.Surjective f.pt →
            ProjBridge.GloballyFRegular g.sheaf

/-- Keep one cup operator across all paired marks. -/
theorem paired_embeddings (red : G.Reductive) (d : B.Data) :
    ∃ D : Untwist K G.H →+ Untwist K G.H, ∀ x : Null G,
      let L := lieAct red x
      let I := groupAction red x
      reduced I (groupPoint red x) = reduced L (atRep x.property) ∧
      ∃ (n : ℕ) (V : Untwist K (lieRing red x) →+ Untwist K (lieRing red x))
        (W : Untwist K (groupRing red x) →+ Untwist K (groupRing red x))
        (e : Untwist K (lieRing red x) ≃ₐ[K] Untwist K (groupRing red x)),
        (∀ r, V (lieU red x r) = lieU red x (D r)) ∧
        (∀ r, W (groupU red x r) = groupU red x (D r)) ∧
        Matched (firstUntwist L red.smooth) (firstUntwist I red.smooth)
          (lieRoot red x) (groupRoot red x) e ∧
        (∀ r, W (e r) = e (V r)) ∧
        OrbitAt red d L (atRep x.property) n V ∧
        OrbitAt red d I (groupPoint red x) n W := by
  obtain ⟨_,_,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pairs⟩ :=
    FrobBridge.simultaneous_sheaves red d
  refine ⟨D,?_⟩
  intro x
  obtain ⟨hl,hg,hr,n,ql,qg⟩ := QuotAtlas.paired_quotients red d x
  obtain ⟨V,W,e,hv,hw,he,_,_,_,_,_,_,_,_,hm,bl,bi,l,i,_⟩ := pairs x
  exact ⟨hr,n,V,W,e,hv,hw,hm,he,
    ⟨hl,ql,bl,l,orbit_embedding bl l⟩,⟨hg,qg,bi,i,orbit_embedding bi i⟩⟩

/-- The input involution may be the identity. -/
theorem involution_embeddings (red : G.Reductive) (d : B.Data)
    (t : {t : G.Point K // t^2 = 1}) :
    let x := psiPoint red t
    let I := groupAction red x
    expPoint red x = t ∧
    I.schemeStabilizer (groupPoint red x) =
      (G.involutionAction red.smooth).schemeStabilizer (involutionEval t.val t.property) ∧
    ∃ (n : ℕ) (W : Untwist K (groupRing red x) →+ Untwist K (groupRing red x)),
      OrbitAt red d I (groupPoint red x) n W := by
  obtain ⟨ht,hstab,_⟩ := QuotAtlas.any_involution red d t
  obtain ⟨_,n,_,W,_,_,_,_,_,_,g⟩ := (paired_embeddings red d).choose_spec (psiPoint red t)
  exact ⟨ht,hstab,n,W,g⟩

#print axioms OrbitAt
#print axioms paired_embeddings
#print axioms involution_embeddings
end JointEight
end
