import JointEightCanonical
import JointEightClosed
import JointEightEquivariance
import JointEightExtension
import JointEightProjective

/-! One marked source before all embeddings. The projective hypothesis
is used only at the end and concerns the very same locally ringed P. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
attribute [local instance] ProjBridge.ProjectiveIdeal.fraction ProjBridge.ProjectiveSpace.nonempty
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 190000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {C : R →+ R}

/-- The inputs base and m are the paired witnesses in RealizedPair.
No atlas, target field, action on the projective model, or splitting
on an embedding is required. -/
theorem orbit_embedding (base : Base.Splits d X C)
    (m : SourceAndTargets red d X j C (orbits X)) :
    letI := m.choose
    let O := openSpec K (zariski (charts j))
    let Q := FractionRing R
    let ρ₀ := translatedOpen Q (onSource_spec m Q).choose
    FrobBridge.Canonical d ρ₀ (algebraMap K (O.obj ⊤)) (marked m) ∧
    ∀ (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D] (P : LRS K Y) (M : LRS K D)
      [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
      (b : Binary P (Spec K A) M) (a : LRS.Hom M P) (i : LRS.Hom O P)
      (aff : AffineOpens P), Separated P → i.IsOpenImmersion → Equivariant X b a i →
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
          ProjBridge.GloballyFRegular g.sheaf := by
  let := m.choose
  intro O Q ρ₀
  refine ⟨marked_canonical Q m,?_⟩
  intro Y D _ _ P M _ _ _ b a i aff sep hi he h g c
  let := local_of_cover c.charts c.cover
  obtain ⟨al,tw,fr,o,α,ψ,hc,mv,extra,hall⟩ := at_embedding base m aff sep hi he
  obtain ⟨_,hn,hG⟩ := extra
  have ho : (hi.image : Set Y).Nonempty := target_nonempty hi.param.symm m.choose_spec.choose
  have t := hall Q
  refine ⟨translationOn g h α,actual g ψ,
    fun v => ⟨action_square g hi o hc ho h α mv he Q (onSource_spec m Q).choose v,
      translation_slice g h α mv hi o hc ho he v⟩,
    extension_iff g h m Q i t,actual_canonical g h α t.canonical,?_,?_,?_,?_⟩
  · intro Z hz hv
    apply actual_stable g h
    apply t.group Z hz
    intro v _
    rw [← funext (mv v)]
    exact hv v
  · intro Z hz hv
    apply actual_stable g h
    apply t.borel Z hz
    intro v hv'
    rw [← funext (mv v)]
    exact hv v hv'
  · intro y W Z z
    have hw : W = α.orbit y := congrArg Set.range (funext fun v => mv v y)
    have n : NormalAlong g.sheaf.stalks (closure W) := by
      rw [hw]
      exact hn y
    exact n z.val z.property
  · intro ι _ J k f hf hs
    exact global_of_locus g h hG J k hf hs

#print axioms orbit_embedding
end JointEight
end
