import FrobBridgeAtlas
import QuotAtlasIntertwine

/-! The source is the actual quotient open.  Its morphism to the covered
target has precisely the pullback used by QuotAtlas.PullsOperator. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
noncomputable section
set_option autoImplicit false

variable {K R E Q Y ι : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    [Field E] [Algebra K E] [TopologicalSpace Y] {U : Set R}

def source (K Q : Type) [Field K] [CharP K 2] [Algebra K R]
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    (U : Set R) : Space :=
  letI := Base.localRings K R Q
  atlas _ (open_reps K Q U)

def sourceEquiv : Operator (openRings K Q U) 1 ≃ (source K Q U).FromFrob :=
  letI := Base.localRings K R Q
  operatorEquiv (open_reps K Q U)

variable {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T)
    (f : RingedMap P.stalks (openRings K Q U))

def immersion : source K Q U ⟶ supplied a :=
  letI := Base.localRings K R Q
  intoSupplied a (open_reps K Q U) f

theorem immersion_iff (ψ : P.FMap) (σ : Operator (openRings K Q U) 1) :
    Along (immersion a f) (sourceEquiv σ) (givenEquiv a ψ) ↔ PullsOperator a f ψ σ :=
  along_iff _ _ _

theorem interior (hf : Topology.IsOpenEmbedding f.pt) (hs : StalkIso f)
    (V : Opens Y) (hv : (V : Set Y) ⊆ Set.range f.pt) :
    Function.Bijective ((immersion a f).app V) :=
  (interior_bijective (representatives a.charts a.cover) hf hs hv).comp (a.equiv V).bijective

theorem immersion_stalk (hs : StalkIso f) (x : zariski U) :
    ∃ e : P.stalks (f.pt x) ≃+* openRings K Q U x,
      ∀ (V : Opens Y) (h : f.pt x ∈ V) (s : P.obj V),
        e ((supplied a).germ h s) =
          (source K Q U).germ (U := preimage f.cont V) (x := x) h ((immersion a f).app V s) := by
  obtain ⟨e,he⟩ := hs x
  exact ⟨e.toRingEquiv,fun V h s => he V h (a.equiv V s)⟩

/-- Agreement is checked on the original coordinates, even for a competitor
which is just a module sheaf map, with no normalization or canonicity. -/
theorem along_coordinates [IsDomain R] {O : Opens Y} {e : R →ₐ[K] P.obj O} {C : R →+ R}
    (hs : StalkIso f) (ho : (O : Set Y) = Set.range f.pt)
    (he : ∀ r, f.app O (a.equiv O (e r)) = restrict le_top (openCoord K Q U r))
    (σ : Operator (openRings K Q U) 1)
    (hσ : ∀ r, σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r))
    (ψ : (supplied a).FromFrob) :
    Along (immersion a f) (sourceEquiv σ) ψ ↔
      ∀ r, sectionsOf ψ O (e r) = e (C r) :=
  (immersion_iff a f ((givenEquiv a).symm ψ) σ).trans
    (pulls_iff a f hs ho he hσ)

#print axioms sourceEquiv
#print axioms immersion_iff
#print axioms interior
#print axioms immersion_stalk
#print axioms along_coordinates

end
end FrobBridge
