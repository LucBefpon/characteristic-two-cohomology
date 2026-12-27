import PhaseTwo.ManuscriptAtlasJet
import PhaseTwo.ManuscriptEmbeddingComponents
import PhaseTwo.ManuscriptEmbeddingPullNormal

/-!
# Germs, regular pullbacks and stable closed subsets
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

/-- Membership in the local ring, written in the common function field. -/
def Germ (P : Ideal T) (x : E) : Prop :=
  ∃ b a : T, b ∉ P ∧ x * (b : E) = a

theorem germ_iff (h : Stalk P L I) {x : E} : Germ P x ↔ x ∈ L := by
  refine ⟨?_,fun hx => h.present hx⟩
  rintro ⟨b,a,hb,he⟩
  exact (h.satisfies (a := a) (b := b) hb he).choose

theorem stalk_exists [IsFractionRing T E] (hp : P.IsPrime) :
    ∃ (L : Subalgebra K E) (I : Ideal L), Stalk P L I := by
  let := hp
  obtain ⟨I,h⟩ := pull_stalk (L := FractionRing (T ⧸ P)) (E := E) (Ideal.Quotient.mkₐ K P)
  change Stalk (RingHom.ker (Ideal.Quotient.mk P)) _ I at h
  rw [Ideal.mk_ker] at h
  exact ⟨_,I,h⟩

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

/-- Regularity of the action at (1,P) for every point of this chart.
A germ pulls back to a quotient whose denominator is nonzero there. -/
def RegularAction (X : G.AlgebraAction R) (T : Subalgebra K E) : Prop :=
  ∀ (P : Ideal T), P.IsPrime → ∀ x : E, Germ P x →
    ∃ a b : T ⊗[K] A, AffineGroup.specialize T (1 : G.Point K) b ∉ P ∧
      ∀ g : G.Point K, translate X E g x * (AffineGroup.specialize T g b : E) = AffineGroup.specialize T g a

/-- For a point of the closed set and a principal neighborhood, all translates
by elements of H sufficiently close to the identity belong to the same
closed set in that neighborhood. Pullback carries germs to germs. -/
def Stable (X : G.AlgebraAction R) (H : Subgroup (G.Point K)) (Z : Ideal T) : Prop :=
  ∀ (P : Ideal T), P.IsPrime → Z ≤ P → ∀ s : T, s ∉ P →
    ∃ a : A, G.ε a ≠ 0 ∧ ∀ g ∈ H, g.eval a ≠ 0 →
      ∃ Q : Ideal T, Q.IsPrime ∧ Z ≤ Q ∧ s ∉ Q ∧
        ∀ x : E, Germ P x → Germ Q (translate X E g x)

theorem jet_chart (w : G.lie) (a : T ⊗[K] A) :
    Jet w (fun g => AffineGroup.specialize T g a) (Bar.FiniteGroup.slice w.val.lin a) :=
  ⟨a,fun g => (specialize_apply g a).symm,rfl⟩

theorem jet_field (w : G.lie) (a : T ⊗[K] A) :
    Jet w (fun g => (AffineGroup.specialize T g a : E)) (Bar.FiniteGroup.slice w.val.lin a : T) :=
  (jet_chart w a).map T.val.toLinearMap

variable [IsDomain R] [CharP R 2]

theorem RegularAction.derivative (hr : RegularAction X T) (sep : G.separating)
    (hp : P.IsPrime) (w : G.lie) {x : E} (hx : Germ P x) :
    ∃ a b c : T, b ∉ P ∧ diff X E w x * (b : E) = (a : E) - x * c ∧
      ((∀ g, ∃ h : translate X E g x ∈ L, (⟨_,h⟩ : L) ∈ I) → Stalk P L I → a ∈ P) := by
  obtain ⟨a,b,hb,he⟩ := hr P hp x hx
  refine ⟨_,_,_,hb,quotient_rule (jet_field w a) (jet_field w b) sep he,?_⟩
  intro hi hs
  apply (jet_chart w a).subspace sep (P.restrictScalars K)
  intro g
  obtain ⟨hg,hg'⟩ := hi g
  apply (hs.base (AffineGroup.specialize T g a)).choose_spec.mp
  let u : L := ⟨_,(hs.base (AffineGroup.specialize T g b)).choose⟩
  have eq : (⟨_,(hs.base (AffineGroup.specialize T g a)).choose⟩ : L) = (⟨_,hg⟩ : L) * u :=
    Subtype.ext (he g).symm
  rw [eq]
  exact I.mul_mem_right _ hg'

end
end PhaseTwo.ManuscriptEmbedding.Atlas
