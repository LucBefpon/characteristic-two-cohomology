import IndBFinite
import IndBExactCover

/-!
The actual G/D and G ×ᴰ A¹ satisfy the affine fppf sheaf test. In this
statement fppf is expressed solely in terms of exact sequences of modules
and finite presentation. The family may be empty.
-/
noncomputable section
namespace IndB
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def Fppf (i : R →ₐ[K] S) : Prop :=
  (letI := i.toAlgebra; ExactTest R S) ∧ i.toRingHom.FinitePresentation

/-- Descent for all finite affine families whose disjoint union is fppf
over the base. Agreements are tested on every affine over each overlap. -/
def Sheaf (P : Presentation K) : Prop :=
  ∀ {R ι : Type} [CommRing R] [Algebra K R] [Finite ι] (S : ι → Type)
    [∀ i, CommRing (S i)] [∀ i, Algebra K (S i)]
    (f : ∀ i, R →ₐ[K] S i), Fppf (AlgHom.pi f) →
      ∀ (p : ∀ i, P.Space (S i)),
        (∀ {V : Type} [CommRing V] [Algebra K V] (i j : ι)
          (u : S i →ₐ[K] V) (v : S j →ₐ[K] V), u.comp (f i) = v.comp (f j) →
            (p i).res u = (p j).res v) →
          ∃! z : P.Space R, ∀ i, z.res (f i) = p i

theorem sheaf_of_parts {P : Presentation K} (H : Disjoint.Parts P) : Sheaf P := by
  intro R ι _ _ _ S _ _ f hf p h
  exact Disjoint.family H f ((cover_iff _).mpr hf) p h

variable {G : AffineGroup K A} {D : AffineGroup K B} {j : D.Hom G}
  (hj : j.ClosedImmersion) (χ : D.NaturalCharacter)

theorem flag_sheaf : Sheaf (cosets hj) := sheaf_of_parts (Disjoint.coset_parts hj)

theorem line_sheaf : Sheaf (bundle hj χ) := sheaf_of_parts (Disjoint.bundle_parts hj χ)

/-- Every flag has a lift fppf locally, also over a non-field. -/
theorem flag_local (q : FlagSpace hj R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (u : R →ₐ[K] S),
      Fppf u ∧ ∃ g : G.Point S, q.res u = flag hj g := by
  obtain ⟨S,_,_,u,hu,g,hg⟩ := q.represented
  exact ⟨S,_,_,u,(cover_iff u).mp hu,g,hg⟩

theorem line_local (q : Total hj χ R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (u : R →ₐ[K] S),
      Fppf u ∧ ∃ (g : G.Point S) (t : S), q.res u = frame hj χ g t := by
  obtain ⟨S,_,_,u,hu,x,hx⟩ := q.represented
  exact ⟨S,_,_,u,(cover_iff u).mp hu,x.1,x.2,hx⟩

#print axioms flag_sheaf
#print axioms line_sheaf
#print axioms flag_local
#print axioms line_local
end IndB
