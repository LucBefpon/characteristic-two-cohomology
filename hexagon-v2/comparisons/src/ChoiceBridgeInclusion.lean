import ChoiceBridgeSections
import CanonicalOrbitRelativeSections

/-!
Keep the algebra structure induced by the inclusion explicit. A paired
calculation includes the very witnesses of the earlier RelativeSections
predicate, together with the Cartier test and the comparison on forms.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.Vertex.Injective
open CharTwo.Vertex.FRegular Commutator
open CharTwo.Vertex.Duality (Degree)
open CharTwo.Vertex.Free (System)
open PhaseTwo.ManuscriptVolume (Perfect)
open PhaseTwo.ManuscriptPicard (poly canonical)
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [CommRing B] [CharP B 2] [Algebra K B] [CommRing R] [CharP R 2] [Algebra K R]
  {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ}
  {X : G.AlgebraAction R} {Y : G.AlgebraAction B}
  (ι : B →ₐ[K] R) (T : Internal V) (L : Internal U)
  (hX : Graded U X) (hY : Graded V Y)
  {n m : ℕ} {σ : Type} [Fintype σ] {r : σ → B}
  [IsNoetherianRing B] [IsNoetherianRing R]
  (hb : System K (Degree V) m r) (hs : System K (Degree U) m (ι ∘ r))
  (N : Residues V r Finset.univ m n) (M : Residues U (ι ∘ r) Finset.univ m n)
  {e j : ℤ} {v : Omega V n e} {w : Omega U n j} (hv : Generates v) (hw : Generates w)

/-- Same input data for all four sides. Only the bottom comparison is
characterized without reference to the residue systems. -/
def Matched : Prop :=
  letI := ι.toAlgebra
  letI : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  (∃! Φ : canonical K (Fin n) R ≃ₗ[R] Coind B R (canonical K (Fin n) B), OnPairings Φ) ∧
    ∀ Φ, OnPairings Φ → Diagram N M T L hb hs hv hw hX hY Φ

/-- Forget the form, operator and absolute comparisons. No new
choice of an evaluation map or of a Hom action is made. -/
theorem to_relativeSections (h : Matched ι T L hX hY hb hs N M hv hw) :
    letI := ι.toAlgebra
    RelativeSections T L hX hY e hw := by
  let := ι.toAlgebra
  obtain ⟨⟨Φ, hΦ, -⟩, hD⟩ := h
  obtain ⟨t, hp, hd, h1, -, -, -, -, -, -, -, hE, -⟩ := hD Φ hΦ
  exact ⟨m, σ, inferInstance, r, hb, hs, inferInstance, inferInstance, N, M, v, hv,
    t, hp, hd, h1, hE⟩

/-- A geometric frame test for a homogeneous generating Cartier operator. -/
def HasFrames (α : Kˣ → R ≃ₐ[K] R) (n : ℕ) (j : ℤ) : Prop :=
  ∀ C : R →+ R, FLinear 1 C →
    (∀ u : R →+ R, FLinear 1 u → ∃! a : R, ∀ z, C (a*z) = u z) →
    (∀ c z, squared C (α c z) = (↑(c^j) : K) • α c (squared C z)) →
    Order (squared C) n ∧ ∃ J : poly K (Fin n) R, J.val = symbol (squared C) n ∧
      Function.Bijective (fun a : R => a • J)

theorem along [IsDomain R] (sep : G.separating)
    {α : Kˣ → R ≃ₐ[K] R} {β : Kˣ → B ≃ₐ[K] B}
    (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)
    (hβ : ∀ i x, x ∈ V.space i ↔ ∀ c, β c x = (↑(c^i) : K) • x)
    (he : ∀ (c : Kˣ) b, α c (ι b) = ι (β c b))
    (fg : ∀ g, hX.omegaAction n j g w = w) (fb : ∀ g, hY.omegaAction n e g v = v)
    (upper : HasFrames α n j) :
    letI := ι.toAlgebra
    letI : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
    let degree := fun t : R →ₗ[B] B => ∀ c z, t (α c z) = (↑(c^(e-j)) : K) • β c (t z)
    ((∃ (t : R →ₗ[B] B) (z : R), t z = 1) → HasFrames β n e) →
    (∀ t : R →ₗ[B] B, Perfect t → degree t →
      (∀ i z, z ∈ U.space i → t z ∈ V.space (i-(e-j))) ∧
      (∃ a, a ∈ U.space (e-j) ∧ t a = 1)) →
    (∀ t : R →ₗ[B] B, Perfect t → degree t → X.rep.TestMap Y.rep (t.restrictScalars K)) →
    Matched ι T L hX hY hb hs N M hv hw := by
  let := ι.toAlgebra
  let : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  intro degree lower top test
  obtain ⟨t, hp, ht, hf, -⟩ := relative_fractions N M T L hb hs hα hβ he hv hw
  obtain ⟨hd, h1⟩ := top t hp ht
  obtain ⟨cb, pb, db⟩ := residue_properties N T hb hv hβ
  obtain ⟨cr, pr, dr⟩ := residue_properties M L hs hw hα
  obtain ⟨ob, I, hi, hI⟩ := lower ⟨t, h1.choose, h1.choose_spec.2⟩ _ cb pb db
  obtain ⟨os, J, hj, hJ⟩ := upper _ cr pr dr
  exact diagram_of_frames N M T L hb hs hv hw ob os hi hj hI hJ hp hd hf hX hY sep fg fb
    (test t hp ht) h1

#print axioms to_relativeSections
#print axioms along

end CanonicalOrbit.ChoiceBridge
end
