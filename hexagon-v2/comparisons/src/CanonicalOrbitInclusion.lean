import CanonicalOrbitRelativeSections

/-!
# Applying the common-parameter formula along an algebra homomorphism

Keep the scalar tower and the comparison of the algebra map with the
given inclusion at the level of general rings.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.Vertex.Injective
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing B] [CommRing R] [Algebra K B] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction B}
    {n : ℕ} {j e : ℤ} {v : Omega V n e} {w : Omega U n j}

open PhaseTwo.ManuscriptVolume (Perfect)
open CharTwo.Vertex.Free (System)
open CharTwo.Vertex.Duality (Degree)

theorem along_inclusion (ι : B →ₐ[K] R) (sep : G.separating)
    (T : Internal V) (L : Internal U) (hX : Graded U X) (hY : Graded V Y)
    (α : Kˣ → R ≃ₐ[K] R) (β : Kˣ → B ≃ₐ[K] B)
    (e : ℤ) (hw : Generates w) (fg : ∀ g, hX.omegaAction n j g w = w)
    (fb : ∀ v : Omega V n e, Generates v → ∀ g, hY.omegaAction n e g v = v) :
    letI := ι.toAlgebra
    letI : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
    let degree := fun t : R →ₗ[B] B => ∀ c z, t (α c z) = (↑(c^(e-j)) : K) • β c (t z)
    (∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → B)
      (hb : System K (Degree V) m r) (hs : System K (Degree U) m (ι ∘ r))
      (_ : IsNoetherianRing B) (_ : IsNoetherianRing R)
      (N : Residues V r Finset.univ m n) (M : Residues U (ι ∘ r) Finset.univ m n)
      (v : Omega V n e) (t : R →ₗ[B] B),
      Fintype.card σ = n ∧ Generates v ∧ Perfect t ∧ degree t ∧
      (∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (t z))) ∧
      ∀ s : R →ₗ[B] B, (∀ l : ℕ, 0 < l → ∀ z,
        w (fraction M L hs l (-j) z) = v (fraction N T hb l (-e) (s z))) → s = t) →
    (∀ t : R →ₗ[B] B, Perfect t → degree t →
      (∀ i z, z ∈ U.space i → t z ∈ V.space (i-(e-j))) ∧
      (∃ a, a ∈ U.space (e-j) ∧ t a = 1)) →
    (∀ t : R →ₗ[B] B, Perfect t → degree t → X.rep.TestMap Y.rep (t.restrictScalars K)) →
    RelativeSections T L hX hY e hw := by
  let := ι.toAlgebra
  let : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  intro degree hpair htop htest
  obtain ⟨m,σ,hσ,r,hb,hs,hB,hR,N,M,v,t,_,hv,ht,ha,hf,_⟩ := hpair
  obtain ⟨hd,h1⟩ := htop t ht ha
  exact relative_sections sep T L hX hY hv hw fg (fb v hv) ht (htest t ht ha)
    hd h1 hb hs N M hf

#print axioms CanonicalOrbit.along_inclusion

end
end CanonicalOrbit
