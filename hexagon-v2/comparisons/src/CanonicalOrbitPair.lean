import CanonicalOrbitTrace

/-!
# Existence of the paired fractions over finite homogeneous parameters

Both Noetherian instances and both fraction models are outputs.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
open CharTwo.Vertex.Free (System)
open MvPolynomial
open PhaseTwo.ManuscriptVolume (Perfect)
set_option autoImplicit false

variable {K B R : Type} [Field K] [CharP K 2] [CommRing B] [CommRing R]
    [Algebra K B] [Algebra K R] [IsDomain B] [IsDomain R]
    {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ}
    {D : ℕ} {j e : ℤ} {w : Omega U D j}

theorem paired_fractions (u : B →ₐ[K] R) (T : Internal V) (L : Internal U)
    {α : Kˣ → R ≃ₐ[K] R} {β : Kˣ → B ≃ₐ[K] B}
    (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)
    (hβ : ∀ i x, x ∈ V.space i ↔ ∀ c, β c x = (↑(c^i) : K) • x)
    (he : ∀ (c : Kˣ) b, α c (u b) = u (β c b))
    (hp : ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → B),
      Fintype.card σ = D ∧ System K (Degree V) m r ∧ System K (Degree U) m (u ∘ r) ∧
      ∃ v : Omega V D e, Generates v) (hw : Generates w) :
    let _ := u.toAlgebra
    ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → B)
      (hb : System K (Degree V) m r) (hs : System K (Degree U) m (u ∘ r))
      (_ : IsNoetherianRing B) (_ : IsNoetherianRing R)
      (N : Residues V r Finset.univ m D) (M : Residues U (u ∘ r) Finset.univ m D)
      (v : Omega V D e) (t : R →ₗ[B] B),
      Fintype.card σ = D ∧ Generates v ∧ Perfect t ∧
      (∀ c z, t (α c z) = (↑(c^(e-j)) : K) • β c (t z)) ∧
      (∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (t z))) ∧
      ∀ s : R →ₗ[B] B, (∀ l : ℕ, 0 < l → ∀ z,
        w (fraction M L hs l (-j) z) = v (fraction N T hb l (-e) (s z))) → s = t := by
  intro i
  let : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun c => (u.commutes c).symm
  obtain ⟨m,σ,hσ,r,hn,hb,hs,v,hv⟩ := hp
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let := (aeval (R := K) (u ∘ r)).toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial σ K) B := hb.finite
  let : Module.Finite (MvPolynomial σ K) R := hs.finite
  let bn := IsNoetherianRing.of_finite (MvPolynomial σ K) B
  let sn := IsNoetherianRing.of_finite (MvPolynomial σ K) R
  obtain ⟨N⟩ := residues_exist T hb Finset.univ
  obtain ⟨M⟩ := residues_exist L hs Finset.univ
  rw [Finset.card_univ,hn] at N M
  obtain ⟨t,ht,hd,hf,hu⟩ := relative_fractions (B := B) (R := R) N M T L hb hs hα hβ he hv hw
  exact ⟨m,σ,hσ,r,hb,hs,bn,sn,N,M,v,t,hn,hv,ht,hd,hf,hu⟩

#print axioms CanonicalOrbit.paired_fractions

end CanonicalOrbit
