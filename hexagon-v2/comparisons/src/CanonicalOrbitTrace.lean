import CanonicalOrbitRelative

/-!
# Relative duality on the same fraction numerators

Simultaneously specify the relative perfect functional and its evaluation
on the reversed local duals. It is uniquely determined by this evaluation
for the given residue models and generators.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
open MvPolynomial
open PhaseTwo.ManuscriptVolume (Dilated Perfect)
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K B R σ : Type} [Field K] [CommRing B] [CommRing R] [Algebra K B] [Algebra K R]
    [Algebra B R] [IsScalarTower K B R] [Fintype σ]
    {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ} {r : σ → B}
    {m n : ℕ} {j e : ℤ}
    [IsNoetherianRing B] [IsNoetherianRing R]
    (N : Residues V r Finset.univ m n)
    (M : Residues U (algebraMap B R ∘ r) Finset.univ m n)
    (T : Internal V) (L : Internal U)
    (hb : Vertex.Free.System K (Degree V) m r)
    (hs : Vertex.Free.System K (Degree U) m (algebraMap B R ∘ r))
    {v : Omega V n e} {w : Omega U n j}

theorem relative_fractions {α : Kˣ → R ≃ₐ[K] R} {β : Kˣ → B ≃ₐ[K] B}
    (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)
    (hβ : ∀ i x, x ∈ V.space i ↔ ∀ c, β c x = (↑(c^i) : K) • x)
    (he : ∀ (c : Kˣ) b, α c (algebraMap B R b) = algebraMap B R (β c b))
    (hv : Generates v) (hw : Generates w) :
    ∃ t : R →ₗ[B] B, Perfect t ∧
      (∀ (c : Kˣ) z, t (α c z) = (↑(c^(e-j)) : K) • β c (t z)) ∧
      (∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (t z))) ∧
      ∀ s : R →ₗ[B] B, (∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (s z))) → s = t := by
  let P := MvPolynomial σ K
  let u := IsScalarTower.toAlgHom K B R
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let := (aeval (R := K) (algebraMap B R ∘ r)).toRingHom.toAlgebra
  let : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq
    (fun c => ((aeval (R := K) r).commutes c).symm)
  let : IsScalarTower K P R := IsScalarTower.of_algebraMap_eq
    (fun c => ((aeval (R := K) (algebraMap B R ∘ r)).commutes c).symm)
  let : IsScalarTower P B R := IsScalarTower.of_algebraMap_eq
    (fun p => (comp_aeval_apply r u p).symm)
  let : Module.Finite P B := hb.finite
  let : Module.Finite P R := hs.finite
  let g := dual N T hb (fun _ => rfl) v
  let f := dual M L hs (fun _ => rfl) w
  have hg : Perfect g := dual_perfect (fun _ => rfl) N T hb hv
  have hf : Perfect f := dual_perfect (fun _ => rfl) M L hs hw
  have hg' : Dilated β ((m:ℤ)*n-e) g := dual_degree hβ (fun _ => rfl) N T hb v
  have hf' : Dilated α ((m:ℤ)*n-j) f := dual_degree hα (fun _ => rfl) M L hs w
  have test (s : R →ₗ[B] B) : (∀ z, g (s z) = f z) ↔
      ∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (s z)) := by
    have h (l : ℕ) (hl : 0 < l) (z : R) :
        v (fraction N T hb l (-e) (s z)) =
          ((g.comp (s.restrictScalars P)) z).coeff (corner σ l) :=
      (recover_corner N T hb v _ hl).symm
    have heq := dual_iff M L hs (fun _ => rfl) (w := w) (f := g.comp (s.restrictScalars P))
    constructor
    · intro H l hl z
      rw [h l hl z]
      exact heq.mp (LinearMap.ext (fun z => (H z).symm)) l hl z
    intro H z
    have hh := heq.mpr (fun l hl x => (H l hl x).trans (h l hl x))
    exact DFunLike.congr_fun hh.symm z
  obtain ⟨t,ht,hf₁,hu⟩ := factor_perfect hg hf
  refine ⟨t,ht,?_,(test t).mp hf₁,fun s H => hu s ((test s).mpr H)⟩
  intro c z
  rw [show e-j = ((m:ℤ)*n-j)-((m:ℤ)*n-e) by omega]
  exact factor_weight hs.injective he hg hg' hf' hf₁ c z

#print axioms CanonicalOrbit.relative_fractions

end CanonicalOrbit
