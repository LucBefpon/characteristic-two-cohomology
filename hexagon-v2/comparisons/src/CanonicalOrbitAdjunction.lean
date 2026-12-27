import CanonicalOrbitEvaluation

/-!
# The full relative comparison is determined by its effect on fractions

The formula below involves only the sections, the two fraction maps and
the argument of evaluation. In particular the uniqueness test does not
refer to the relative functional or to a choice of generating elements.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptVolume (Perfect)
set_option autoImplicit false
set_option maxHeartbeats 540000

variable {K B R σ : Type} [Field K] [CommRing B] [CommRing R] [Algebra K B] [Algebra K R]
    [Algebra B R] [Fintype σ] {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ}
    {m n : ℕ} {j e : ℤ} {v : Omega V n e} {w : Omega U n j}

variable {r : σ → B} [IsNoetherianRing B] [IsNoetherianRing R]
    (N : Residues V r Finset.univ m n)
    (M : Residues U (algebraMap B R ∘ r) Finset.univ m n)
    (T : Internal V) (L : Internal U)
    (hb : Vertex.Free.System K (Degree V) m r)
    (hs : Vertex.Free.System K (Degree U) m (algebraMap B R ∘ r))

theorem full_evaluation (hv : Generates v) (hw : Generates w)
    {t : R →ₗ[B] B} (ht : Perfect t)
    (hd : ∀ i z, z ∈ U.space i → t z ∈ V.space (i-(e-j)))
    (hf : ∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (t z))) :
    letI := hw.sectionModule L
    letI := hv.sectionModule T
    ∃ Φ : sections U n ≃ₗ[R] Coind B R (sections V n),
      (∀ a z, Φ (hw.sectionsEquiv L a) z = hv.sectionsEquiv T (t (z*a))) ∧
      (∀ (ξ : sections U n) (q i : ℤ) (z : R), z ∈ U.space i → ∀ l : ℕ, 0 < l → ∀ x,
        (Φ ξ z).val (i+q) (fraction N T hb l (-(i+q)) x) =
          ξ.val q (fraction M L hs l (-q) (algebraMap B R x*z))) ∧
      ∀ Ψ : sections U n →ₗ[R] Coind B R (sections V n),
        (∀ (ξ : sections U n) (q i : ℤ) (z : R), z ∈ U.space i → ∀ l : ℕ, 0 < l → ∀ x,
          (Ψ ξ z).val (i+q) (fraction N T hb l (-(i+q)) x) =
            ξ.val q (fraction M L hs l (-q) (algebraMap B R x*z))) → Ψ = Φ.toLinearMap := by
  let := hw.sectionModule L
  let := hv.sectionModule T
  obtain ⟨Φ,hΦ⟩ := evaluation T L hv hw ht
  have he (ξ : sections U n) (q i : ℤ) (z : R) (hz : z ∈ U.space i)
      (l : ℕ) (hl : 0 < l) (x : B) :
      (Φ ξ z).val (i+q) (fraction N T hb l (-(i+q)) x) =
        ξ.val q (fraction M L hs l (-q) (algebraMap B R x*z)) := by
    obtain ⟨a,rfl⟩ := (hw.sectionsEquiv L).surjective ξ
    rw [hΦ,section_fraction N T hb hv,section_fraction M L hs hw,hf l hl,
      relative_projection T L hd hz]
    have hp : L.proj (q-j) a * (algebraMap B R x * z) =
        x • (z * L.proj (q-j) a) := by rw [Algebra.smul_def]; ring
    rw [hp,map_smul,smul_eq_mul,mul_comm x]
  refine ⟨Φ,hΦ,he,?_⟩
  intro Ψ hΨ
  apply LinearMap.ext
  intro ξ
  apply Coind.ext
  intro z
  change (Ψ ξ).lin z = (Φ ξ).lin z
  obtain ⟨I,hI⟩ := L.decompose z
  rw [← hI,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Subtype.ext
  funext p
  obtain ⟨q,rfl⟩ : ∃ q, p = i+q := ⟨p-i,by omega⟩
  apply LinearMap.ext
  intro u
  obtain ⟨l,hl,x,rfl⟩ := fraction_onto N T hb u 1
  exact (hΨ ξ q i _ (L.homogeneous i z) l hl x).trans
    (he ξ q i _ (L.homogeneous i z) l hl x).symm

#print axioms CanonicalOrbit.full_evaluation

end CanonicalOrbit
end
