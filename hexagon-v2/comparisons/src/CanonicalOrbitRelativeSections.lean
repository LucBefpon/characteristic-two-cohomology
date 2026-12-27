import CanonicalOrbitCoaction

/-!
# One relative comparison with all three evaluation laws

The witnesses, including the base generator, are part of the conclusion.
The final two clauses give uniqueness on fractions and rationality of
the very same equivalence.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.Vertex.Injective
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing B] [CommRing R] [Algebra K B] [Algebra K R]
    [Algebra B R] [IsScalarTower K B R]
    {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction B}
    {n : ℕ} {j e : ℤ} {v : Omega V n e} {w : Omega U n j}


open PhaseTwo.ManuscriptVolume (Perfect)
open CharTwo.Vertex.Free (System)
open CharTwo.Vertex.Duality (Degree)

def RelativeSections (T : Internal V) (L : Internal U)
    (hX : Graded U X) (hY : Graded V Y) (e : ℤ) (hw : Generates w) : Prop :=
  ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → B)
    (hb : System K (Degree V) m r) (hs : System K (Degree U) m (algebraMap B R ∘ r))
    (_ : IsNoetherianRing B) (_ : IsNoetherianRing R)
    (N : Residues V r Finset.univ m n) (M : Residues U (algebraMap B R ∘ r) Finset.univ m n)
    (v : Omega V n e) (hv : Generates v) (t : R →ₗ[B] B),
    Perfect t ∧
    (∀ i z, z ∈ U.space i → t z ∈ V.space (i-(e-j))) ∧
    (∃ a, a ∈ U.space (e-j) ∧ t a = 1) ∧
    letI := hw.sectionModule L
    letI := hv.sectionModule T
    letI := hw.section_tower L
    let H := Coind B R (sections V n)
    let eval := fun Ψ : sections U n →ₗ[R] H =>
      ∀ (ξ : sections U n) (q i : ℤ) (z : R), z ∈ U.space i → ∀ l : ℕ, 0 < l → ∀ b,
        (Ψ ξ z).val (i+q) (fraction N T hb l (-(i+q)) b) =
          ξ.val q (fraction M L hs l (-q) (algebraMap B R b*z))
    ∃ Φ : sections U n ≃ₗ[R] H,
      (∀ a z, Φ (hw.sectionsEquiv L a) z = hv.sectionsEquiv T (t (z*a))) ∧
      eval Φ.toLinearMap ∧ (∀ Ψ, eval Ψ → Ψ = Φ.toLinearMap) ∧ HomAction hX hY Φ

theorem relative_sections (sep : G.separating) (T : Internal V) (L : Internal U)
    (hX : Graded U X) (hY : Graded V Y) (hv : Generates v) (hw : Generates w)
    (fg : ∀ g, hX.omegaAction n j g w = w) (fb : ∀ g, hY.omegaAction n e g v = v)
    {t : R →ₗ[B] B} (ht : Perfect t) (ha : X.rep.TestMap Y.rep (t.restrictScalars K))
    (hd : ∀ i z, z ∈ U.space i → t z ∈ V.space (i-(e-j)))
    (h1 : ∃ a, a ∈ U.space (e-j) ∧ t a = 1)
    {m : ℕ} {σ : Type} [Fintype σ] {r : σ → B}
    (hb : System K (Degree V) m r) (hs : System K (Degree U) m (algebraMap B R ∘ r))
    [IsNoetherianRing B] [IsNoetherianRing R]
    (N : Residues V r Finset.univ m n) (M : Residues U (algebraMap B R ∘ r) Finset.univ m n)
    (hf : ∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (t z))) :
    RelativeSections T L hX hY e hw := by
  let := hw.sectionModule L
  let := hv.sectionModule T
  let := hw.section_tower L
  obtain ⟨Φ,hΦ,he,hu⟩ := full_evaluation N M T L hb hs hv hw ht hd hf
  exact ⟨m,σ,inferInstance,r,hb,hs,inferInstance,inferInstance,N,M,v,hv,t,ht,hd,h1,Φ,hΦ,he,hu,
    hom_action sep T L hX hY hv hw fg fb ha Φ hΦ⟩

#print axioms CanonicalOrbit.relative_sections

end
end CanonicalOrbit
