import ChoiceBridgeFractions
import CanonicalOrbitCoaction

/-!
Compare the two relative adjunction maps using their independent
evaluations. The section map is tested on fractions, the two vertical
maps on Cartier symbols, and the form map on common polynomial pairings.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo CharTwo.Canonical CharTwo.Vertex.Injective CharTwo.AffineGroup
open CharTwo.Vertex.Duality (Degree)
open CharTwo.Vertex.Free (System)
open PhaseTwo.ManuscriptVolume (Perfect)
open PhaseTwo.ManuscriptPicard (poly canonical)
open Commutator
set_option autoImplicit false
set_option maxHeartbeats 880000

variable {K B R σ : Type} [Field K] [Fintype σ]
  [CommRing B] [CommRing R] [Algebra K B] [Algebra K R] [Algebra B R]
  [IsNoetherianRing B] [IsNoetherianRing R]
  {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ} {r : σ → B}
  {m n : ℕ} {e j : ℤ} {v : Omega V n e} {w : Omega U n j}
  (N : Residues V r Finset.univ m n) (M : Residues U (algebraMap B R ∘ r) Finset.univ m n)
  (T : Internal V) (L : Internal U)
  (hb : System K (Degree V) m r) (hs : System K (Degree U) m (algebraMap B R ∘ r))

/-- The all-section evaluation test of CanonicalOrbit.RelativeSections. -/
def Evaluates [Module R (sections U n)] [Module B (sections V n)]
    (Ψ : sections U n →ₗ[R] Coind B R (sections V n)) : Prop :=
  ∀ (ξ : sections U n) (q i : ℤ) (z : R), z ∈ U.space i → ∀ l : ℕ, 0 < l → ∀ b,
    (Ψ ξ z).val (i+q) (fraction N T hb l (-(i+q)) b) =
      ξ.val q (fraction M L hs l (-q) (algebraMap B R b*z))

variable [IsAlgClosed K] [CharP K 2] [CharP B 2] [CharP R 2]
  [IsScalarTower K B R] [IsDomain R] (hv : Generates v) (hw : Generates w)
  {I : poly K (Fin n) B} {J : poly K (Fin n) R}
  (hoB : Order (squared (residueOperator N T hb hv)) n)
  (hoR : Order (squared (residueOperator M L hs hw)) n)
  (hi : I.val = symbol (squared (residueOperator N T hb hv)) n)
  (hj : J.val = symbol (squared (residueOperator M L hs hw)) n)
  (hI : Function.Bijective (fun b : B => b • I))
  (hJ : Function.Bijective (fun a : R => a • J))
  {t : R →ₗ[B] B} (hp : Perfect t)
  (hd : ∀ i z, z ∈ U.space i → t z ∈ V.space (i-(e-j)))
  (ht : ∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
    v (fraction N T hb l (-e) (t z)))

include hp hd ht hoB hoR hi hj hI hJ in
theorem section_square :
    letI := hw.sectionModule L
    letI := hv.sectionModule T
    ∀ (Φ : canonical K (Fin n) R ≃ₗ[R] Coind B R (canonical K (Fin n) B)), OnPairings Φ →
      ∀ (α : sections V n ≃ₗ[B] canonical K (Fin n) B), Normalized N T hb e α →
      ∀ (β : sections U n ≃ₗ[R] canonical K (Fin n) R), Normalized M L hs j β →
      ∀ (Ψ : sections U n →ₗ[R] Coind B R (sections V n)), Evaluates N M T L hb hs Ψ →
      ∀ (ξ : sections U n) (z : R), Φ (β ξ) z = α (Ψ ξ z) := by
  let := hw.sectionModule L
  let := hv.sectionModule T
  intro Φ hΦ α hα β hβ Ψ hΨ ξ z
  obtain ⟨E, hE, -, hu⟩ := full_evaluation N M T L hb hs hv hw hp hd ht
  have eq := (common_forms N M T L hb hs hv hw hp ht hoB hoR hi hj hI hJ).2 Φ hΦ
  obtain ⟨a, rfl⟩ := (hw.sectionsEquiv L).surjective ξ
  rw [eq, hu Ψ hΨ, LinearEquiv.coe_coe, hE,
    normalized_value M L hs hβ hw hj hJ, normalized_value N T hb hα hv hi hI, forms_volume]

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : G.AlgebraAction B}
  (hX : Graded U X) (hY : Graded V Y)

/-- A common witness for all fraction formulas, with the same gradings and
rational actions as in RelativeSections. The last clause compares arbitrary
realizations satisfying the indicated normalization and evaluation tests. -/
def Diagram (Φ : canonical K (Fin n) R ≃ₗ[R] Coind B R (canonical K (Fin n) B)) : Prop :=
  ∃ t : R →ₗ[B] B, Perfect t ∧
    (∀ i z, z ∈ U.space i → t z ∈ V.space (i-(e-j))) ∧
    (∃ a, a ∈ U.space (e-j) ∧ t a = 1) ∧
    X.rep.TestMap Y.rep (t.restrictScalars K) ∧
    (∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
      v (fraction N T hb l (-e) (t z))) ∧
    t ≠ 0 ∧ (∀ x, t (residueOperator M L hs hw x) = residueOperator N T hb hv (t x)) ∧
    (∀ s : R →ₗ[B] B, s ≠ 0 →
      (∀ x, s (residueOperator M L hs hw x) = residueOperator N T hb hv (s x)) → s = t) ∧
    letI := hw.sectionModule L
    letI := hv.sectionModule T
    letI := hw.section_tower L
    (∃! α, Normalized N T hb e α) ∧ (∃! β, Normalized M L hs j β) ∧
    (∃ E : sections U n ≃ₗ[R] Coind B R (sections V n),
      (∀ a z, E (hw.sectionsEquiv L a) z = hv.sectionsEquiv T (t (z*a))) ∧
      Evaluates N M T L hb hs E.toLinearMap ∧
      (∀ Ψ, Evaluates N M T L hb hs Ψ → Ψ = E.toLinearMap) ∧ HomAction hX hY E) ∧
    ∀ α, Normalized N T hb e α → ∀ β, Normalized M L hs j β →
      ∀ Ψ, Evaluates N M T L hb hs Ψ → ∀ ξ z, Φ (β ξ) z = α (Ψ ξ z)

include hp hd ht hoB hoR hi hj hI hJ in
theorem diagram_of_frames (sep : G.separating)
    (fg : ∀ g, hX.omegaAction n j g w = w) (fb : ∀ g, hY.omegaAction n e g v = v)
    (ha : X.rep.TestMap Y.rep (t.restrictScalars K))
    (h1 : ∃ a, a ∈ U.space (e-j) ∧ t a = 1) :
    (∃! Φ : canonical K (Fin n) R ≃ₗ[R] Coind B R (canonical K (Fin n) B), OnPairings Φ) ∧
      ∀ Φ, OnPairings Φ → Diagram N M T L hb hs hv hw hX hY Φ := by
  obtain ⟨hΦ, hu⟩ := common_forms N M T L hb hs hv hw hp ht hoB hoR hi hj hI hJ
  have hc := (commute_iff_fractions N M T L hb hs hv hw t).mpr ht
  refine ⟨⟨_, hΦ, hu⟩, fun Φ h => ⟨t, hp, hd, h1, ha, ht, hc.1, hc.2, ?_, ?_⟩⟩
  · intro s hn hcomm
    obtain ⟨_, _, _, _, _, hg, hf, he, he', -⟩ := common_data N M T L hb hs hv hw
    rw [he, he'] at hcomm hc
    exact (relative_unique hg hf).unique ⟨hn, hcomm⟩ hc
  let := hw.sectionModule L
  let := hv.sectionModule T
  let := hw.section_tower L
  obtain ⟨E, hE, he, he'⟩ := full_evaluation N M T L hb hs hv hw hp hd ht
  exact ⟨normalizations N T hb hv hoB hi hI, normalizations M L hs hw hoR hj hJ,
    ⟨E, hE, he, he', hom_action sep T L hX hY hv hw fg fb ha E hE⟩,
    section_square N M T L hb hs hv hw hoB hoR hi hj hI hJ hp hd ht Φ h⟩

#print axioms section_square
#print axioms diagram_of_frames

end CanonicalOrbit.ChoiceBridge
end
