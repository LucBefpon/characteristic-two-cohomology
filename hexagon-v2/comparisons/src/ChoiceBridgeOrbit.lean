import ChoiceBridgeAtFace
import CanonicalOrbitTheorem

/-!
The relative form equivalence on the ordinary normalization, with common
residues for each prescribed intrinsic generator. Both degrees come from
one face and its moving Levi. The characterization of the form map needs
neither a flag nor a face, once the dimension is specified.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.FaceData CharTwo.Extension.Rigidity CharTwo.Vertex.Injective
open CharTwo.Vertex.Duality (Degree)
open CharTwo.Vertex.Free (System)
open PhaseTwo.Rep PhaseTwo.Orbit PhaseTwo.DefectGood PhaseTwo.ManuscriptVolume
open PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptOrdinary PhaseTwo.Criteria
open PhaseTwo.ManuscriptPicard (canonical)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
  (red : G.Reductive) (x : Null G)

attribute [local instance] base_char ring_char

/-- The parameters, the actual residue systems and the base generator
are witnesses. The upper generator may be prescribed. -/
def CommonSystems {D : ℕ} {j : ℤ} (e : ℤ) {w : Omega (ordinaryIndex red x) D j}
    (hw : Generates w) : Prop :=
  ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → lieRing red x)
    (hb : System K (Degree (baseIndex red x)) m r)
    (hs : System K (Degree (ordinaryIndex red x)) m (incl red x ∘ r))
    (_ : IsNoetherianRing (lieRing red x)) (_ : IsNoetherianRing (S red x))
    (N : Residues (baseIndex red x) r Finset.univ m D)
    (M : Residues (ordinaryIndex red x) (incl red x ∘ r) Finset.univ m D)
    (v : Omega (baseIndex red x) D e) (hv : Generates v),
    Matched (B := ↥(lieRing red x)) (R := ↥(S red x)) (G := G)
      (n := D) (r := r) (m := m) (v := v) (w := w)
      (X := ringAction red x) (Y := baseAction red x) (U := ordinaryIndex red x)
      (V := baseIndex red x) (incl red x) (PhaseTwo.ManuscriptVolume.grading red x)
      (ordinaryGrading red x) (action_graded red x) (base_graded red x) hb hs N M hv hw

theorem at_face {d : F.Data} {J : Finset F.P} {j : ℤ} (hj : OppositionStable d J)
    (hl : FaceConclusion.{0} red d J (lieAct red x) (lieU red x))
    {w : Omega (ordinaryIndex red x) (D_J d J) j} (hw : Generates w) :
    CommonSystems red x (d.degree (deltaFace d J)) hw := by
  obtain ⟨m, σ, hσ, r, hb, hs, bn, sn, N, M, v, -, -, hv, -⟩ := numerator red x hj hl hw
  exact ⟨m, σ, hσ, r, hb, hs, bn, sn, N, M, v, hv, at_parameters red x hl hb hs N M hv hw⟩

/-- Existence on the face of Proposition 10.1, retaining the matching
degree and generator and making no prior choice of a residue isomorphism. -/
theorem orbit_choices (d : F.Data) :
    Normalizes (lieAct red x) (ringAction red x) (inj red x) ∧
    ∃ (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P), F.Implements n w.toLinearMap ∧ OpenAt F n ∧
    IsConj (expPoint red x).val n ∧
    let H := moving_group F n
    ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P) (J : Finset F.P),
      IsLevi (Hull.incl H) ∧ RootPosition d (Hull.incl H) dL e w ∧
      OppositionStable d J ∧ FaceConclusion.{0} red d J (lieAct red x) (lieU red x) ∧
      let b := d.degree (deltaFace d J)
      let j := b / 2 + (additive dL : ℤ)
      b = 2 * (b / 2) ∧ CanonicalForm (scale red x) (ordinary red x) (D_J d J) j ∧
      (action_graded red x).FixedGenerator (D_J d J) j ∧
      ∀ ω : Omega (ordinaryIndex red x) (D_J d J) j, ∀ hω : Generates ω,
        CommonSystems red x b hω := by
  obtain ⟨hN, n, w, hn, ho, hc, -, FL, dL, e, J, hι, hr, hj, hs, -, -, he, h, hf, -⟩ :=
    orbit red x d
  exact ⟨hN, n, w, hn, ho, hc, FL, dL, e, J, hι, hr, hj, hs, he, h, hf,
    fun _ hω => at_face red x hj hs hω⟩

/-- The dimension and the universal evaluation test are intrinsic. -/
def UniqueInDimension (D : ℕ) : Prop :=
  letI := (incl red x).toAlgebra
  ringKrullDim (S red x) = ↑D ∧ ringKrullDim (lieRing red x) = ↑D ∧
    ∃! Φ : canonical K (Fin D) (S red x) ≃ₗ[S red x]
      Coind (lieRing red x) (S red x) (canonical K (Fin D) (lieRing red x)), OnPairings Φ

theorem unique_at_face {d : F.Data} {J : Finset F.P} {j : ℤ}
    (hj : OppositionStable d J) (hl : FaceConclusion.{0} red d J (lieAct red x) (lieU red x))
    (hf : (action_graded red x).FixedGenerator (D_J d J) j) :
    UniqueInDimension red x (D_J d J) := by
  obtain ⟨ω, hω, _⟩ := hf
  obtain ⟨m, σ, hσ, r, hb, hs, bn, sn, N, M, v, hv, hm⟩ := at_face red x hj hl hω
  have dimR := (dim_eq_of_squares_inclusion (inj red x) (normal red x).injective
    (normal red x).squares).trans hl.dimension
  exact ⟨dimR, hl.ring.dimension, hm.1⟩

/-- No flag, label, common polynomial system or generator is an input. -/
theorem unique_forms : ∃ D : ℕ, UniqueInDimension red x D := by
  obtain ⟨⟨F⟩, hf⟩ := root_data_existence K G red
  obtain ⟨d⟩ := hf F
  obtain ⟨hN, n, w, hn, ho, hc, redL, FL, dL, e, J, hι, hr, hj, hs, hw, hz, he, h, hg, _⟩ :=
    orbit red x d
  exact ⟨D_J d J, unique_at_face red x hj hs hg⟩

#print axioms at_face
#print axioms orbit_choices
#print axioms unique_at_face
#print axioms unique_forms

end CanonicalOrbit.ChoiceBridge
end
