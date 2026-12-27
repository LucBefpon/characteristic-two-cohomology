import ChoiceBridgeBaseFrame
import ChoiceBridgeInclusion
import CanonicalOrbitTop

/-!
Apply the comparison to the actual inclusion of first invariants into
the Lie normalization. The face supplies dimensions and strong F-regularity.
Either generator and both residue models may be prescribed.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open CharTwo.Vertex.Injective
open CharTwo.Vertex.Duality (Degree)
open CharTwo.Vertex.Free (System)
open PhaseTwo.Orbit PhaseTwo.ManuscriptVolume
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {P : Finset F.P}
  (red : G.Reductive) (x : Null G)

attribute [local instance] base_char ring_char

/-- All the choices in the fraction evaluation are inputs here. The unique
relative form map has the universal test independent of those inputs. -/
theorem at_parameters (hl : FaceConclusion.{0} red d P (lieAct red x) (lieU red x))
    {m : ℕ} {σ : Type} [Fintype σ] {r : σ → lieRing red x}
    [IsNoetherianRing (lieRing red x)] [IsNoetherianRing (S red x)]
    (hb : System K (Degree (baseIndex red x)) m r)
    (hs : System K (Degree (ordinaryIndex red x)) m (incl red x ∘ r))
    (N : Residues (baseIndex red x) r Finset.univ m (D_J d P))
    (M : Residues (ordinaryIndex red x) (incl red x ∘ r) Finset.univ m (D_J d P))
    {e j : ℤ} {v : Omega (baseIndex red x) (D_J d P) e}
    {w : Omega (ordinaryIndex red x) (D_J d P) j} (hv : Generates v) (hw : Generates w) :
    Matched (B := ↥(lieRing red x)) (R := ↥(S red x)) (G := G)
      (n := D_J d P) (r := r) (m := m) (v := v) (w := w)
      (X := ringAction red x) (Y := baseAction red x) (U := ordinaryIndex red x)
      (V := baseIndex red x) (incl red x) (PhaseTwo.ManuscriptVolume.grading red x)
      (ordinaryGrading red x) (action_graded red x) (base_graded red x) hb hs N M hv hw := by
  let := (normal red x).target
  let : Algebra.FiniteType K (lieRing red x) := hl.ring.finite
  have dimR : ringKrullDim (S red x) = ↑(D_J d P) :=
    (dim_eq_of_squares_inclusion (inj red x) (normal red x).injective
      (normal red x).squares).trans hl.dimension
  have dimB : ringKrullDim (lieRing red x) = ↑(D_J d P) := hl.ring.dimension
  refine along (B := ↥(lieRing red x)) (R := ↥(S red x)) (G := G)
    (n := D_J d P) (r := r) (m := m) (v := v) (w := w)
    (X := ringAction red x) (Y := baseAction red x) (U := ordinaryIndex red x)
    (V := baseIndex red x) (α := scale red x) (β := twistB red x)
    (incl red x) (PhaseTwo.ManuscriptVolume.grading red x) (ordinaryGrading red x)
    (action_graded red x) (base_graded red x) hb hs N M hv hw
    (G.separating_of_smooth red.smooth) (fun _ _ => Iff.rfl) (base_degree red x)
    (twistB_incl red x) (fixed red x d w hw) (base_fixed (d := d) red x hv) ?_ ?_
    (graded_top red x hl.ring.strong (j := e-j)) (trace_test (d := d) red x (j := e-j))
  · intro C hc hp hd
    obtain ⟨J, hj, hJ, -⟩ := vector_basis red x d hc hp hd dimR
    exact ⟨(actual_order red x hc hp dimR).1, J, hj, hJ⟩
  intro hit C hc hp hd
  obtain ⟨I, hi, hI, -⟩ := base_vector red x hc hp d hd dimB hit
  exact ⟨(base_order red x hc hp dimB).1, I, hi, hI⟩

#print axioms at_parameters

end CanonicalOrbit.ChoiceBridge
end
