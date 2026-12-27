import CanonicalOrbitConsistency

/-!
# Normalized comparison on the actual orbit

All the hypotheses on the orbit, its dimension and its generator are
provided by paper. Parameters may be any common-degree homogeneous
system. For each choice of the corresponding residue data this is a
uniqueness theorem for the comparison normalized on all generators.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

open CharTwo.Vertex.Injective
open _root_.PhaseTwo.ManuscriptPicard (poly canonical)
open _root_.PhaseTwo.ManuscriptVolume (Perfect Dilated)
open Commutator (symbol squared)
attribute [local instance] ring_char

variable (d : F.Data) {D : ℕ} {j : ℤ}


variable {m : ℕ} {σ : Type} [Fintype σ] {r : σ → S red x}

include d in
theorem unique_comparison (hD : ringKrullDim (S red x) = ↑D)
    {w : Omega (ordinaryIndex red x) D j} (hw : Generates w)
    (hs : Vertex.Free.System K (ordinary red x) m r)
    (M : Residues (ordinaryIndex red x) r Finset.univ m D) :
    let U := ordinaryIndex red x
    let L : Internal U := ordinaryGrading red x
    let _ := (MvPolynomial.aeval (R := K) r).toRingHom.toAlgebra
    let _ : IsScalarTower K (MvPolynomial σ K) (S red x) := IsScalarTower.of_algebraMap_eq
      fun c => ((MvPolynomial.aeval (R := K) r).commutes c).symm
    let _ : Module.Finite (MvPolynomial σ K) (S red x) := hs.finite
    let _ := IsNoetherianRing.of_finite (MvPolynomial σ K) (S red x)
    let _ := hw.sectionModule L
    ∃! θ : sections U D ≃ₗ[S red x] canonical K (Fin D) (S red x),
      ∀ v : Omega U D j, ∀ hv : Generates v, ∃ P : poly K (Fin D) (S red x),
        P.val = symbol (squared (operator (dual_perfect (fun _ => rfl) M L hs hv))) D ∧
        ∀ a : S red x, θ (hv.sectionsEquiv L a) P = a := by
  intro U L iA iT iF iN iM
  have hf := dual_perfect (fun _ => rfl) M L hs hw
  have hα : ∀ i z, z ∈ U.space i ↔ ∀ c, scale red x c z = (↑(c^i) : K) • z :=
    fun _ _ => Iff.rfl
  have hd := dual_degree hα (fun _ => rfl) M L hs w
  have hn : Fintype.card σ = D := M.card
  have hd' : Dilated (scale red x) ((m:ℤ)*Fintype.card σ-j) (dual M L hs (fun _ => rfl) w) := by
    rw [hn]
    exact hd
  have ho := (actual_order red x (operator_linear hf) (operator_generator hf) hD).1
  obtain ⟨J,hJ,hB,_⟩ := vector_basis red x d (operator_linear hf) (operator_generator hf)
    (square_weight L hs hα (fun _ => rfl) hf hd') hD
  exact simultaneous (fun _ => rfl) M L hs hw ho J hJ hB

#print axioms CanonicalOrbit.unique_comparison

end
end CanonicalOrbit
