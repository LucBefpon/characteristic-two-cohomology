import CanonicalOrbitBaseAction
import CanonicalOrbitPair

/-!
# Explicit relative formula for every generator on the given orbit

Both fraction models use the same exponents, and the parameters on
the normalization are the images of the base parameters. The identity
specifies the relative functional uniquely even among inhomogeneous maps.
Its rational equivariance follows from trace_test. The fixed vectors are
given by base_fixed and fixed.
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
open _root_.PhaseTwo.ManuscriptVolume (Perfect Dilated)
open CharTwo.Vertex.Duality (Degree)

variable {d : F.Data} {J : Finset F.P} {D : ℕ} {j : ℤ}

open CharTwo.Vertex.Free (System)
open _root_.PhaseTwo.ManuscriptVolume (twistB twistB_part twistB_incl)
open CharTwo.ExtensionA204.FaceAndDoubleRees

theorem numerator (hj : OppositionStable d J)
    (hl : FaceConclusion.{0} red d J (lieAct red x) (lieU red x))
    {w : Omega (ordinaryIndex red x) (D_J d J) j} (hw : Generates w) :
    let e := d.degree (deltaFace d J)
    let D := D_J d J
    let U := ordinaryIndex red x
    let V := baseIndex red x
    let L : Internal U := ordinaryGrading red x
    let T : Internal V := PhaseTwo.ManuscriptVolume.grading red x
    let _ := (incl red x).toAlgebra
    ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → lieRing red x)
      (hb : System K (Degree V) m r) (hs : System K (Degree U) m (incl red x ∘ r))
      (_ : IsNoetherianRing (lieRing red x)) (_ : IsNoetherianRing (S red x))
      (N : Residues V r Finset.univ m D) (M : Residues U (incl red x ∘ r) Finset.univ m D)
      (v : Omega V D e) (t : S red x →ₗ[lieRing red x] lieRing red x),
      Fintype.card σ = D ∧ Generates v ∧ Perfect t ∧
      (∀ c z, t (scale red x c z) = (↑(c^(e-j)) : K) • twistB red x c (t z)) ∧
      (∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (t z))) ∧
      ∀ s : S red x →ₗ[lieRing red x] lieRing red x, (∀ l : ℕ, 0 < l → ∀ z,
        w (fraction M L hs l (-j) z) = v (fraction N T hb l (-e) (s z))) → s = t := by
  let := coord_domain red x
  let := (normal red x).target
  exact paired_fractions (U := ordinaryIndex red x) (V := baseIndex red x)
    (α := scale red x) (β := twistB red x) (e := d.degree (deltaFace d J))
    (incl red x) (PhaseTwo.ManuscriptVolume.grading red x) (ordinaryGrading red x)
    (fun _ _ => Iff.rfl) (base_degree red x) (twistB_incl red x)
    (base_parameters red x hj hl) hw

#print axioms CanonicalOrbit.numerator

end
end CanonicalOrbit
