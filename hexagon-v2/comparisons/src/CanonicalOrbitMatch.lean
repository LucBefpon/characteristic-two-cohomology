import CanonicalOrbitVector
import CanonicalOrbitForm

/-!
# One polynomial pairing, two explicit generators

Given the perfect functional of the finite-dual calculation, form both
the corresponding local-cohomology functional and the top Jacobian.
Their normalizations are fixed by the corner coefficient and the Cartier
formula respectively. This is also applicable to every Shift witness.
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

section Parameters
variable {m : ℕ} {σ : Type} [Fintype σ] {r : σ → S red x}
    [Algebra (MvPolynomial σ K) (S red x)] [IsScalarTower K (MvPolynomial σ K) (S red x)]
    {f : S red x →ₗ[MvPolynomial σ K] MvPolynomial σ K}
    (hr : ∀ p, algebraMap (MvPolynomial σ K) (S red x) p = MvPolynomial.aeval r p)
    (hs : Vertex.Free.System K (ordinary red x) m r)

include d hr hs in
theorem match_pairing [IsNoetherianRing (S red x)] (hD : ringKrullDim (S red x) = ↑D)
    (hn : Fintype.card σ = D) (hf : Perfect f) (hd : Dilated (scale red x) ((m:ℤ)*D-j) f) :
    ∃ (M : Residues (ordinaryIndex red x) r Finset.univ m D)
      (w : Omega (ordinaryIndex red x) D j) (J : poly K (Fin D) (S red x)),
      Generates w ∧ (∀ g, (action_graded red x).omegaAction D j g w = w) ∧
      (∀ l : ℕ, 0 < l → ∀ z, w (fraction M (ordinaryGrading red x) hs l (-j) z) =
        (f z).coeff (Vertex.Duality.corner σ l)) ∧
      J.val = symbol (squared (operator hf)) D ∧
      Function.Bijective (fun a : S red x => a • J) ∧
      (∀ (g : G.Point K) s, J.val ((ringAction red x).act g ∘ s) =
        (ringAction red x).act g (J.val s)) ∧
      (∀ (c : Kˣ) s, J.val (scale red x c ∘ s) =
        (↑(c^j) : K) • scale red x c (J.val s)) := by
  let := (normal red x).target
  subst D
  let U := ordinaryIndex red x
  let L : Internal U := ordinaryGrading red x
  obtain ⟨M⟩ := residues_exist L hs Finset.univ
  rw [Finset.card_univ] at M
  have hi : Function.Injective (algebraMap (MvPolynomial σ K) (S red x)) := by
    intro p q h
    rw [hr,hr] at h
    exact hs.injective h
  have hα : ∀ i z, z ∈ U.space i ↔ ∀ c, scale red x c z = (↑(c^i) : K) • z :=
    fun _ _ => Iff.rfl
  have he (i : ℤ) (z : S red x) :
      z ∈ U.space i ↔ Dilated (scale red x) ((m:ℤ)*Fintype.card σ-(i+j)) (hf.equiv z).lin := by
    rw [hα,show (m:ℤ)*Fintype.card σ-(i+j) = (m:ℤ)*Fintype.card σ-j-i by omega]
    exact PhaseTwo.ManuscriptVolume.weighted hf hi hd i z
  obtain ⟨w,hw,hf',_⟩ := multiplication_generator hα hr M L hs hf.equiv he
  have he1 : (hf.equiv 1).lin = f := by
    apply LinearMap.ext
    intro z
    change f (z*1) = f z
    rw [mul_one]
  rw [he1] at hf'
  obtain ⟨J,hJ⟩ := vector_basis red x d (operator_linear hf) (operator_generator hf)
    (square_weight L hs hα hr hf hd) hD
  exact ⟨M,w,J,hw,fixed red x d w hw,(dual_iff M L hs hr).mp hf',hJ⟩

end Parameters

include d in
theorem matched_generators (h : CanonicalForm (scale red x) (ordinary red x) D j) :
    ∃ (w : Omega (ordinaryIndex red x) D j) (J : poly K (Fin D) (S red x)),
      Generates w ∧ (∀ g, (action_graded red x).omegaAction D j g w = w) ∧
      Function.Bijective (fun a : S red x => a • J) ∧
      (∀ (g : G.Point K) s, J.val ((ringAction red x).act g ∘ s) =
        (ringAction red x).act g (J.val s)) ∧
      (∀ (c : Kˣ) s, J.val (scale red x c ∘ s) =
        (↑(c^j) : K) • scale red x c (J.val s)) := by
  obtain ⟨m,σ,hσ,r,hn,hs,he⟩ := h.iso
  let := (MvPolynomial.aeval (R := K) r).toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) (S red x) := IsScalarTower.of_algebraMap_eq
    (fun c => ((MvPolynomial.aeval (R := K) r).commutes c).symm)
  let : Module.Finite (MvPolynomial σ K) (S red x) := hs.finite
  let := IsNoetherianRing.of_finite (MvPolynomial σ K) (S red x)
  obtain ⟨e,he⟩ := he
  have hd := (he 0 1).mp (ordinaryIndex red x).one
  rw [zero_add,hn] at hd
  obtain ⟨_,w,J,hw,hg,_,_,hr⟩ := match_pairing red x d (fun _ => rfl) hs h.dimension
    hn (perfect_one e) hd
  exact ⟨w,J,hw,hg,hr⟩

#print axioms CanonicalOrbit.match_pairing
#print axioms CanonicalOrbit.matched_generators

end
end CanonicalOrbit
