import PhaseTwo.ManuscriptVolumeRootCoordinate
import PhaseTwo.ManuscriptVolumeRootPolynomial

/-!
# An affine-line contraction of the Lie normalization
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.OrbitFieldStabilizer CharTwo.ExtensionA204.FaceAndDoubleRees
open Module CharTwo.Symbol
variable [CharP K 2] [Algebra.FiniteType K A]
    {red : G.Reductive} {y : Null G} {u : G.Point K} {c : Kˣ}

open Polynomial

theorem interpolate (red : G.Reductive) (y : Null G) (a : S red y) :
    ∃ p : Polynomial (S red y),
      (∀ c : Kˣ, p.eval (algebraMap K (S red y) c.val) = scale red y (c^2) a) ∧
      ∃ k : K, p.eval 0 = algebraMap K (S red y) k := by
  let := (normal red y).target
  obtain ⟨b,hb⟩ := regular_square red y a
  obtain ⟨q,rfl⟩ := G.polyD.restrict_surjective b
  let w (i : ℕ) := regular red y (coneProj G i (G.polyD.restrict q))
  have hd : (∑ i ∈ Finset.range (q.totalDegree+1), coneProj G i (G.polyD.restrict q)) =
      G.polyD.restrict q := by
    simp_rw [coneProj_restrict]
    rw [← map_sum,MvPolynomial.sum_homogeneousComponent]
  apply square_interpolate (K := K) (f := fun c => scale red y c a)
    (Nat.succ_pos q.totalDegree) w
  · intro t
    rw [← map_pow,← hb,scale_regular]
    conv_lhs => rw [← hd,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coneDilation_coneDegree G t (coneProj_mem_coneDegree G i _),map_smul]
  refine ⟨q.coeff 0,?_⟩
  dsimp only [w]
  rw [coneProj_restrict,MvPolynomial.homogeneousComponent_zero]
  change regular red y (G.polyD.restrict (algebraMap K G.Q (q.coeff 0))) = _
  rw [AlgHom.commutes,AlgHom.commutes]

theorem contract (red : G.Reductive) (y : Null G) :
    ∃ f : S red y →ₐ[K] Polynomial (S red y), (∀ a, (f a).eval 1 = a) ∧
      (∀ a, ∃ k : K, (f a).eval 0 = algebraMap K (S red y) k) ∧
      ∀ a (c : Kˣ), (f a).eval (algebraMap K (S red y) c.val) = scale red y (c^2) a := by
  let := (normal red y).target
  choose f h using interpolate red y
  have he (a : S red y) (c : Kˣ) := (h a).1 c
  let F : S red y →ₐ[K] Polynomial (S red y) :=
    { toFun := f
      map_zero' := poly_ext (K := K) fun c => by rw [he,map_zero,eval_zero]
      map_one' := poly_ext (K := K) fun c => by rw [he,map_one,eval_one]
      map_add' := fun a b => poly_ext (K := K) fun c => by rw [he,map_add,eval_add,he,he]
      map_mul' := fun a b => poly_ext (K := K) fun c => by rw [he,map_mul,eval_mul,he,he]
      commutes' := fun k => poly_ext (K := K) fun c => by
        rw [he,AlgEquiv.commutes]
        change _ = (Polynomial.C _).eval _
        rw [eval_C] }
  refine ⟨F,fun a => ?_,fun a => (h a).2,he⟩
  have hh := he a 1
  rw [Units.val_one,map_one,one_pow,scale_one] at hh
  exact hh

end
end PhaseTwo.ManuscriptVolume
