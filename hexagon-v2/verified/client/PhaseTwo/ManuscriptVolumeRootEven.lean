import PhaseTwo.ManuscriptVolumeRootContract
import PhaseTwo.ManuscriptVolumeRootFactor
import Mathlib.Algebra.Polynomial.Expand

/-!
# Ordinary dilation on the normalization, including inseparable fibers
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

theorem derivative_regular {f : S red y →ₐ[K] Polynomial (S red y)}
    (hf : ∀ a (c : Kˣ), (f a).eval (algebraMap K (S red y) c.val) = scale red y (c^2) a)
    (b : Coord y.property) : derivative (f (inj red y b)) = 0 := by
  let := (normal red y).target
  obtain ⟨x,rfl⟩ := quotient_surjective y.property b
  change derivative (f (regular red y x)) = 0
  obtain ⟨q,rfl⟩ := G.polyD.restrict_surjective x
  have hd : (∑ i ∈ Finset.range (q.totalDegree+1), coneProj G i (G.polyD.restrict q)) =
      G.polyD.restrict q := by
    simp_rw [coneProj_restrict]
    rw [← map_sum,MvPolynomial.sum_homogeneousComponent]
  conv_lhs => rw [← hd,map_sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  let z := coneProj G i (G.polyD.restrict q)
  have he : f (regular red y z) = expand (S red y) 2 (C (regular red y z) * X ^ i) := by
    apply poly_ext (K := K)
    intro t
    rw [hf,scale_regular,coneDilation_coneDegree G _ (coneProj_mem_coneDegree G i _),
      map_smul,expand_eval,eval_mul,eval_C,eval_pow,eval_X,Units.val_pow_eq_pow_val,
      Algebra.smul_def,map_pow,map_pow,mul_comm]
  rw [he,derivative_expand]
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (Polynomial (S red y))) 2 (by decide)
  have hz : (↑(2:ℕ) : Polynomial (S red y)) = 0 := CharP.cast_eq_zero _ 2
  rw [hz,zero_mul,mul_zero]

theorem ordinary_poly (red : G.Reductive) (y : Null G) (a : S red y) :
    ∃ p : Polynomial (S red y),
      (∀ c : Kˣ, p.eval (algebraMap K (S red y) c.val) = scale red y c a) ∧
      ∃ k : K, p.eval 0 = algebraMap K (S red y) k := by
  let := (normal red y).target
  obtain ⟨f,hf,h₀,he⟩ := contract red y
  obtain ⟨b,q,hq,hb⟩ := (normal red y).birational a
  have hq' : f (inj red y q) ≠ 0 := by
    intro h
    have hh := hf (inj red y q)
    rw [h,eval_zero] at hh
    exact hq ((normal red y).injective (hh.symm.trans (map_zero _).symm))
  have hh := derivative_regular he b
  rw [← hb,map_mul,derivative_mul,derivative_regular he q,mul_zero,add_zero] at hh
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (S red y)) 2 (by decide)
  have hx := Polynomial.expand_contract 2 (mul_eq_zero.mp hh |>.resolve_right hq') (by decide : 2 ≠ 0)
  refine ⟨Polynomial.contract 2 (f a),?_,?_⟩
  · intro t
    obtain ⟨j,rfl⟩ := unit_root t (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2))
    rw [Units.val_pow_eq_pow_val,map_pow,← expand_eval,hx,he]
  obtain ⟨k,hk⟩ := h₀ a
  rw [← hx,expand_eval,zero_pow (by decide : 2 ≠ 0)] at hk
  exact ⟨k,hk⟩

end
end PhaseTwo.ManuscriptVolume
