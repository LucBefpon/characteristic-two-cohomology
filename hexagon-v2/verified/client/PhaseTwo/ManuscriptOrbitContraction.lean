import PhaseTwo.IntervalPoints
import PhaseTwo.RepStationaryRoots
import PhaseTwo.RepDescent
import PhaseTwo.RepDifferences

/-!
# Rank-one specializations in an involution orbit closure

If an involutive normalizer negates a root, multiplying it by a
compatible rank-one representative gives a point of the same closure.
Indeed one opposite root factor times that product is conjugate to the
original normalizer. The negative coroot contracts this factor and
fixes the product.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity CharTwo.Extension.WeylInvolutions
open CharTwo.AstraSprint.Lines PhaseTwo.Rep PhaseTwo.Interval

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {red : G.Reductive}
    {n m : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {x : Null G} {a : F.P}

theorem on_contract {μ : F.Y} (h : On red x (n*m)) (hn : F.Contracts μ n)
    (hm : ∀ z : Kˣ, F.T.flow μ z m = m) : On red x m := by
  apply on_iff.mpr
  intro f hf
  obtain ⟨p,hp,hz⟩ := hn (G.regularR m f)
  have he (g : G.Point K) : g.eval (G.regularR m f) = (g*m).eval f :=
    G.regular_right f m g
  have hzero : p = 0 := by
    apply poly_units_ext
    intro z
    have ho : On red x (F.T.flow μ z (n*m)) := by
      rw [F.T.flow_eq]
      exact h.conj _
    rw [map_mul,hm] at ho
    rw [hz,← F.T.flow_eq,he,Polynomial.eval_zero]
    exact on_iff.mp ho f hf
  have h1 := he 1
  rw [one_mul,Point.one_eval,Algebra.algebraMap_self_apply,← hp,hzero,Polynomial.eval_zero] at h1
  exact h1.symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem fixed_coroot_flow (hn : F.Implements n w.toLinearMap)
    (ha : a ∈ d.roots) (hw : w a = a) (z : Kˣ) :
    F.T.flow (-d.coroot a) z n = n := by
  obtain ⟨b,hb,he⟩ := hn (cocharacter (-d.coroot a) z)
  have ht : b = cocharacter (-d.coroot a) z := by
    apply Lattice.character_separates_points
    intro i
    rw [← he,LinearEquiv.coe_coe,character_pair,character_pair,pair_neg (F := F),pair_neg (F := F),
      fixed_pair hn ha hw]
  rw [ht] at hb
  have hc : F.T.τ (cocharacter (-d.coroot a) z) * n = n * F.T.τ (cocharacter (-d.coroot a) z) := by
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using congrArg (n * ·) hb
  rw [F.T.flow_eq,hc,mul_inv_cancel_right]

theorem on_rank_one (h : On red x n) (hn : F.Implements n w.toLinearMap)
    (ha : a ∈ d.roots) (hw : w a = -a) (q : d.Root a) (hq : Root.NCompatible n q) :
    On red x (n*q.n) := by
  have hi : n*n = 1 := by rw [← sq,h.square]
  have hb : q.minus.u 1 * n = n * q.plus.u 1 := by
    rw [← hq 1,mul_assoc,hi,mul_one]
  have hc : n * q.minus.u 1 = q.plus.u 1 * n := by
    rw [← hq 1,← mul_assoc,← mul_assoc,hi,one_mul]
  have hu : q.plus.u 1 * q.plus.u 1 = 1 := by
    rw [← q.plus.add,CharTwo.add_self_eq_zero,q.plus.zero]
  have hprod : q.minus.u 1 * (n*q.n) = q.plus.u 1 * n * (q.plus.u 1)⁻¹ := by
    rw [q.plus.involution,q.representative,← mul_assoc,hb,← mul_assoc,← mul_assoc,
      mul_assoc n (q.plus.u 1) (q.plus.u 1),hu,mul_one,hc]
  have ho : On red x (q.minus.u 1 * (n*q.n)) := by rw [hprod]; exact h.conj _
  have hm : F.Implements (n*q.n) ((reflEquiv d a ha).trans w).toLinearMap :=
    hn.mul q.implements
  have hv : ((reflEquiv d a ha).trans w) a = a := by
    change w (d.rootReflection a a) = a
    rw [d.reflection_neg a ha,map_neg,hw,neg_neg]
  apply on_contract ho (q.minus.contracted (-d.coroot a) ?_ 1) (fixed_coroot_flow hm ha hv)
  rw [neg_pair,pair_neg (F := F),neg_neg,(d.reflection a ha).1]
  decide

end PhaseTwo.ManuscriptOrbit
