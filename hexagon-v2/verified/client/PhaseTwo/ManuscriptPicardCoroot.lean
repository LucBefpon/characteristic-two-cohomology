import PhaseTwo.ManuscriptPicardMotion
import PhaseTwo.ManuscriptOrbitContraction
import PhaseTwo.SpanSparse

/-!
# The rank-one curves for the Picard group

For a root negated by the normalizer, conjugate its coroot by the
negative root element. Its velocity is unchanged in characteristic
two. Its action on the chosen representative replaces the positive
root parameter one by the square of the parameter on the line.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood

variable {A : Type} [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive} {x : Null G}

set_option synthInstance.maxHeartbeats 180000

open CharTwo.Symbol.RationalPath _root_.PhaseTwo.ManuscriptOrbit

variable {i : F.P}

def line (q : d.Root i) : Kˣ →* G.Point K :=
  (AffineGroup.conjugate (q.minus.u 1)⁻¹).point.comp (F.T.cocharHom (d.coroot i))

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem line_apply (q : d.Root i) (z : Kˣ) :
    line q z = q.minus.u 1 * F.T.τ (cocharacter (d.coroot i) z) * (q.minus.u 1)⁻¹ := by
  rw [line,MonoidHom.comp_apply,conjugate_at,inv_inv]
  rfl

theorem line_velocity (r : d.RootRank) (hd : d.NoDouble) (hi : i ∈ d.roots) (q : d.Root i) :
    HasVelocity (fun t => line q (unitLine 1 t)) q.corootTangent := by
  have hm : -i ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inr (by rwa [neg_neg]))
  have he := q.coroot_velocity.conj (q.minus.u 1)
  rw [Span.torus_shift r.support hd hm _ _ q.coroot_mem,q.coroot_pair,neg_pair,
    (d.reflection _ hi).1,Int.cast_neg,Int.cast_ofNat,CharTwo.two_eq_zero,neg_zero,
    zero_smul,smul_zero,add_zero] at he
  simp only [line_apply]
  exact he

omit [Algebra.FiniteType K A] in
theorem rank_one (hi : i ∈ d.roots) (hn : n * n = 1) (q : d.Root i) (hq : Root.NCompatible n q) :
    q.minus.u 1 * n * (q.minus.u 1)⁻¹ = q.plus.u 1 * (n*q.n) := by
  have hb : q.plus.u 1 * n = n * q.minus.u 1 := by
    rw [← hq 1,← mul_assoc,← mul_assoc,hn,one_mul]
  have hc : n * q.plus.u 1 = q.minus.u 1 * n := by
    rw [← hq 1,mul_assoc,hn,mul_one]
  have hu : q.minus.u 1 * q.minus.u 1 = 1 := by
    rw [← q.minus.add,CharTwo.add_self_eq_zero,q.minus.zero]
  rw [q.minus.involution,← Root.q_one,Root.q_symm q hi,← mul_assoc,hb,← mul_assoc,← mul_assoc,
    mul_assoc n (q.minus.u 1) (q.minus.u 1),hu,mul_one,hc]

omit [Algebra.FiniteType K A] in
theorem conjugate_line (hn : F.Implements n w.toLinearMap) (h₂ : n*n = 1)
    (hi : i ∈ d.roots) (hw : w i = -i) (q : d.Root i) (hq : Root.NCompatible n q)
    (g : G.Point K) (z : Kˣ) :
    g * line q z * n * (g * line q z)⁻¹ =
      (g*q.minus.u 1) * (q.plus.u (z.val^2) * (n*q.n)) * (g*q.minus.u 1)⁻¹ := by
  have hm : F.Implements (n*q.n) ((reflEquiv d i hi).trans w).toLinearMap :=
    hn.mul q.implements
  have hv : ((reflEquiv d i hi).trans w) i = i := by
    change w (d.rootReflection i i) = i
    rw [d.reflection_neg i hi,map_neg,hw,neg_neg]
  have hf : F.T.flow (d.coroot i) z (n*q.n) = n*q.n := by
    rw [← F.T.flow_reverse]
    exact fixed_coroot_flow hm hi hv _
  have hq' : F.T.flow (d.coroot i) z (q.plus.u 1) = q.plus.u (z.val^2) := by
    rw [F.T.flow_eq,q.plus.scales,character_pair,(d.reflection _ hi).1,mul_one]
    rfl
  let b := q.minus.u 1
  calc
    _ = (g*b) * F.T.flow (d.coroot i) z (b*n*b⁻¹) * (g*b)⁻¹ := by
      rw [F.T.flow_eq,line_apply]
      dsimp only [b]
      simp only [q.minus.involution,mul_inv_rev,mul_assoc]
    _ = _ := by
      dsimp only [b]
      rw [rank_one hi h₂ q hq,map_mul,hf,hq']

theorem coroot_motion (red : G.Reductive) (x : Null G) (r : d.RootRank) (hd : d.NoDouble)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (hi : i ∈ d.roots)
    (hw : w i = -i) (q : d.Root i) (hq : Root.NCompatible (expPoint red x).val q) :
    Motion red x (line q) q.corootTangent := by
  have h₂ : (expPoint red x).val * (expPoint red x).val = 1 := by
    rw [← sq]
    exact (expPoint red x).property
  refine ⟨line_velocity r hd hi q,coroot_fixed h₂ hi q hq,?_⟩
  intro g b
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  let m := (expPoint red x).val * q.n
  let l := g * q.minus.u 1
  obtain ⟨p,hp⟩ := q.plus.regular (G.regularR m ((AffineGroup.conjugate l⁻¹).pull a))
  refine ⟨p,fun z => ?_⟩
  have he : (g*line q z).eval (groupPull red x (Inversion.restrict G.σ a)) =
      (g * line q z * (expPoint red x).val * (g * line q z)⁻¹).eval a :=
    DFunLike.congr_fun (involution_orbit_test _ (expPoint red x).property red.smooth (g*line q z)) a
  rw [he,conjugate_line hn h₂ hi hw q hq,hp,← G.regular_apply _ (q.plus.u _),G.regular_right,
    G.regular_apply,← Hom.point_eval,conjugate_at,inv_inv]

end PhaseTwo.ManuscriptPicard
