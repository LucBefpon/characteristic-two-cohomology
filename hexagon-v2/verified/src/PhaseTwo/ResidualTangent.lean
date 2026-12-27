import PhaseTwo.ResidualSection
import CharTwo.VertexMatrixConeLie

/-!
# Tangent exactness of the central quotient

Apply the local section to dual-number valued points. The section sends
one to one by uniqueness. The kernel is computed on the full split
torus functor.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
variable [Infinite K] {r : ℕ} {T : G.Torus r} {L : AffineGroup K B}

omit [Infinite K] in
theorem dual_origin (x : G.lie) (a : A) :
    DualTest.origin K K ((point (G.lie_derives x)).eval a) = G.ε a :=
  congrArg (fun p : G.Point K => p.eval a) (point_origin (G.lie_derives x))

omit [Infinite K] in
theorem dual_slope (x : G.lie) (a : A) :
    slope K K ((point (G.lie_derives x)).eval a) = x.val.lin a :=
  LinearMap.congr_fun (point_slope (G.lie_derives x)) a

omit [Infinite K] in
theorem dual_map (f : G.Hom L) (x : G.lie) :
    f.point (point (G.lie_derives x)) = point (L.lie_derives (f.tangent x)) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Hom.point_eval]
  change cut K 2 (Polynomial.C (G.ε (f.pull a)) + Polynomial.X * Polynomial.C (x.val.lin (f.pull a))) =
    cut K 2 (Polynomial.C (L.ε a) + Polynomial.X * Polynomial.C ((f.tangent x).val.lin a))
  rw [Hom.tangent_apply]
  have he : G.ε (f.pull a) = L.ε a :=
    congrArg (fun p : L.Point K => p.eval a) (map_one f.point)
  rw [he]

omit [Infinite K] in
theorem dual_zero (G : AffineGroup K A) : point (G.lie_derives 0) = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change cut K 2 (Polynomial.C (G.ε a) + Polynomial.X * Polynomial.C (0 : K)) =
    cut K 2 (Polynomial.C (G.ε a))
  rw [map_zero,mul_zero,add_zero]

omit [Infinite K] in
theorem dual_unit (u : Trunc K 2) (h : DualTest.origin K K u = 1) : IsUnit u := by
  have hn : IsNilpotent (u-1) := by
    obtain ⟨p,hp⟩ := cut_surjective (K := K) 2 (u-1)
    have he : Polynomial.X ∣ p := by
      rw [Polynomial.X_dvd_iff,← DualTest.origin_cut (K := K),hp,map_sub,h,
        map_one,sub_self]
    refine ⟨2,?_⟩
    rw [← hp,← map_pow,cut_zero_iff]
    exact pow_dvd_pow_of_dvd he _
  simpa only [sub_add_cancel] using hn.isUnit_add_one

variable (hs : G.separating) (hc : T.τ.range ≤ Subgroup.center (G.Point K))

theorem tangent_kernel :
    (projection hs hc).tangent.ker = subgroupLie T.τ.range := by
  ext x
  constructor
  · intro hx a ha
    have h : (projection hs hc).point (point (G.lie_derives x)) = 1 := by
      rw [dual_map,LinearMap.mem_ker.mp hx,dual_zero]
    have ht := (fibre hs hc _).mp h
    rw [T.splitMap_range,Hull.points] at ht
    rw [← dual_slope,ht a ha,map_zero]
  intro hx
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  apply Dual.ext
  intro a
  change x.val.lin a.val = 0
  have he : x.val.lin (a.val - algebraMap K A (G.ε a.val)) = 0 := by
    apply hx
    intro z hz
    rw [map_sub,AlgHom.commutes]
    exact sub_eq_zero.mpr (by
      simpa only [one_mul,Point.one_eval] using (invariant_iff hs _).mp a.property _ hz 1)
  rwa [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,
    show x.val.lin 1 = 0 from ((G.mem_lie _).mp x.property).one,smul_zero,sub_zero] at he

theorem tangent_surjective : Function.Surjective (projection hs hc).tangent := by
  intro y
  obtain ⟨d⟩ := frame_exists T
  let L := quotientGroup hs hc
  let u : L.Point (Trunc K 2) := point (L.lie_derives y)
  have hu : IsUnit (u.eval d.disc) := dual_unit _ ((dual_origin y _).trans d.disc_one)
  obtain ⟨x,⟨hx,he⟩,_⟩ := d.local_section hu
  have h₀ : Point.extend (DualTest.origin K K) x = 1 := by
    apply d.unique (p := L.ε)
    · rw [show L.ε d.disc = 1 from d.disc_one]; exact isUnit_one
    · intro k
      change DualTest.origin K K (x.eval _) = 1
      rw [hx k,map_one]
    · exact d.identity_fixed
    · change (DualTest.origin K K).comp (x.eval.comp (G.rightInvariants T.τ.range).val) = _
      rw [he]
      exact AlgHom.ext (dual_origin y)
    · rfl
  have hz := slope_derives x
  rw [h₀] at hz
  let v : G.lie := ⟨Dual.ofLin G ((slope K K).comp x.eval.toLinearMap),hz⟩
  refine ⟨v,Subtype.ext (Dual.ext fun a => ?_)⟩
  change slope K K (x.eval.comp (G.rightInvariants T.τ.range).val a) = y.val.lin a
  rw [he]
  exact dual_slope _ _

end
end PhaseTwo.Residual
