import PhaseTwo.RepLifts

/-!
# The open Borel orbit in an involution class

On the class, a single coefficient of the minimum-height weight gives
a principal open neighborhood contained in the Borel orbit. Indeed,
nonvanishing forces equality of the two normalizer actions, and both
involution lifts of this action differ by torus conjugation.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def OpenAt (F : G.Flag) (n : G.Point K) : Prop :=
  ∃ a : A, n.eval a ≠ 0 ∧ ∀ z : G.Point K, IsConj n z → z.eval a ≠ 0 →
    ∃ b ∈ F.plus, b * n * b⁻¹ = z

theorem same_cell_orbit (red : G.Reductive) {n : G.Point K} (hi : n⁻¹ = n)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x)
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap) (hl : MinimalHeight d n w x)
    {z : G.Point K} (hc : IsConj n z)
    (hz : d.regular_split.proj (w d.rootSum) (G.regularL z x) ≠ 0) :
    ∃ b ∈ F.plus, b * n * b⁻¹ = z := by
  obtain ⟨p,hp,m,v,hm,q,hq,rfl⟩ := bruhat red F d z
  have hlow := cell_lowest red hx hh hp hm hq
  have hle := hl _ hc _ hlow
  have he : w = v := sum_injective red d hn hm
    (Classical.byContradiction fun h => hz (hlow.2 _ h hle))
  subst v
  have hc' : IsConj n (m * (q * p)) := by
    refine hc.trans (isConj_iff.mpr ⟨p⁻¹,?_⟩)
    simp only [inv_inv,mul_assoc,inv_mul_cancel_left]
  have ht := minimal_factor_torus red hi hx hh (F.plus.mul_mem hq hp) hc' hm hl
  obtain ⟨s,hs,hs'⟩ := conjugate_lifts_by_torus red d (implements_mul_torus hm ht) hn
    (conjugate_inv hi hc') hi
  refine ⟨p*s,F.plus.mul_mem hp (F.torus_plus hs),?_⟩
  calc
    _ = p * (s * n * s⁻¹) * p⁻¹ := by simp only [mul_inv_rev,mul_assoc]
    _ = _ := by rw [hs']; simp only [mul_assoc,mul_inv_cancel,mul_one]

theorem open_at_minimum (red : G.Reductive) {n : G.Point K} (hi : n⁻¹ = n)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x)
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap) (hl : MinimalHeight d n w x) :
    OpenAt F n := by
  let p := d.regular_split.proj (w d.rootSum)
  have hv : p (G.regularL n x) ≠ 0 := by
    rw [show p (G.regularL n x) = G.regularL n x from
      d.regular_split.proj_same (hn.weight hh.1)]
    exact act_ne G n hx
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hv
  obtain ⟨a,ha⟩ := regular_coefficients G (f.comp p) x
  refine ⟨a,?_,fun z hc hz => same_cell_orbit red hi hx hh hn hl hc ?_⟩
  · rw [ha,LinearMap.comp_apply,hf]
    exact one_ne_zero
  intro he
  apply hz
  rw [ha,LinearMap.comp_apply,he,map_zero]

theorem exists_open_normalizer (red : G.Reductive) (d : F.Data)
    (y : G.Point K) (hy : y ^ 2 = 1) :
    ∃ n : G.Point K, IsConj y n ∧ n⁻¹ = n ∧ OpenAt F n ∧
      ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap ∧ w.symm = w ∧
      ∃ x : A, x ≠ 0 ∧ d.weights.Highest G.regularL d.rootSum x ∧ MinimalHeight d n w x := by
  have hi : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  obtain ⟨x,hx,hh⟩ := exists_highest red d
  obtain ⟨n,hc,w,hn,hl⟩ := minimal_normalizer red y hi hx hh
  have hni := conjugate_inv hi hc
  exact ⟨_,hc,hni,open_at_minimum red hni hx hh hn hl,
    w,hn,action_involutive hn hni,x,hx,hh,hl⟩

end PhaseTwo.Rep
