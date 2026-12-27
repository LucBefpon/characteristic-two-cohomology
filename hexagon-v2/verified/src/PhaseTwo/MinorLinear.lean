import PhaseTwo.MinorLaw

/-!
# A regular coordinate on a simple negative root subgroup

Take a diagonal eigenfunction with nonzero derivative on the given
root subgroup. The weight identity for the derivative prescribes the
whole restriction. The coordinate is invariant under every cocharacter
orthogonal to the root.
-/
namespace PhaseTwo.Minor
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a b lam : F.P} {f : A}

open CharTwo.PhaseTwo.AC Polynomial
variable [IsAlgClosed K]

theorem diagonal_detect (F : G.Flag) {v : G.lie} (hv : v ≠ 0) :
    ∃ (q : A) (i : F.P), q ∈ F.T.testWeights.eig G.diagonal i ∧ v.val.lin q ≠ 0 := by
  by_contra h
  apply hv
  apply Subtype.ext
  apply Dual.ext
  intro a
  let s := F.T.diagonal_split
  rw [← s.sum_proj a,map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    by_contra hn
    exact h ⟨_,i,s.weight_proj i a,hn⟩

variable [CharP K 2]

theorem parameter_weight (p : F.Parameter b) (hp : p.vector ≠ 0) :
    ∃ q : A, p.vector.val.lin q ≠ 0 ∧ ∀ (t : TorusPoints K F.rank) (g : G.Point K),
      (F.T.τ t * g * (F.T.τ t)⁻¹).eval q = (character b t : K) * g.eval q := by
  obtain ⟨q,i,hq,hn⟩ := diagonal_detect F hp
  refine ⟨q,hn,fun t g => ?_⟩
  have he : (conjugate (F.T.τ t)⁻¹).pull q = (character i t⁻¹ : K) • q := by
    rw [← G.diagonal_apply,← map_inv]
    exact F.T.test_eig_iff.mp hq _
  have hv : (character i t⁻¹ : K) = (character b t : K) := by
    apply mul_right_cancel₀ hn
    have hv := congrArg (fun z : G.lie => z.val.lin q) (p.vector_weight t)
    change p.vector.val.lin ((conjugate (F.T.τ t)⁻¹).pull q) =
      (character b t : K) * p.vector.val.lin q at hv
    rwa [he,map_smul,smul_eq_mul] at hv
  have h := congrArg g.eval he
  rwa [← Hom.point_eval,conjugate_at,inv_inv,map_smul,smul_eq_mul,hv] at h

theorem lower_coordinate (p : F.Parameter (-a)) (hp : p.vector ≠ 0)
    (c : F.Y) (hc : Lattice.pair a c = 2) :
    ∃ q : A, (∀ z : K, (p.u z).eval q = z) ∧
      ∀ (η : F.Y), Lattice.pair a η = 0 → ∀ (z : Kˣ) (g : G.Point K),
        (F.T.τ (cocharacter η z) * g * (F.T.τ (cocharacter η z))⁻¹).eval q = g.eval q := by
  obtain ⟨q,hn,hq⟩ := parameter_weight p hp
  let u := (p.u 1).eval q
  have h : p.path.eval q = X * C u := by
    apply poly_units_ext
    intro z
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : K) (by decide : 0 < 2)
    have hw' : w ≠ 0 := fun h => z.ne_zero (by rw [← hw,h,zero_pow (by decide)])
    let t := cocharacter (-c) (Units.mk0 w hw')
    have ht : (character (-a) t : K) = (z : K) := by
      rw [show t = _ from rfl,character_pair,neg_pair,Torus.reverse_pair,hc,neg_neg,zpow_two,
        Units.val_mul]
      exact (sq w).symm.trans hw
    have he := hq t (p.u 1)
    rw [p.scales,ht,mul_one] at he
    rw [← Point.specializeAt_eval,p.path_at,eval_mul,eval_X,eval_C]
    exact he
  have hu : u ≠ 0 := by
    intro hz
    apply hn
    rw [p.vector_apply,h,hz,map_zero,mul_zero,coeff_zero]
  refine ⟨u⁻¹ • q,fun z => ?_,fun η he z g => ?_⟩
  · rw [map_smul,smul_eq_mul,← p.path_at,Point.specializeAt_eval,h,eval_mul,eval_X,eval_C,
      mul_comm z,inv_mul_cancel_left₀ hu]
  rw [map_smul,map_smul,hq,character_pair,neg_pair,he,neg_zero,zpow_zero,Units.val_one,one_mul]

end
end PhaseTwo.Minor
