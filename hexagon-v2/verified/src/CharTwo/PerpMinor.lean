import CharTwo.PerpCascade
import CharTwo.VertexGaussTrace

/-!
# A regular equation fixed on the right by perpendicular parameters

On a perpendicular rank-one group the Gauss formula gives a polynomial
that is also polynomial in the inverse variable. Thus the upper
parameter fixes the minor as well as the lower parameter.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b : F.P} {c : A}
    (hc : F.Minor a c)

include hc
theorem Minor.on_torus (t : TorusPoints K F.rank) :
    (F.T.τ t).eval c = (character (-a) t : K) := by
  simpa only [one_mul,mul_one] using
    hc.at_product (unipotents_one F.plus) t (unipotents_one F.minus)

theorem Minor.differential {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) :
    G.jetCovector c v = -F.T.dChar a v := by
  rw [← F.T.dChar_neg hv,F.T.dChar_eq hv _ hc.on_torus]
  rfl

variable [CharP K 2] [Infinite K]

theorem Minor.perpendicular (sep : G.separating) (r : d.Root b) (hb : b ∈ d.roots)
    (hz : Lattice.pair a (d.coroot b) = 0) (x : K) : G.regularR (r.plus.u x) c = c := by
  apply sep
  intro u
  let f := fun v => r.plus.path.eval (G.regularL v⁻¹ c)
  have hf (v : G.Point K) (t : K) : (f v).eval t = G.regular c (v*r.plus.u t) := by
    rw [show f v = _ from rfl,← Point.specializeAt_eval,r.plus.path_at,
      ← G.regular_apply,G.regular_left,inv_inv]
  have hd : (f u).natDegree = 0 := by
    by_cases h0 : f u = 0
    · rw [h0,natDegree_zero]
    have he (z : Kˣ) : (f u).eval (z : K) =
        (↑(z ^ (0:ℤ)) : K) * (f (u*r.n)).eval (↑(z⁻¹) : K) := by
      rw [zpow_zero,Units.val_one,one_mul,hf,hf,← G.regular_right]
      have ht : G.regularR (r.plus.u (z : K)) c =
          G.regularR (r.plus.u (z : K) * r.minus.u (↑(z⁻¹) : K)) c := by
        rw [map_mul,mul_apply_eq_comp,hc.lower _ (r.negative _)]
      rw [ht,r.gauss_shift hb,map_mul,mul_apply_eq_comp,hc.torus,character_pair,neg_pair,hz,
        neg_zero,zpow_zero,Units.val_one,one_smul,G.regular_right,mul_assoc]
    have := poly_reciprocal_degree h0 he
    omega
  change G.regular _ u = G.regular c u
  rw [G.regular_right,← hf]
  have he : (f u).eval 0 = G.regular c u := by rw [hf,r.plus.zero,mul_one]
  rw [← he,eq_C_of_natDegree_eq_zero hd,eval_C,eval_C]

end
end CharTwo.AffineGroup.Flag
