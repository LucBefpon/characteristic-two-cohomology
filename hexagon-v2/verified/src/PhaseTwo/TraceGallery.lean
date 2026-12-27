import PhaseTwo.TracePair
import CharTwo.VertexGallery

/-!
# Evaluating the positive product by a gallery

For z² = v(n·v) with v highest of weight the root sum, work on each
left translate of the upper cell. The same gallery applies on all
translates. It identifies the square of the top derivative with the
product of v and a single translate of v. The latter has the original
weight and is therefore a scalar multiple by big-cell density.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {v y z : A}

omit [CharP K 2] [IsAlgClosed K] in
theorem translate_ne (g : G.Point K) (hv : v ≠ 0) : G.regularR g v ≠ 0 := by
  intro h
  have he := congrArg (G.regularR g⁻¹) h
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at he
  exact hv he

omit [CharP K 2] in
theorem top_proj (q : d.SectionData) {α : F.P} (hu : Upper F v) (hv : Eigen F α v)
    (f : A →ₗ[K] K) (hf : f v = 0) (g : G.Point K) :
    f (d.rightSplit.proj α (G.regularR g v)) = 0 := by
  let a := G.rightRegular.rep.coeff (f.comp (d.rightSplit.proj α)) v
  have he (t : G.Point K) : t.eval a = f (d.rightSplit.proj α (G.regularR t v)) := by
    change (G.pointDual t).lin _ = _
    rw [show a = _ from rfl,Representation.coeff_eval,point_action,LinearMap.comp_apply]
  have ha : G.σ a = 0 := by
    apply q.big.opposite_dense
    rintro u hu' _ ⟨t,rfl⟩ w hw
    have hp := d.right_eig_iff.mpr hv
    have hl := right_lowers d.regular_split q.big.down
    rw [G.regular_apply,← Point.inv_eval,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,inv_inv,he,
      map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hu u hu',hv,map_smul,map_smul,
      d.rightSplit.lower_proj hl (d.rightSplit.bound_single hp le_rfl) hw rfl,
      d.rightSplit.proj_same hp,map_smul,hf,smul_zero]
  rw [← he,G.involutive.injective (ha.trans (map_zero _).symm),map_zero]

omit [CharP K 2] in
theorem top_translate (q : d.SectionData) {α : F.P} (hu : Upper F v) (hv : Eigen F α v)
    (he : G.ε v = 1) (g : G.Point K) (hy : Eigen F α (G.regularR g v)) :
    G.regularR g v = G.ε (G.regularR g v) • v := by
  apply q.separates
  intro t
  let f := t.eval.toLinearMap - t.eval v • G.ε.toLinearMap
  have hf : f v = 0 := by
    change t.eval v - t.eval v * G.ε v = 0
    rw [he,mul_one,sub_self]
  have h := top_proj q hu hv f hf g
  rw [d.rightSplit.proj_same (d.right_eig_iff.mpr hy)] at h
  change t.eval (G.regularR g v) - t.eval v * G.ε (G.regularR g v) = 0 at h
  rw [map_smul,smul_eq_mul,mul_comm]
  exact sub_eq_zero.mp h

variable [Algebra.FiniteType K A]

theorem gallery_product (hs : p.RootSpaces) (sep : G.separating) (hr : d.NoDouble)
    (hu : Upper F v) (hy : y ∈ d.inducedSpace d.rootSum) (hz : z^2 = v*y) :
    ∃ g : G.Point K, p.traceOp z ^ 2 = v*G.regularR g y := by
  obtain ⟨g,l,hnd,hl,he⟩ := hs.full_gallery sep hs.support.positive hr
  refine ⟨g,sep fun t => ?_⟩
  have hm := d.inducedSpace_stable _ t⁻¹ _ hy
  have hxy : CellSquare F (G.regularL t⁻¹ z) (t.eval v • G.regularL t⁻¹ y) := by
    intro u h
    rw [G.regular_left,inv_inv,map_smul,Pi.smul_apply,smul_eq_mul,G.regular_left,
      inv_inv,← Pi.pow_apply,← map_pow,hz,map_mul,Pi.mul_apply,← G.regular_right v,hu u h]
    rfl
  have eq := he _ _ ((d.inducedSpace d.rootSum).smul_mem (t.eval v) hm) hxy 1
    (unipotents_one F.plus)
  rw [hs.trace_order hnd hl,p.trace_left sep,G.regular_left,inv_inv,mul_one,G.regular_right,
    one_mul,map_smul,Pi.smul_apply,smul_eq_mul,G.regular_left,inv_inv,← G.regular_right] at eq
  rw [map_pow,map_mul]
  exact eq

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem cancel_eigen [IsDomain A] {α : F.P} (hv : v ≠ 0) (hw : Eigen F α v)
    (he : Eigen F (α+α) (v*y)) : Eigen F α y := by
  intro t
  have h := he t
  rw [show G.regularR (F.T.τ t) (v*y) = G.regularR (F.T.τ t) v * G.regularR (F.T.τ t) y
    from map_mul (G.rightPull _) _ _,hw,character_add,Units.val_mul,← smul_smul,
    smul_mul_assoc] at h
  apply mul_left_cancel₀ hv
  rw [mul_smul_comm]
  exact smul_right_injective A (Units.ne_zero (character α t)) h

theorem gallery (red : G.Reductive) (q : d.SectionData) (hs : q.parameters.RootSpaces)
    (hr : d.NoDouble) (hi : F.Implements q.parameters.n d.w₀.toLinearMap)
    (hv : v ≠ 0) (he : G.ε v = 1) (hu : Upper F v) (hw : Eigen F d.rootSum v)
    (hz : z^2 = v*G.regularR q.parameters.n v) (ht : Eigen F 0 z) :
    ∃ c : K, c ≠ 0 ∧ borel q.parameters z = c • v := by
  let := red.domain
  let := G.coordinate_char
  obtain ⟨g,hg⟩ := gallery_product hs q.separates hr hu
    (longest_mem hs q.separates q.opposes hi hu hw) hz
  rw [← mul_apply_eq_comp,← map_mul] at hg
  have htop := q.parameters.trace_weight ht
  rw [zero_add] at htop
  have hy := cancel_eigen hv hw (by rw [← hg,pow_two];exact eigen_mul htop htop)
  have hh := top_translate q hu hw he _ hy
  have hn : G.ε (G.regularR (g*q.parameters.n) v) ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hh
    exact translate_ne _ hv hh
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (G.ε (G.regularR (g*q.parameters.n) v))
    (by decide : 0 < (2 : ℕ))
  refine ⟨c,fun hz => hn (by rw [← hc,hz,zero_pow (by decide : 2 ≠ 0)]),?_⟩
  rw [borel_zero_weight ht]
  apply frobenius_inj A 2
  rw [frobenius_def,frobenius_def,hg,hh,mul_smul_comm,smul_pow,hc,pow_two]

end
end PhaseTwo.Trace
