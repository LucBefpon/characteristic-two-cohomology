import PhaseTwo.RepNormalizer

/-!
# Making every simple descent an eigenroot

Among the normalizer representatives of an involution choose one with
maximal height of the translated regular weight. If a simple root changes
sign without becoming its own negative, conjugation by its simple
representative strictly increases the height. The proof works for
reducible root systems and keeps the central lattice unchanged.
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

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem refl_apply {a : F.P} (ha : a ∈ d.roots) (x : F.P) :
    reflEquiv d a ha x = x - Lattice.pair x (d.coroot a) • a := rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem right_increases (hs : d.RootSupport) {w : F.P ≃ₗ[ℤ] F.P} {a : F.P}
    (ha : a ∈ d.roots) (hneg : -w a ∈ d.roots) :
    d.height (w d.rootSum) < d.height (w (reflEquiv d a ha d.rootSum)) := by
  have hp := sum_regular hs ha
  have hn := hs.positive _ hneg
  rw [height,neg_pair] at hn
  rw [refl_apply,map_sub,map_smul,height,height,sub_pair,smul_pair]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hp (by omega)))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem left_increases (hs : d.RootSupport) {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap) {a : F.P}
    (ha : a ∈ d.roots) (hneg : -w.symm a ∈ d.roots) :
    d.height (w d.rootSum) < d.height (reflEquiv d a ha (w d.rootSum)) := by
  have he := negative_pair ha hn.inv_equiv hneg (w d.rootSum)
  rw [w.symm_apply_apply,neg_pair] at he
  have hp := sum_regular hs hneg
  have hq : Lattice.pair (w d.rootSum) (d.coroot a) < 0 := by omega
  rw [refl_apply,height,height,sub_pair,smul_pair]
  exact lt_sub_iff_add_lt.mpr
    (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hq (hs.positive _ ha)))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem action_involutive {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n) : w.symm = w := by
  have h := hn.inv_equiv
  rw [hi] at h
  exact LinearEquiv.ext fun i => DFunLike.congr_fun (h.unique hn) i

theorem conjugation_increases (red : G.Reductive) {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    {a : F.P} (ha : a ∈ d.roots) (hsim : a ∈ simpleRoots d.roots)
    (hneg : -w a ∈ d.roots) (hne : w a ≠ -a) :
    ∃ m : G.Point K, IsConj n m ∧ ∃ v : F.P ≃ₗ[ℤ] F.P, F.Implements m v.toLinearMap ∧
      d.height (w d.rootSum) < d.height (v d.rootSum) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let r := (rank.rootGroups hd).root a ha
  let s := reflEquiv d a ha
  have hr : F.Implements r.n s.toLinearMap := r.implements
  have hv : F.Implements (n * r.n) (s.trans w).toLinearMap := hn.mul hr
  have hneg' : -(s.trans w).symm a ∈ d.roots := by
    change -(d.rootReflection a (w.symm a)) ∈ d.roots
    rw [action_involutive hn hi,← map_neg]
    apply rank.support.simple_reflects hd hsim hneg
    intro he
    apply hne
    exact (neg_neg (w a)).symm.trans (congrArg Neg.neg he.symm)
  refine ⟨r.n * (n * r.n),isConj_iff.mpr ⟨r.n,by rw [r.inv,mul_assoc]⟩,
    (s.trans w).trans s,hr.mul hv,?_⟩
  exact (right_increases rank.support ha hneg).trans (left_increases rank.support hv ha hneg')

theorem maximal_normalizer (red : G.Reductive) (d : F.Data)
    (y : G.Point K) (hy : y⁻¹ = y) :
    ∃ n : G.Point K, IsConj y n ∧ ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap ∧
      ∀ a ∈ simpleRoots d.roots, -w a ∈ d.roots → w a = -a := by
  obtain ⟨n,hc,w,hn,hmin⟩ := minimum_realized F (IsConj y)
    (fun w => -d.height (w d.rootSum)) (conjugate_normalizer red d y hy)
  refine ⟨n,hc,w,hn,fun a hs hneg => ?_⟩
  by_contra hne
  obtain ⟨m,hm,v,hv,hlt⟩ := conjugation_increases red hn (conjugate_inv hy hc)
    (mem_simpleRoots.mp hs).1 hs hneg hne
  exact hlt.not_ge (neg_le_neg_iff.mp (hmin m (hc.trans hm) v hv))

end PhaseTwo.Rep
