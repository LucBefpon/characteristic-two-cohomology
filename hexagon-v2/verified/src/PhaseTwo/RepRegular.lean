import PhaseTwo.RepTorus

/-!
# The regular weight given by the sum of the positive roots

The signed coroot pairing is equivariant under any realized lattice
automorphism. This is the finite-normalizer argument for involutory
symmetries applied to a general inverse pair. A normalizer fixing the
regular weight preserves the signs of all roots, and hence acts trivially.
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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem signed_pair (d : F.Data) (w v : Module.End ℤ F.P)
    (hinv : ∀ i, v (w i) = i)
    {a b : F.P} (ha : a ∈ d.roots) (hb : b ∈ d.roots)
    (hc : w * d.rootReflection a * v ∈ F.normalizerMaps) (he : w a = b) (x : F.P) :
    Lattice.pair (w x) (d.coroot b) = Lattice.pair x (d.coroot a) := by
  let u := d.rootReflection b * (w * d.rootReflection a * v)
  have hu : u ∈ F.normalizerMaps :=
    F.normalizerMaps.mul_mem (d.reflection_normalizes b hb) hc
  have hs : v b = a := by rw [← he,hinv]
  have huv : u b = b := by
    change d.rootReflection b (w (d.rootReflection a (v b))) = b
    rw [hs,d.reflection_neg a ha,map_neg,he,map_neg,d.reflection_neg b hb,neg_neg]
  have hux : u (w x) = w x +
      (Lattice.pair x (d.coroot a) - Lattice.pair (w x) (d.coroot b)) • b := by
    change d.rootReflection b (w (d.rootReflection a (v (w x)))) = _
    rw [hinv,d.reflection_apply a x,map_sub,map_smul,he,map_sub,map_smul,
      d.reflection_neg b hb,smul_neg,sub_neg_eq_add,d.reflection_apply,
      sub_smul,sub_add_eq_add_sub,add_sub_assoc]
  exact (sub_eq_zero.mp (no_transvection hu huv hux ((d.positive _).mp hb).1)).symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem negative_pair {a : F.P} (ha : a ∈ d.roots)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hb : -w a ∈ d.roots) (x : F.P) :
    Lattice.pair (-w x) (d.coroot (-w a)) = Lattice.pair x (d.coroot a) := by
  apply signed_pair d (-w.toLinearMap) (-w.symm.toLinearMap) _ ha hb _ rfl
  · intro i
    change -(w.symm (-(w i))) = i
    rw [map_neg,w.symm_apply_apply,neg_neg]
  rw [neg_mul,neg_mul_neg]
  exact F.normalizerMaps.mul_mem
    (F.normalizerMaps.mul_mem ⟨_,hn⟩ (d.reflection_normalizes _ ha)) ⟨_,hn.inv_equiv⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem sum_regular (hs : d.RootSupport) {a : F.P} (ha : a ∈ d.roots) :
    0 < Lattice.pair d.rootSum (d.coroot a) := by
  rw [rootSum,sum_pair]
  exact hs.signed.strictly_dominant ha

theorem preserves_pos_id (red : G.Reductive) (d : F.Data)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hp : ∀ a ∈ d.roots, w a ∈ d.roots) (i : F.P) : w i = i := by
  have h₀ := ((d.longest_iff_signs red d.w₀).mp d.longest).2
  have h : F.Longest (w.trans d.w₀) := (d.longest_iff_signs red _).mpr
    ⟨F.normalizerMaps.mul_mem d.longest_normalizes ⟨n,hn⟩,fun a ha => h₀ _ (hp a ha)⟩
  exact d.w₀.injective (DFunLike.congr_fun (Longest.unique red h d.longest) i)

theorem sum_stabilizer (red : G.Reductive) (d : F.Data)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hw : w d.rootSum = d.rootSum) (i : F.P) : w i = i := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  apply preserves_pos_id red d hn _ i
  intro a ha
  rcases moved_root rank.support ha hn with h|h
  · exact h
  have h₁ := sum_regular rank.support ha
  have h₂ := sum_regular rank.support h
  have he := negative_pair ha hn h d.rootSum
  rw [hw,neg_pair] at he
  omega

theorem sum_injective (red : G.Reductive) (d : F.Data)
    {n m : G.Point K} {w v : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (hm : F.Implements m v.toLinearMap)
    (he : w d.rootSum = v d.rootSum) : w = v := by
  have hw : F.Implements (m⁻¹ * n) (w.trans v.symm).toLinearMap := hm.inv_equiv.mul hn
  have hx : (w.trans v.symm) d.rootSum = d.rootSum := by
    change v.symm (w d.rootSum) = _
    rw [he,v.symm_apply_apply]
  apply LinearEquiv.ext
  intro i
  exact v.symm_apply_eq.mp (sum_stabilizer red d hw hx i)

end PhaseTwo.Rep
