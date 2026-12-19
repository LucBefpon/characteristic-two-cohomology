import CharTwo.SymbolWeightPath

/-!
# Adjoint support from the torus-fixed flag orbit

If a nonzero tangent weight moves the flag along its integrated path,
the highest coefficient defines a second torus-fixed line. The path
fixes that second line. Conjugating its tangent back to the first
Borel, reflecting, and returning gives a vector of the opposite
weight. The norm comparison places this latter vector in the Borel.
-/
namespace CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
open Point CharTwo.Lattice Symbol Polynomial Path Path.Scaled
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {π : Action K (G.Point K) V} {i a : F.P}
    {x : V} {v : G.lie} (H : d.ExtremeOrbit π i x) (red : G.Reductive)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem conjugate_path (g : G.Point K) (P : G.Point K[X]) (t : K) :
    specializeAt t ((conjugate g).point P) = g⁻¹ * specializeAt t P * g := by
  rw [conjugate_point]
  change Point.extend (Arc.atScalar K t) _ = _
  rw [map_mul,map_mul,map_inv,extend_base]
  rfl

include H red

theorem nonnegative_root (ha : a ≠ 0) (hv : v ≠ 0) (hw : F.T.Weight a v)
    (hp : 0 ≤ F.normalPair i a) : a ∈ d.roots := by
  let p := d.weightPath red ha hw
  exact (d.positive _).mpr ⟨ha,v,p.inside (H.stabilizer p.path
    p.scaled.center (H.fixed_path p.scaled ha hp)),hv,hw⟩

theorem support : d.RootSupport := by
  intro a ha v hv hw
  let p := d.weightPath red ha hw
  obtain ⟨m,ht⟩ := p.scaled.exists_top H.split H.regular ha H.weight H.nonzero
  rcases m.eq_zero_or_pos with rfl|hm
  · exact .inl ((d.positive _).mpr ⟨ha,v,p.inside (H.stabilizer p.path
      p.scaled.center (ht.constant _ H.regular p.scaled ha H.weight)),hv,hw⟩)
  obtain ⟨g,w,c,hg,hg',he⟩ := H.fixed _ _ (H.split.weight_proj _ _) ht.nonzero
    (ht.limit _ H.regular p.scaled ha H.weight)
  change component H.split i a p.path x m = c • π g x at he
  have hn : c ≠ 0 := fun h => ht.nonzero (by rw [he,h,zero_smul])
  have hv' : localAd g⁻¹ v ∈ subgroupLie F.plus := by
    apply p.conjugated
    simp only [← conjugate_path]
    apply H.stabilizer _ (by rw [conjugate_path,p.scaled.center,mul_one,inv_mul_cancel])
    intro t
    rw [conjugate_path]
    have hh := H.top_fixed p.scaled ha ht hm t
    rw [he,map_smul] at hh
    have hy := smul_right_injective V hn hh
    change π (specializeAt t p.path) (π g x) = π g x at hy
    rw [mul_assoc,map_mul,mul_apply_eq_comp,map_mul,mul_apply_eq_comp,hy,
      ← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  have hn' := (localAdEquiv g⁻¹).map_ne_zero_iff.mpr hv
  have hpos : w.symm a ∈ d.roots :=
    (d.positive _).mpr ⟨w.symm.map_ne_zero_iff.mpr ha,_,hv',hn',hg'.adjoint hw⟩
  obtain ⟨n,hr⟩ := d.reflection_normalizes _ hpos
  have hneg := hg.adjoint (Implements.adjoint hr (hg'.adjoint hw))
  change F.T.Weight (w (d.rootReflection _ (w.symm a))) _ at hneg
  rw [d.reflection_neg _ hpos,map_neg,LinearEquiv.apply_symm_apply] at hneg
  have hu := (localAdEquiv g).map_ne_zero_iff.mpr
    ((localAdEquiv n).map_ne_zero_iff.mpr hn')
  refine .inr (H.nonnegative_root red (neg_ne_zero.mpr ha) hu hneg ?_)
  have hs := (F.ray_sign ha hm (H.top_norm p.scaled ha ht)).1
  rw [F.normalPair_symm,F.normalPair_neg,F.normalPair_symm a]
  omega

theorem positive_pair (ha : a ∈ d.roots) : 0 < F.normalPair i a := by
  obtain ⟨v,hv,hw⟩ := d.signedRoot_exists ⟨_,negative_signed ha⟩
  by_contra! he
  apply (H.support red).signed.asymmetric ha
  apply H.nonnegative_root red (neg_ne_zero.mpr ((d.positive _).mp ha).1) hv hw
  rw [F.normalPair_symm,F.normalPair_neg,F.normalPair_symm a]
  omega

end
end CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
