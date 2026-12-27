import CharTwo.LocalShortOdd

/-!
# Lifting three-term string centers to the upper weight

The raising map below is linear. It vanishes off the middle terms
of three-term strings and inverts the lowering map from their tops.
It is defined using extensions of coordinate functionals on weight
lines, with no normalization of the Chevalley constants.
-/

namespace CharTwo.AffineGroup.Flag.Data.DominantRoot
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b : F.P} {v : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces)

include g h in
theorem center_arrow (hc : d.StringCenter a b) :
    p.lowerMap a (p.root _ hc.top).plus.vector ≠ 0 :=
  g.high_arrow h hc.top (fun e => hc.ne (add_eq_left.mp e)) (hc.degree g.root).ge

def normalizer (hc : d.StringCenter a b) : Module.Dual K G.lie :=
  (Module.Projective.exists_dual_eq_one K (g.center_arrow h hc)).choose

include g h in
theorem normalize (hc : d.StringCenter a b) :
    g.normalizer h hc (p.lowerMap a (p.root _ hc.top).plus.vector) = 1 :=
  (Module.Projective.exists_dual_eq_one K (g.center_arrow h hc)).choose_spec

def upPart (b : F.P) : G.lie →ₗ[K] G.lie := by
  classical
  exact if hc : d.StringCenter a b then
    (g.normalizer h hc).smulRight (p.root _ hc.top).plus.vector else 0

def up : G.lie →ₗ[K] G.lie :=
  ∑ i : ↥d.signedRoots, (g.upPart h i.val).comp (d.weightProj i.val)

include g h

theorem up_at (hc : d.StringCenter a b) (hv : F.T.Weight b v) :
    g.up h v = g.normalizer h hc v • (p.root _ hc.top).plus.vector := by
  classical
  let i : ↥d.signedRoots := ⟨b,hc.signed g⟩
  rw [up,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · change g.upPart h b (d.weightProj b v) = _
    rw [d.weightProj_same hv,upPart,dite_eq_left hc]
    rfl
  intro j _ hj
  rw [LinearMap.comp_apply,d.weightProj_other (fun e => hj (Subtype.ext e)) hv,map_zero]

theorem up_zero (hc : ¬ d.StringCenter a b) (hv : F.T.Weight b v) : g.up h v = 0 := by
  classical
  rw [up,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : i.val = b
  · rw [LinearMap.comp_apply,he,upPart,dite_eq_right hc,LinearMap.zero_apply]
  rw [LinearMap.comp_apply,d.weightProj_other he hv,map_zero]

theorem up_weight (hc : d.StringCenter a b) (hv : F.T.Weight b v) :
    F.T.Weight (a+b) (g.up h v) := by
  intro t
  rw [g.up_at h hc hv,map_smul,(p.root _ hc.top).plus.vector_weight,smul_comm]

theorem up_lower (hc : d.StringCenter a b) (hv : F.T.Weight (a+b) v) :
    g.up h (p.lowerMap a v) = v := by
  obtain ⟨c,rfl⟩ := h.plus _ hc.top _ hv
  have hw := p.lower_weight g.root (p.root _ hc.top).plus.vector_weight
  rw [add_sub_cancel_left] at hw
  rw [map_smul,map_smul,g.up_at h hc hw,g.normalize h hc,one_smul]

theorem lower_up (hc : d.StringCenter a b) (hv : F.T.Weight b v) :
    p.lowerMap a (g.up h v) = v := by
  have hw := p.lower_weight g.root (p.root _ hc.top).plus.vector_weight
  rw [add_sub_cancel_left] at hw
  obtain ⟨c,rfl⟩ := h.multiple hc.ne hw (g.center_arrow h hc) hv
  rw [map_smul,g.up_lower h hc (p.root _ hc.top).plus.vector_weight,map_smul]

end
end CharTwo.AffineGroup.Flag.Data.DominantRoot
