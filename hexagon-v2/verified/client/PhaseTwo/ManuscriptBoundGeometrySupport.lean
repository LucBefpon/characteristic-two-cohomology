import PhaseTwo.ManuscriptBoundRootExtreme
import PhaseTwo.ManuscriptPicardNormal

/-! # Corollary 10.3, the adjoint weights without a root-support assumption -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

namespace BeforeReduction

open Point Polynomial Path Path.Scaled CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
open scoped Pointwise

variable [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V]
  {π : Action K (G.Point K) V} {a i j : F.P} {x y : V} {v w : G.lie}
  {P Q : G.Point K[X]} (E : d.ExtremeOrbit π i x) (sm : G.Smooth) (sep : G.separating)

/-- The formal lifting argument only needs a nonzero weight to give
a polynomial path. No choice of a root subgroup is used. -/
def weight_path (d : F.Data) (sm : G.Smooth) (sep : G.separating)
    (ha : a ≠ 0) (hw : F.T.Weight a v) : F.WeightPath a v := by
  let h := PhaseTwo.Manuscript.Forms.formal d sm sep hw
  exact ⟨h.choose.path d ha,h.choose.scaled d ha,fun b => by rw [h.choose.coeff,h.choose_spec]⟩

include E sm sep

/- Apply the extreme weight argument of SymbolOrbitSupport to the
polynomial paths just constructed. -/
theorem nonnegative_root (ha : a ≠ 0) (hv : v ≠ 0) (hw : F.T.Weight a v)
    (hp : 0 ≤ F.normalPair i a) : a ∈ d.roots := by
  let p := weight_path d sm sep ha hw
  exact (d.positive _).mpr ⟨ha,v,p.inside (E.stabilizer p.path
    p.scaled.center (E.fixed_path p.scaled ha hp)),hv,hw⟩

theorem support : d.RootSupport := by
  intro a ha v hv hw
  let p := weight_path d sm sep ha hw
  obtain ⟨m,ht⟩ := p.scaled.exists_top E.split E.regular ha E.weight E.nonzero
  rcases m.eq_zero_or_pos with rfl|hm
  · exact .inl ((d.positive _).mpr ⟨ha,v,p.inside (E.stabilizer p.path
      p.scaled.center (ht.constant _ E.regular p.scaled ha E.weight)),hv,hw⟩)
  obtain ⟨g,w,c,hg,hg',he⟩ := E.fixed _ _ (E.split.weight_proj _ _) ht.nonzero
    (ht.limit _ E.regular p.scaled ha E.weight)
  change Path.Scaled.component E.split i a p.path x m = c • π g x at he
  have hn : c ≠ 0 := fun h => ht.nonzero (by rw [he,h,zero_smul])
  have hv' : localAd g⁻¹ v ∈ subgroupLie F.plus := by
    apply p.conjugated
    simp only [← conjugate_path]
    apply E.stabilizer _ (by rw [conjugate_path,p.scaled.center,mul_one,inv_mul_cancel])
    intro t
    rw [conjugate_path]
    have hh := E.top_fixed p.scaled ha ht hm t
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
  refine .inr (nonnegative_root E sm sep (neg_ne_zero.mpr ha) hu hneg ?_)
  have hs := (F.ray_sign ha hm (E.top_norm p.scaled ha ht)).1
  rw [F.normalPair_symm,F.normalPair_neg,F.normalPair_symm a]
  omega

theorem positive_pair (ha : a ∈ d.roots) : 0 < F.normalPair i a := by
  obtain ⟨v,hv,hw⟩ := d.signedRoot_exists ⟨_,negative_signed ha⟩
  by_contra! he
  apply (support E sm sep).signed.asymmetric ha
  apply nonnegative_root E sm sep (neg_ne_zero.mpr ((d.positive _).mp ha).1) hv hw
  rw [F.normalPair_symm,F.normalPair_neg,F.normalPair_symm a]
  omega

end BeforeReduction

end
end PhaseTwo.ManuscriptBound
