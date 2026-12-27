import RealizationDirections

/-! # A solvable group cannot have a perfect triple in its matrix tangent

Differentiate the commutator in two stages. Neither subgroup needs to
be closed, so this applies to the abstract derived series of points.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}

theorem derived_first {P : Subgroup (H.Point L)} {g : H.Point L} (hg : g ∈ P)
    {v : H.lie} (hv : v ∈ subgroupLie P) : localAd g v - v ∈ subgroupLie ⁅P,P⁆ := by
  intro a ha
  let φ := conjugate g⁻¹
  let i := AlgHom.id L B
  let e := (Algebra.ofId L B).comp H.ε
  have he (t : B ⊗[L] B) : v.val.lin (productMap φ.pull H.σ t) =
      v.val.lin (φ.pull (productMap i e t)) - v.val.lin (productMap e i t) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add,ht,hu];abel
    | tmul b c =>
      change v.val.lin (φ.pull b * H.σ c) = v.val.lin (φ.pull (b * algebraMap L B (H.ε c))) -
        v.val.lin (algebraMap L B (H.ε b) * c)
      rw [map_mul φ.pull,φ.pull.commutes,v.property,v.property,v.property,
        H.counit_inv,Hom.counit,inverse_tangent,primitive_scalar,primitive_scalar,
        H.ε.commutes,H.ε.commutes,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply]
      ring
  have hp := he (H.Δ a)
  unfold i e at hp
  rw [H.counit_right,H.counit_left] at hp
  change v.val.lin (φ.pull a) - v.val.lin a = 0
  rw [← hp]
  apply hv
  intro x hx
  have hh (t : B ⊗[L] B) : x.eval (productMap φ.pull H.σ t) =
      productMap (φ.point x).eval x⁻¹.eval t := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add,map_add,map_add,ht,hu]
    | tmul b c => rw [productMap_apply_tmul,map_mul,productMap_apply_tmul,Hom.point_eval,Point.inv_eval]
  rw [hh,← Point.mul_eval,show φ.point x = g*x*g⁻¹ by rw [show φ = _ from rfl,conjugate_at,inv_inv]]
  exact ha _ (Subgroup.commutator_mem_commutator hg hx)

theorem lie_trivial {v : H.lie} (hv : v ∈ subgroupLie (⊥ : Subgroup (H.Point L))) : v = 0 := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  have h := hv (a-algebraMap L B (H.ε a)) (by
    intro g hg
    rw [Subgroup.mem_bot.mp hg,Point.one_eval,Algebra.algebraMap_self_apply,map_sub,H.ε.commutes,
      Algebra.algebraMap_self_apply,sub_self])
  rw [map_sub,primitive_scalar,sub_zero] at h
  exact h

namespace MatrixHull
variable {M : Type} [AddCommGroup M] [Module L M] [Module.Finite L M]
  {U : Subgroup (Module.End L M)ˣ} {P : Subgroup ((group U).Point L)}
  {X Y Z : Module.End L M}

theorem derived_br (hx : X ∈ directions P) (hy : Y ∈ directions P) :
    br X Y ∈ directions ⁅P,P⁆ := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨a,ha,hb⟩ := conjugateCoefficient U (tangent U y) f
  apply hf
  rw [← hb]
  have he := hx (a-algebraMap L (Coord U) (f (tangent U y))) (by
    intro g hg
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,ha,← MatrixHull.tangent_ad,
      ← map_sub,← map_sub]
    have h : f (tangent U (localAd g y-y)) ∈ Submodule.map f (directions ⁅P,P⁆) :=
      ⟨_,⟨_,derived_first hg hy,rfl⟩,rfl⟩
    rwa [hk,Submodule.mem_bot] at h)
  rwa [map_sub,primitive_scalar,sub_zero] at he

omit [Module.Finite L M] in
theorem undo_scale {V : Submodule L (Module.End L M)} {c : L}
    (hc : c ≠ 0) (h : c • X ∈ V) : X ∈ V := by
  simpa only [inv_smul_smul₀ hc] using V.smul_mem c⁻¹ h

theorem perfect_obstruction (hs : Group.IsSolvable P)
    (hx : X ∈ directions P) (hy : Y ∈ directions P) (hz : br X Y = Z)
    {c e : L} (hc : c ≠ 0) (he : e ≠ 0) (ha : br Z X = c • X) (hb : br Z Y = e • Y) :
    Z = 0 := by
  have h (n : ℕ) : let J := (Subgroup.derivedSeries P n).map P.subtype
      X ∈ directions J ∧ Y ∈ directions J ∧ Z ∈ directions J := by
    induction n with
    | zero =>
      rw [Subgroup.derivedSeries_zero,Subgroup.map_top,Subgroup.range_subtype]
      exact ⟨hx,hy,hz ▸ directions_br hx hy⟩
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator]
      obtain ⟨hX,hY,hZ⟩ := ih
      exact ⟨undo_scale hc (ha ▸ derived_br hZ hX),undo_scale he (hb ▸ derived_br hZ hY),
        hz ▸ derived_br hX hY⟩
  obtain ⟨n,hn⟩ := (Group.isSolvable_def P).mp hs
  have hh := (h n).2.2
  rw [hn,Subgroup.map_bot] at hh
  obtain ⟨v,hv,rfl⟩ := hh
  rw [lie_trivial hv,map_zero]

#print axioms derived_first
#print axioms derived_br
#print axioms perfect_obstruction
end MatrixHull
end PhaseTwo.Manuscript.Forms.Construction
