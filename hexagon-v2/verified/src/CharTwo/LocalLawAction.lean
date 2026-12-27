import CharTwo.LocalLaw

/-!
# Scaled morphisms on cohomology and on points

A nonzero scaling factor changes the differential by a unit. The
pullback of a boundary is still a boundary. For invertible linear
maps this gives an isomorphism of the actual cohomology algebras,
including the grading and evaluation.
-/

namespace CharTwo.Local.Law.Scaled
noncomputable section
open MvPolynomial
set_option autoImplicit false

variable {K W U I J : Type} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {P : Law K W I} {S : Law K U J} {c : K}
    {u : W →ₗ[K] U} (h : P.Scaled S u c) (hc : c ≠ 0) [Fintype I]

include h hc in
theorem cycle (z : S.D.cycles) : P.pull S u z.val ∈ P.D.cycles := by
  have hz := h.chain z.val
  rw [S.D.d_cycle, map_zero] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left hc

def onCycles : S.D.cycles →ₐ[K] P.D.cycles :=
  ((P.pull S u).comp S.D.cycles.val).codRestrict _ (h.cycle hc)

theorem onCycles_val (z : S.D.cycles) : (h.onCycles hc z).val = P.pull S u z.val := rfl

def cohom : S.D.H →ₐ[K] P.D.H :=
  Ideal.Quotient.liftₐ _ (P.D.cls.comp (h.onCycles hc)) <| by
    rintro z ⟨p,hp⟩
    apply P.D.cls_eq_zero_iff.mpr
    exact ⟨c • P.pull S u p, (map_smul P.D.d.toLinearMap c _).trans
      ((h.chain p).symm.trans (congrArg (P.pull S u) hp))⟩

theorem cohom_cls (z : S.D.cycles) :
    h.cohom hc (S.D.cls z) = P.D.cls (h.onCycles hc z) := rfl

theorem cohom_piece {n : ℕ} {a : S.D.H} (ha : a ∈ S.D.piece (homogeneousSubmodule J K n)) :
    h.cohom hc a ∈ P.D.piece (homogeneousSubmodule I K n) := by
  obtain ⟨z,hz,rfl⟩ := S.D.mem_piece.mp ha
  exact P.D.mem_piece.mpr ⟨h.onCycles hc z, (mem_homogeneousSubmodule _ _).mpr
    (P.pull_hom S u ((mem_homogeneousSubmodule _ _).mp hz)), rfl⟩

omit [Fintype I] in
include h in
theorem zero (x : W) (hx : P.sq x = 0) : S.sq (u x) = 0 := by
  rw [h x, hx, map_zero, smul_zero]

theorem point (x : W) (hx : P.sq x = 0) (a : S.D.H) :
    P.point x hx (h.cohom hc a) = S.point (u x) (h.zero x hx) a := by
  obtain ⟨z,rfl⟩ := S.D.cls_surjective a
  rw [cohom_cls, point_cls, point_cls, onCycles_val, pull_eval]

variable [Fintype J] {e : W ≃ₗ[K] U} (he : P.Scaled S e.toLinearMap c)

omit [Fintype I] [Fintype J] in
include he hc in
theorem inverse : S.Scaled P e.symm.toLinearMap c⁻¹ := by
  intro w
  apply e.injective
  have h := he (e.symm w)
  rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  rw [map_smul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, h, inv_smul_smul₀ hc]

theorem inv_cohom {v : U →ₗ[K] W} {b : K} (g : S.Scaled P v b) (hb : b ≠ 0)
    (hi : v.comp u = LinearMap.id) :
    (h.cohom hc).comp (g.cohom hb) = AlgHom.id K P.D.H := by
  apply AlgHom.ext
  intro a
  obtain ⟨z,rfl⟩ := P.D.cls_surjective a
  rw [AlgHom.comp_apply, cohom_cls, cohom_cls, AlgHom.id_apply]
  apply congrArg P.D.cls
  apply Subtype.ext
  rw [onCycles_val, onCycles_val, ← AlgHom.comp_apply, P.pull_comp, hi, pull_id, AlgHom.id_apply]

def equiv : S.D.H ≃ₐ[K] P.D.H :=
  AlgEquiv.ofAlgHom (he.cohom hc) ((he.inverse hc).cohom (inv_ne_zero hc))
    (he.inv_cohom hc (he.inverse hc) (inv_ne_zero hc)
      (LinearMap.ext (fun w => e.symm_apply_apply w)))
    ((he.inverse hc).inv_cohom (inv_ne_zero hc) he hc
      (LinearMap.ext (fun w => e.apply_symm_apply w)))

theorem equiv_apply (x : S.D.H) : he.equiv hc x = he.cohom hc x := rfl

theorem equiv_piece (n : ℕ) (x : S.D.H) :
    he.equiv hc x ∈ P.D.piece (homogeneousSubmodule I K n) ↔
      x ∈ S.D.piece (homogeneousSubmodule J K n) := by
  refine ⟨fun h => ?_,he.cohom_piece hc⟩
  have hv := (he.inverse hc).cohom_piece (inv_ne_zero hc) h
  exact (he.equiv hc).symm_apply_apply x ▸
    (show (he.equiv hc).symm (he.equiv hc x) ∈ S.D.piece (homogeneousSubmodule J K n) from hv)

end
end CharTwo.Local.Law.Scaled
