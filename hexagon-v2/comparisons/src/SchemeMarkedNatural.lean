import SchemeMarkedDerivations
import SchemeMarkedCharts
import PhaseTwo.ChartDual

/-!
# Functoriality of the point derivation and dual-number descriptions

On a local ring at a rational point every K-algebra map to K[X]/(X²)
already has the required reduction. Such maps correspond to the affine
tangent space, compatibly with the actual map on stalks.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.AffineGroup.OrbitRank CharTwo.Symbol.Jets
open PhaseTwo.Manuscript.Local PhaseTwo.Chart PhaseTwo.Multiplicity
open IsLocalRing

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

section Functorial

variable (f : R →ₐ[K] S) (y : S →ₐ[K] K)

theorem tangentOnStalk_natural (v : tangentSpace y) (b : Stalk (y.comp f)) :
    (tangentOnStalk (y.comp f) (differential f y v)).val b =
      (tangentOnStalk y v).val (Germ.germMap f (q := y) rfl b) := by
  let g := Germ.germMap f (q := y) rfl
  have hg : (Germ.eval y).comp g = Germ.eval (y.comp f) := Formal.local_point rfl
  have e : tangentOnStalk (y.comp f) (differential f y v) =
      Germ.preTangent g hg (tangentOnStalk y v) := by
    apply tangentOnStalk_ext
    intro a
    change _ = (tangentOnStalk y v).val (Germ.germMap f (q := y) rfl (Germ.η _ a))
    rw [Germ.germMap_base, tangentOnStalk_base, tangentOnStalk_base, differential_apply]
  exact LinearMap.congr_fun (congrArg Subtype.val e) b

theorem stalkMap_local : IsLocalHom (Germ.germMap f (q := y) rfl).toRingHom :=
  point_local (Formal.local_point rfl)

theorem stalkResidue_map (r : K) :
    letI := stalkMap_local f y
    ResidueField.map (Germ.germMap f (q := y) rfl).toRingHom (residueIso (y.comp f) r) =
      residueIso y r := by
  let g := Germ.germMap f (q := y) rfl
  let := stalkMap_local f y
  change ResidueField.map g.toRingHom
    (IsLocalRing.residue _ (algebraMap K (Stalk (y.comp f)) r)) =
      IsLocalRing.residue _ (algebraMap K (Stalk y) r)
  rw [ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue _) (g.commutes r)

theorem pointDeriv_natural (v : tangentSpace y) (b : Stalk (y.comp f)) :
    letI := stalkMap_local f y
    ResidueField.map (Germ.germMap f (q := y) rfl).toRingHom
      (pointDeriv (y.comp f) (differential f y v) b) =
        pointDeriv y v (Germ.germMap f (q := y) rfl b) := by
  let := stalkMap_local f y
  change ResidueField.map (Germ.germMap f (q := y) rfl).toRingHom
    (residueIso (y.comp f) ((tangentOnStalk (y.comp f) (differential f y v)).val b)) =
      residueIso y ((tangentOnStalk y v).val (Germ.germMap f (q := y) rfl b))
  rw [stalkResidue_map, tangentOnStalk_natural]

end Functorial

variable (x : R →ₐ[K] K)

theorem stalk_character (l : Stalk x →ₐ[K] K) : l = Germ.eval x := by
  have hl : RingHom.ker l = maximalIdeal (Stalk x) :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (point_surj l))
  apply AlgHom.ext
  intro b
  have hb : b - algebraMap K (Stalk x) (Germ.eval x b) ∈ RingHom.ker l := by
    rw [hl, ← eval_ker, RingHom.mem_ker, map_sub, (Germ.eval x).commutes,
      Algebra.algebraMap_self_apply, sub_self]
  rwa [RingHom.mem_ker, map_sub, l.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hb

theorem dual_local (u : Stalk x →ₐ[K] Trunc K 2) :
    (res K).comp u = Germ.eval x ∧ IsLocalHom u.toRingHom := by
  have h := stalk_character x ((res K).comp u)
  refine ⟨h, ⟨?_⟩⟩
  intro a ha
  apply Germ.unit
  rw [← h]
  exact (ha.map (res K)).ne_zero

/-- No auxiliary marking, localness, or tangent condition on the right. -/
def dualNumbers : tangentSpace x ≃ (Stalk x →ₐ[K] Trunc K 2) :=
  Equiv.ofBijective (fun v => germ (tangentOnStalk x v)) (by
    constructor
    · intro v w h
      apply (tangentOnStalk x).injective
      apply Subtype.ext
      apply LinearMap.ext
      intro a
      exact (germ_vel _ a).symm.trans ((congrArg (vel K) (DFunLike.congr_fun h a)).trans
        (germ_vel _ a))
    · intro u
      obtain ⟨w, hw⟩ := tangent_of_germ (dual_local x u).1
      exact ⟨(tangentOnStalk x).symm w, (congrArg germ ((tangentOnStalk x).apply_symm_apply w)).trans hw⟩)

theorem dualNumbers_base (v : tangentSpace x) (a : R) :
    dualNumbers x v (Germ.η x a) = term (x a) (v.val a) := by
  change term (Germ.eval x (Germ.η x a)) ((tangentOnStalk x v).val (Germ.η x a)) = _
  rw [Germ.eval_η, tangentOnStalk_base]

theorem dualNumbers_deriv (v : tangentSpace x) (b : Stalk x) :
    residueIso x (vel K (dualNumbers x v b)) = pointDeriv x v b :=
  congrArg (residueIso x) (germ_vel (tangentOnStalk x v) b)

theorem dualNumbers_natural (f : R →ₐ[K] S) (y : S →ₐ[K] K) (v : tangentSpace y) :
    dualNumbers (y.comp f) (differential f y v) =
      (dualNumbers y v).comp (Germ.germMap f (q := y) rfl) := by
  apply Formal.local_ext
  apply AlgHom.ext
  intro a
  change dualNumbers (y.comp f) (differential f y v) (Germ.η _ a) =
    dualNumbers y v (Germ.germMap f (q := y) rfl (Germ.η _ a))
  rw [Germ.germMap_base, dualNumbers_base, dualNumbers_base, differential_apply, AlgHom.comp_apply]

end
end SchemeMarked

#print axioms SchemeMarked.tangentOnStalk_natural
#print axioms SchemeMarked.stalkResidue_map
#print axioms SchemeMarked.pointDeriv_natural
#print axioms SchemeMarked.dual_local
#print axioms SchemeMarked.dualNumbers
#print axioms SchemeMarked.dualNumbers_base
#print axioms SchemeMarked.dualNumbers_deriv
#print axioms SchemeMarked.dualNumbers_natural
