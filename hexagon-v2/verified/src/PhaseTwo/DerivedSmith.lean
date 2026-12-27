import PhaseTwo.ACTorus
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Factoring a character on a lattice through a full-rank map

Smith coordinates reduce the extension to extracting one root per
basis vector. This is only a calculation on geometric points.
-/
namespace PhaseTwo.Derived
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {p : d.RootGroups}

open Module

omit [CharP K 2] in
theorem divisible {n : ℤ} (hn : n ≠ 0) (x : Additive Kˣ) :
    ∃ y : Additive Kˣ, n • y = x := by
  rcases lt_or_gt_of_ne hn with hl|hl
  · obtain ⟨y,hy⟩ := unit_power (-n) (by omega) x.toMul
    refine ⟨Additive.ofMul y⁻¹,?_⟩
    apply Additive.toMul.injective
    rw [toMul_zsmul]
    change y⁻¹ ^ n = x.toMul
    rw [inv_zpow,← zpow_neg,hy]
  obtain ⟨y,hy⟩ := unit_power n hl x.toMul
  exact ⟨Additive.ofMul y,Additive.toMul.injective ((toMul_zsmul _ _).trans hy)⟩

omit [CharP K 2] in
theorem extend_character {I : Type} [Fintype I] {M : Type} [AddCommGroup M]
    (π : M →ₗ[ℤ] (I → ℤ)) {n : ℤ} (hn : n ≠ 0)
    (hπ : ∀ x, n • x ∈ π.range) (χ : M →ₗ[ℤ] Additive Kˣ) (h : π.ker ≤ χ.ker) :
    ∃ ψ : (I → ℤ) →ₗ[ℤ] Additive Kˣ, ∀ x, ψ (π x) = χ x := by
  classical
  let f := (n • (LinearMap.id : (I → ℤ) →ₗ[ℤ] (I → ℤ))).codRestrict π.range hπ
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro z hz
    have he : n • z = 0 := congrArg Subtype.val hz
    exact (smul_eq_zero.mp he).resolve_left hn
  have hr : finrank ℤ π.range = finrank ℤ (I → ℤ) :=
    le_antisymm π.range.finrank_le (LinearMap.finrank_le_finrank_of_injective hi)
  let e := π.quotKerEquivRange
  let ψ₀ := (π.ker.liftQ χ h).comp e.symm.toLinearMap
  have hψ₀ (x : M) : ψ₀ (π.rangeRestrict x) = χ x := by
    change π.ker.liftQ χ h (e.symm (e (Submodule.Quotient.mk x))) = _
    rw [LinearEquiv.symm_apply_apply,Submodule.liftQ_apply]
  obtain ⟨B,a,D,hD⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (Pi.basisFun ℤ I) hr
  have ha (i : I) : a i ≠ 0 := by
    intro he
    apply D.ne_zero i
    apply Subtype.ext
    rw [hD,he,zero_smul]
    rfl
  choose y hy using fun i => divisible (ha i) (ψ₀ (D i))
  let ψ := B.constr ℤ y
  have hψ : ψ.comp π.range.subtype = ψ₀ := by
    apply D.ext
    intro i
    change ψ (D i).val = ψ₀ (D i)
    rw [hD,map_smul,Basis.constr_basis,hy]
  exact ⟨ψ,fun x => (DFunLike.congr_fun hψ (π.rangeRestrict x)).trans (hψ₀ x)⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem monomial_eval {r : ℕ} (t : TorusPoints K r) (a : CharTwo.Lattice r) :
    (monomials t a).toMul = character a t := by
  change (∑ i, a i • Additive.ofMul (t i)).toMul = _
  rw [toMul_sum]
  exact Finset.prod_congr rfl fun i _ => toMul_zsmul _ _

omit [CharP K 2] [IsAlgClosed K] in
theorem monomial_repr {I : Type} [Fintype I] (ψ : (I → ℤ) →ₗ[ℤ] Additive Kˣ) :
    ∃ z : I → Kˣ, monomials z = ψ := by
  classical
  refine ⟨fun i => (ψ (Pi.single i 1)).toMul,LinearMap.ext fun x => ?_⟩
  exact (free_basis ψ.toAddMonoidHom x).symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem solve_torus (hs : d.RootSupport) (t : TorusPoints K F.rank)
    (ht : ∀ a, restriction d a = 0 → character a t = 1) :
    ∃ z : Node d → Kˣ, corootProduct d K z = t := by
  have hk : (restriction d).ker ≤ (monomials t).ker := by
    intro a ha
    apply Additive.toMul.injective
    exact (monomial_eval t a).trans (ht a ha)
  obtain ⟨ψ,hψ⟩ := extend_character _ (det_ne_zero hs) det_smul_mem (monomials t) hk
  obtain ⟨z,rfl⟩ := monomial_repr ψ
  refine ⟨z,?_⟩
  funext j
  rw [corootProduct_eval,hψ,monomial_eval]
  exact character_unit t j

end
end PhaseTwo.Derived
