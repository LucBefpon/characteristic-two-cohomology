import PhaseTwo.ResidualProductDirect

/-!
# The candidate product of the invariant spectra
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge
open MvPolynomial
variable {C D ι : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

namespace OpenProduct

theorem divisor_ne (ι : Type) (p q : ℕ) (C : Type) [CommRing C] [Nontrivial C] :
    productDivisor ι p q C ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (0 : ι ⊕ Fin p ⊕ Fin q → C)) h
  simp [productDivisor] at he

theorem domain (ι : Type) (p q : ℕ) (C : Type) [CommRing C] [IsDomain C] :
    IsDomain (OpenProduct ι p q C) := by
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (productDivisor ι p q C))
  rintro _ ⟨n,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (divisor_ne ι p q C))

theorem embed_inj [IsDomain C] : Function.Injective (embed K ι p q C) := by
  apply IsLocalization.injective (M := Submonoid.powers (productDivisor ι p q C))
  rintro _ ⟨n,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (divisor_ne ι p q C))

theorem inj_of_embed {φ : OpenProduct ι p q C →ₐ[K] R}
    (h : Function.Injective (φ.comp (embed K ι p q C))) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨y,⟨_,⟨n,rfl⟩⟩⟩,he⟩ := IsLocalization.surj
    (Submonoid.powers (productDivisor ι p q C)) x
  change x * embed K ι p q C (productDivisor ι p q C ^ n) = embed K ι p q C y at he
  have hy : y = 0 := by
    apply h
    rw [map_zero,AlgHom.comp_apply,← he,map_mul,hx,zero_mul]
  rw [hy,map_zero,map_pow] at he
  exact ((loc_unit K (productDivisor ι p q C)).pow n).mul_right_cancel
    (he.trans (zero_mul _).symm)

section

variable (ι : Type) (p q : ℕ) (e : D →ₐ[K] C)

/-- Square the outer coordinates and the interchange torus, while leaving
the other torus unchanged. The map on coefficient rings is arbitrary. -/
def invariantMap : OpenProduct ι p q D →ₐ[K] OpenProduct ι p q C :=
  specialize ((base K ι p q C).comp e) ((outer K ι p q C)^2)
    ((ta K ι p q C)^2) (tb K ι p q C)

theorem invariantMap_base :
    (invariantMap ι p q e).comp (base K ι p q D) = (base K ι p q C).comp e :=
  specialize_base _ _ _ _

theorem invariantMap_outer (i : ι) :
    invariantMap ι p q e (outer K ι p q D i) = (outer K ι p q C i)^2 :=
  specialize_outer _ _ _ _ i

theorem invariantMap_ta (i : Fin p) :
    Units.map (invariantMap ι p q e).toRingHom.toMonoidHom (ta K ι p q D i) =
      (ta K ι p q C i)^2 :=
  congrFun (specialize_ta _ _ _ _) i

theorem invariantMap_tb (i : Fin q) :
    Units.map (invariantMap ι p q e).toRingHom.toMonoidHom (tb K ι p q D i) =
      tb K ι p q C i :=
  congrFun (specialize_tb _ _ _ _) i

variable {e}

theorem invariantMap_squares [CharP K 2] (hs : Local.Squares e.toRingHom) :
    Local.Squares (invariantMap ι p q e).toRingHom := by
  let L := (invariantMap ι p q e).range
  have h : ∀ x, x ∈ squarePreimage L := by
    refine generated _ ?_ ?_ ?_ ?_
    · intro y
      obtain ⟨z,hz⟩ := hs y
      change e z = y^2 at hz
      refine ⟨base K ι p q D z,?_⟩
      change ((invariantMap ι p q e).comp (base K ι p q D)) z = _
      rw [invariantMap_base,AlgHom.comp_apply,hz,map_pow]
    · exact fun i => ⟨outer K ι p q D i,invariantMap_outer ι p q e i⟩
    · intro i
      have hu := invariantMap_ta ι p q e i
      exact ⟨⟨(ta K ι p q D i).val,(congrArg Units.val hu).trans (Units.val_pow_eq_pow_val _ _)⟩,
        ⟨(ta K ι p q D i)⁻¹.val,(congrArg Units.val (by rw [map_inv,hu,inv_pow] :
          Units.map (invariantMap ι p q e).toRingHom.toMonoidHom (ta K ι p q D i)⁻¹ =
            (ta K ι p q C i)⁻¹^2)).trans (Units.val_pow_eq_pow_val _ _)⟩⟩
    intro i
    have hu := invariantMap_tb ι p q e i
    exact ⟨L.pow_mem ⟨(tb K ι p q D i).val,congrArg Units.val hu⟩ 2,
      L.pow_mem ⟨(tb K ι p q D i)⁻¹.val,congrArg Units.val (by rw [map_inv,hu] :
        Units.map (invariantMap ι p q e).toRingHom.toMonoidHom (tb K ι p q D i)⁻¹ =
          (tb K ι p q C i)⁻¹)⟩ 2⟩
  exact h

end
end OpenProduct

end
end PhaseTwo.Residual

