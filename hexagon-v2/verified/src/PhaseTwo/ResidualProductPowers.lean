import PhaseTwo.ResidualProductInvariant

/-!
# Injectivity of the polynomial substitutions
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

def variablePower (e : D →ₐ[K] C) (n : ι → ℕ) :
    MvPolynomial ι D →ₐ[K] MvPolynomial ι C :=
  poly ((constants K ι C).comp e) (fun i => (X i)^n i)

def firstPower : ι ⊕ Fin p ⊕ Fin q → ℕ :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 2) (fun _ => 1))

def secondPower : ι ⊕ Fin p ⊕ Fin q → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 2))

theorem power_product (i : ι ⊕ Fin p ⊕ Fin q) : firstPower i * secondPower i = 2 := by
  rcases i with i | (i|i) <;> rfl

variable [CharP K 2]

theorem variablePower_inj [IsDomain C] {e : D →ₐ[K] C} (he : Function.Injective e)
    {n m : ι → ℕ} (hn : ∀ i, m i * n i = 2) : Function.Injective (variablePower e n) := by
  let : CharP C 2 := charP_of_injective_algebraMap (algebraMap K C).injective 2
  let ψ : MvPolynomial ι C →+* MvPolynomial ι C :=
    eval₂Hom (MvPolynomial.C.comp (frobenius C 2)) (fun i => X i ^ m i)
  have h (u : MvPolynomial ι D) :
      ψ (variablePower e n u) = (MvPolynomial.map e.toRingHom u)^2 := by
    induction u using MvPolynomial.induction_on with
    | C x =>
      rw [variablePower,poly_C,map_C]
      change eval₂Hom _ _ (MvPolynomial.C (e x)) = (MvPolynomial.C (e x) : MvPolynomial ι C)^2
      rw [eval₂Hom_C,RingHom.comp_apply,← map_pow]
      rfl
    | add u v hu hv =>
      rw [map_add,map_add,hu,hv,map_add,AffineGroup.add_sq K]
    | mul_X u i hu =>
      have hx : ψ (variablePower e n (X i)) = (X i)^2 := by
        rw [variablePower,poly_X,map_pow]
        change (eval₂Hom _ _ (X i))^(n i) = _
        rw [eval₂Hom_X',← pow_mul,hn]
      rw [map_mul,map_mul,hu,hx,map_mul,map_X,mul_pow]
  intro u v huv
  apply MvPolynomial.map_injective e.toRingHom he
  apply frobenius_inj _ 2
  exact (h u).symm.trans ((congrArg ψ huv).trans (h v))

theorem first_embedding (ι : Type) (p q : ℕ) (e : D →ₐ[K] C) :
    (invariantMap ι p q e).comp (embed K ι p q D) =
      (embed K ι p q C).comp (variablePower e firstPower) := by
  rw [invariantMap,specialize_embed,variablePower,comp_poly,poly_eq]
  refine ⟨rfl,funext ?_⟩
  rintro (i|i|i)
  · change (outer K ι p q C i)^2 = embed K ι p q C ((X (Sum.inl i))^2)
    rw [map_pow]; rfl
  · change ((ta K ι p q C i)^2).val - 1 =
      embed K ι p q C ((X (Sum.inr (Sum.inl i)))^2)
    rw [Units.val_pow_eq_pow_val,ta_val,map_add,map_one,AffineGroup.add_sq K,
      one_pow,add_sub_cancel_left,map_pow]
  change (tb K ι p q C i).val - 1 =
    embed K ι p q C ((X (Sum.inr (Sum.inr i)))^1)
  rw [tb_val,map_add,map_one,add_sub_cancel_left,pow_one]

theorem invariantMap_inj (ι : Type) (p q : ℕ) [IsDomain C] {e : D →ₐ[K] C}
    (he : Function.Injective e) : Function.Injective (invariantMap ι p q e) := by
  apply inj_of_embed
  rw [first_embedding]
  exact (embed_inj (K := K) (ι := ι) (p := p) (q := q) (C := C)).comp (variablePower_inj he (m := secondPower)
    (fun i => (Nat.mul_comm _ _).trans (power_product i)))

end OpenProduct

end
end PhaseTwo.Residual

