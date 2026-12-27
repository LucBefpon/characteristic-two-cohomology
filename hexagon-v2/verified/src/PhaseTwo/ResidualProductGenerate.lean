import PhaseTwo.ResidualProductMap

/-!
# Generators of the localized product algebra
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

theorem generated (L : Subalgebra K (OpenProduct ι p q C))
    (hb : ∀ y, base K ι p q C y ∈ L)
    (ho : ∀ i, outer K ι p q C i ∈ L)
    (ha : ∀ i, (ta K ι p q C i).val ∈ L ∧ (ta K ι p q C i)⁻¹.val ∈ L)
    (ht : ∀ i, (tb K ι p q C i).val ∈ L ∧ (tb K ι p q C i)⁻¹.val ∈ L) :
    ∀ x, x ∈ L := by
  let t := fun i : Fin p ⊕ Fin q => (torus_unit K ι p q C i).unit
  have h (i : Fin p ⊕ Fin q) : (t i).val ∈ L ∧ (t i)⁻¹.val ∈ L := by
    cases i with
    | inl i => exact ha i
    | inr i => exact ht i
  have hx (i : ι ⊕ Fin p ⊕ Fin q) : embed K ι p q C (X i) ∈ L := by
    cases i with
    | inl j => exact ho j
    | inr j =>
      have hy : embed K ι p q C (1 + X (Sum.inr j)) ∈ L := (h j).1
      rw [map_add,map_one] at hy
      simpa only [add_sub_cancel_left] using L.sub_mem hy L.one_mem
  have hp (u : MvPolynomial (ι ⊕ Fin p ⊕ Fin q) C) : embed K ι p q C u ∈ L := by
    induction u using MvPolynomial.induction_on with
    | C x => exact hb x
    | add x y hu hv => rw [map_add]; exact L.add_mem hu hv
    | mul_X x i hu => rw [map_mul]; exact L.mul_mem hu (hx i)
  let d := ∏ i, t i
  have hd : embed K ι p q C (productDivisor ι p q C) = d.val := by
    change embed K ι p q C (∏ i : Fin p ⊕ Fin q, (1+X (Sum.inr i))) = (∏ i, t i).val
    rw [map_prod,Units.coe_prod]
    rfl
  have hi : d⁻¹.val ∈ L := by
    change (∏ i, t i)⁻¹.val ∈ L
    rw [← Finset.prod_inv_distrib,Units.coe_prod]
    exact L.prod_mem fun i _ => (h i).2
  intro x
  obtain ⟨⟨y,⟨_,⟨n,rfl⟩⟩⟩,he⟩ := IsLocalization.surj
    (Submonoid.powers (productDivisor ι p q C)) x
  change x * embed K ι p q C (productDivisor ι p q C ^ n) = embed K ι p q C y at he
  rw [map_pow,hd] at he
  have hx' : x = embed K ι p q C y * (d⁻¹.val)^n := by
    rw [← he,mul_assoc,← mul_pow,show d.val * d⁻¹.val = 1 from d.val_inv,one_pow,mul_one]
  rw [hx']
  exact L.mul_mem (hp y) (L.pow_mem hi n)

theorem ext {g h : OpenProduct ι p q C →ₐ[K] R}
    (hb : g.comp (base K ι p q C) = h.comp (base K ι p q C))
    (ho : ∀ i, g (outer K ι p q C i) = h (outer K ι p q C i))
    (ha : ∀ i, g (ta K ι p q C i).val = h (ta K ι p q C i).val)
    (ht : ∀ i, g (tb K ι p q C i).val = h (tb K ι p q C i).val) : g = h := by
  apply loc_ext
  apply poly_ext
  · exact fun _ => DFunLike.congr_fun hb _
  intro i
  cases i with
  | inl i => exact ho i
  | inr i =>
    have he : (g.comp (embed K ι p q C)) (1 + X (Sum.inr i)) =
        (h.comp (embed K ι p q C)) (1 + X (Sum.inr i)) := by
      cases i with
      | inl i => exact ha i
      | inr i => exact ht i
    rw [map_add,map_add,map_one,map_one,add_right_inj] at he
    exact he

end OpenProduct

end
end PhaseTwo.Residual

