import CharTwo.VertexOrbitOpenQuotient
import CharTwo.VertexOrbitOpenLocalDegree

/-!
# A simultaneous free cover for equivariant maps

The translates of a single basic chart common to both maps cover G.
The proof of generic freeness allowed arbitrary rank, so the same
construction works for the orbit projection and the finite map.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup

theorem BasicOn.mul {i : B →ₐ[K] A} {s : B} (h : BasicOn i s) (t : B) :
    BasicOn i (s*t) := by
  let := i.toAlgebra
  obtain ⟨J,x,hx,hsp⟩ := h
  refine ⟨J,x,hx,fun a => ?_⟩
  obtain ⟨n,hn⟩ := hsp a
  exact ⟨n,by rw [mul_comm,mul_pow,mul_smul];exact Submodule.smul_mem _ _ hn⟩

variable {D : Type} [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Z : G.AlgebraAction D}
    {σ : B →ₐ[K] D}

theorem translate_equivariant (e : X.Equivariant Z σ) {s : B} (h : BasicOn σ s)
    (g : G.Point K) : BasicOn σ (X.act g s) := by
  let l : B ≃ₐ[K] B := AlgEquiv.ofAlgHom (X.act g) (X.act g⁻¹)
    (by rw [←X.act_mul,mul_inv_cancel,X.act_one]) (by rw [←X.act_mul,inv_mul_cancel,X.act_one])
  let m : D ≃ₐ[K] D := AlgEquiv.ofAlgHom (Z.act g) (Z.act g⁻¹)
    (by rw [←Z.act_mul,mul_inv_cancel,Z.act_one]) (by rw [←Z.act_mul,inv_mul_cancel,Z.act_one])
  exact h.translate l m (fun b => AlgebraAction.Equivariant.on_act e g b)

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K D] [IsDomain A]
    [IsDomain D] (y : B →ₐ[K] K)

theorem compatible_cover (hi : Function.Injective (X.orbitAt y)) (hσ : Function.Injective σ)
    (e : X.Equivariant Z σ) : Covers (X.orbitAt y) (charts (X.orbitAt y) ∩ charts σ) := by
  let := Function.Injective.isDomain _ hi
  obtain ⟨a,ha,h₁⟩ := generic_basis (X.orbitAt y)
  obtain ⟨b,hb,h₂⟩ := generic_basis σ
  let s := a*b
  have hs : s ≠ 0 := mul_ne_zero ha hb
  have h₁' : BasicOn (X.orbitAt y) s := h₁.mul b
  have h₂' : BasicOn σ s := by unfold s; rw [mul_comm]; exact h₂.mul a
  obtain ⟨z,hz⟩ : ∃ z : G.Point K, z.eval (X.orbitAt y s) ≠ 0 := by
    by_contra! h
    exact hs (hi (G.separating_of_reduced fun g => by rw [h,map_zero,map_zero]))
  apply covers_of_points
  intro p
  let x : G.Point K := ⟨p⟩
  let g := x * z⁻¹
  have hn : p (X.orbitAt y (X.act g s)) ≠ 0 := by
    change G.regular (X.orbitAt y (X.act g s)) x ≠ 0
    rw [X.orbitAt_act,G.regular_left,show g⁻¹*x = z by
      rw [show g = x*z⁻¹ from rfl,mul_inv_rev,inv_inv,inv_mul_cancel_right]]
    exact hz
  have hc : X.orbitAt y (X.act g s) ≠ 0 := fun he => hn (by rw [he,map_zero])
  have hd : X.act g s ≠ 0 := fun he => hc (by rw [he,map_zero])
  exact ⟨_,⟨⟨hd,FreeOn.of_basis _ _ hc (basic_translate X y h₁' g)⟩,
    ⟨hd,FreeOn.of_basis _ _ ((map_ne_zero_iff _ hσ).mpr hd)
      (translate_equivariant e h₂' g)⟩⟩,hn⟩

end
end CharTwo.OrbitOpen
