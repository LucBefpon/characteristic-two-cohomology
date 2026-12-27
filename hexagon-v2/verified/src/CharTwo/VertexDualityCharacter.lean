import CharTwo.VertexDualityConjugate

/-!
# The line of Ext generators

No rationality of an infinite injective term is presumed. A character
of points on the bottom line suffices when the action factors through
the adjoint group of a connected reductive group.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K A P R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R]
    {G : AffineGroup K A} {X : G.AlgebraAction P} {Y : G.AlgebraAction R}
    {U : IndexedAlgebra K P ℤ} {W : IndexedAlgebra K R ℤ}
    (h : Compatible X Y) (g : G.Point K) {n : ℕ} {j p : ℤ}

def CharacterFree (G : AffineGroup K A) : Prop :=
  ∀ χ : G.Point K →* K, (∀ g, (∀ a, g*a = a*g) → χ g = 1) → ∀ g, χ g = 1

def CentralTrivial (X : G.AlgebraAction P) : Prop :=
  ∀ (g : G.Point K), (∀ a, g*a = a*g) → ∀ x, X.act g x = x

theorem extAction_mult (a : R) (x : Ext K P R n) :
    extAction h n g (mult a x) = mult (Y.act g a) (extAction h n g x) := by
  obtain ⟨z,rfl⟩ := cls_onto x
  rw [mult_cls,extAction_cls,extAction_cls,mult_cls]
  apply congrArg (cls K P R n)
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  rw [conjugateZ_apply]
  change action X g (n+1) (z.val (a * Y.act g⁻¹ b)) =
    (conjugateZ h g n z).val (Y.act g a * b)
  rw [conjugateZ_apply,map_mul (Y.act g⁻¹),show Y.act g⁻¹ (Y.act g a) = a by
    simpa only [inv_inv] using act_inv_apply Y g⁻¹ a]

theorem extAction_mem (hX : Graded U X) (hY : Graded W Y)
    {x : Ext K P R n} (hx : x ∈ degree U W n j) :
    extAction h n g x ∈ degree U W n j := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨conjugateZ h g n z,fun l a ha => hX.homogeneous_act g
    (hz _ _ (hY g⁻¹ _ _ ha)),rfl⟩

theorem extAction_trivial (ht : ∀ a, X.act g a = a) (hs : ∀ a, Y.act g a = a)
    (x : Ext K P R n) : extAction h n g x = x := by
  obtain ⟨z,rfl⟩ := cls_onto x
  rw [extAction_cls]
  apply congrArg (cls K P R n)
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  have he := act_inv_apply Y g a
  rw [hs] at he
  rw [conjugateZ_apply,action_trivial ht,he]

namespace Generator
variable [IsScalarTower K P R] (L : Internal U) (N : Internal W) (H : Over U W) (D : Generator U W n p)
    (hX : Graded U X) (hY : Graded W Y) (h0 : ∀ x ∈ W.space 0, ∃ c : K, x = c • (1 : R))

def linear : R ≃ₗ[K] Ext K P R n := D.equiv.restrictScalars K

theorem linear_mul (a b : R) : D.linear (a*b) = mult a (D.linear b) :=
  generate_mul D.z a b

theorem origin : D.linear 1 ∈ degree U W n p := by
  change generate D.z 1 ∈ _
  rw [generate_one]
  exact ⟨D.z,D.pure,rfl⟩

include L N H hX hY h0 in
theorem scalar_action : ∃ c : K, extAction h n g (D.linear 1) = c • D.linear 1 := by
  have hm := extAction_mem h g hX hY D.origin
  obtain ⟨a,ha⟩ := D.linear.surjective (extAction h n g (D.linear 1))
  rw [←ha] at hm
  have hn := (D.graded L N H a).mp hm
  rw [sub_self] at hn
  obtain ⟨c,rfl⟩ := h0 a hn
  exact ⟨c,ha.symm.trans (map_smul D.linear c 1)⟩

variable (hc : CharacterFree G) (hx : CentralTrivial X) (hy : CentralTrivial Y)

include L N H hX hY h0 hc hx hy in
theorem fixed : extAction h n g (D.linear 1) = D.linear 1 := by
  by_cases hz : D.linear 1 = 0
  · rw [hz,map_zero]
  choose c he using fun u => D.scalar_action h u L N H hX hY h0
  let χ : G.Point K →* K := {
    toFun := c
    map_one' := by
      apply smul_left_injective K hz
      dsimp only
      rw [←he,map_one,one_apply_eq_self,one_smul]
    map_mul' := by
      intro a b
      apply smul_left_injective K hz
      dsimp only
      rw [←he,map_mul,mul_apply_eq_comp,he,map_smul,he,smul_smul,mul_comm] }
  have ht : ∀ a, (∀ u, a*u = u*a) → χ a = 1 := by
    intro a ha
    apply smul_left_injective K hz
    change c a • D.linear 1 = (1 : K) • D.linear 1
    rw [←he,extAction_trivial h a (hx a ha) (hy a ha),one_smul]
  rw [he,show c g = 1 from hc χ ht g,one_smul]

include L N H hX hY h0 hc hx hy in
theorem equivariant (a : R) : extAction h n g (D.linear a) = D.linear (Y.act g a) := by
  have hm (x : R) : D.linear x = mult x (D.linear 1) := by
    rw [←linear_mul,mul_one]
  rw [hm,extAction_mult,D.fixed h g L N H hX hY h0 hc hx hy,←hm]

end Generator

end
end CharTwo.Canonical.Ambient
