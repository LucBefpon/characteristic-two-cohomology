import CharTwo.VertexOrbitOpenChange

/-!
# Generic freeness of a dominant morphism of integral affine schemes

A principal localization of the source is a free module over the
corresponding localization of the target. The proof only needs finite
type on the source, and works in arbitrary characteristic.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

omit [Algebra K A] in
theorem away_injective [IsDomain A] {s : A} (h : s ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away s)) := by
  intro x y he
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq s he
  exact mul_left_cancel₀ (pow_ne_zero n h) hn

omit [Algebra K A] [Algebra K B] in
theorem unit_mem [Algebra B A] {M : Submodule B A} {x : A} {u : B} (h : IsUnit u)
    (hx : u • x ∈ M) : x ∈ M := by
  obtain ⟨v,hv⟩ := h.exists_left_inv
  have hz := M.smul_mem v hx
  rwa [smul_smul,hv,one_smul] at hz

theorem FreeOn.of_basis [IsDomain A] (i : B →ₐ[K] A) (s : B) (hs : i s ≠ 0)
    (h : letI := i.toAlgebra; BasisOn B A s) : FreeOn i s := by
  let := i.toAlgebra
  let R := Localization.Away s
  let S := Localization.Away (i s)
  let := (away i s).toAlgebra
  let l := algebraMap B R
  let m := algebraMap A S
  have hl (b : B) (a : A) : m (b • a) = l b • m a := by
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    exact congrArg (· * m a) (away_apply i s b).symm
  obtain ⟨J,v,hv,h⟩ := h
  have hi := send_independent l m hl (away_injective hs) (common_denominator s) hv
  apply Module.Free.of_basis (Module.Basis.mk hi _)
  intro y _
  obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj (i s) y
  obtain ⟨k,hk⟩ := h x
  have hm := send_span l m hl hk
  rw [hl,map_pow] at hm
  have hx' : m x ∈ Submodule.span R (Set.range (m ∘ v)) :=
    unit_mem (IsLocalization.Away.algebraMap_pow_isUnit s k) hm
  apply unit_mem (IsLocalization.Away.algebraMap_pow_isUnit s n)
  rw [Algebra.smul_def,map_pow]
  change (away i s (l s)) ^ n * y ∈ _
  rw [away_apply,mul_comm,hx]
  exact hx'

def BasicOn (i : B →ₐ[K] A) (s : B) : Prop :=
  letI := i.toAlgebra
  BasisOn B A s

theorem generic_basis [Algebra.FiniteType K A] [IsDomain B] (i : B →ₐ[K] A) :
    ∃ s : B, s ≠ 0 ∧ BasicOn i s := by
  let := i.toAlgebra
  let : Algebra.FiniteType B A := finiteType i
  exact exists_basisOn B A

theorem generic_free [Algebra.FiniteType K A] [IsDomain A] (i : B →ₐ[K] A)
    (hi : Function.Injective i) : ∃ s : B, s ≠ 0 ∧ FreeOn i s := by
  let := Function.Injective.isDomain i hi
  obtain ⟨s,hs,h⟩ := generic_basis i
  exact ⟨s,hs,FreeOn.of_basis i s ((map_ne_zero_iff i hi).mpr hs) h⟩

theorem BasicOn.translate {i : B →ₐ[K] A} {s : B} (h : BasicOn i s)
    (l : B ≃ₐ[K] B) (m : A ≃ₐ[K] A) (he : ∀ b, m (i b) = i (l b)) :
    BasicOn i (l s) := by
  let := i.toAlgebra
  apply BasisOn.equiv (A := A) h l.toRingEquiv m.toRingEquiv
  intro b a
  change m (i b * a) = i (l b) * m a
  rw [map_mul,he]

end
end CharTwo.OrbitOpen
