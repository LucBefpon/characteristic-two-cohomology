import CharTwo.SymbolTangentGenerate

/-!
# Separating the torus from contracted generators

A family normalized by the torus, closed under inverses and contracted
by a single cocharacter generates a subgroup complementary to the
torus in their product. Every element of two-power order in the product
already belongs to the generated subgroup.
-/
namespace CharTwo.AffineGroup.Flag
open Polynomial CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {S : Set (G.Point K)} {η : F.Y} {t x : G.Point K}

structure ContractedSet (F : G.Flag) (η : F.Y) (S : Set (G.Point K)) : Prop where
  inv : ∀ x ∈ S, x⁻¹ ∈ S
  norm : ∀ t ∈ F.T.τ.range, ∀ x ∈ S, t⁻¹*x*t ∈ S
  contracts : ∀ x ∈ S, F.Contracts η x

namespace ContractedSet
variable (h : ContractedSet F η S)
include h

def group (h : ContractedSet F η S) : Subgroup (G.Point K) where
  toSubmonoid := Submonoid.closure S
  inv_mem' {x} hx := by
    change x ∈ Submonoid.closure S at hx
    change x⁻¹ ∈ Submonoid.closure S
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact Submonoid.subset_closure (h.inv x hx)
    | one => rw [inv_one]; exact OneMemClass.one_mem _
    | mul x y _ _ hx hy =>
      rw [mul_inv_rev]
      exact (Submonoid.closure S).mul_mem hy hx

theorem normalize (ht : t ∈ F.T.τ.range) (hx : x ∈ h.group) : t⁻¹*x*t ∈ h.group := by
  change x ∈ Submonoid.closure S at hx
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact Submonoid.subset_closure (h.norm t ht y hy)
  | one => rw [mul_one,inv_mul_cancel]; exact h.group.one_mem
  | mul x y _ _ hx hy =>
    simpa only [mul_assoc,mul_inv_cancel_left] using h.group.mul_mem hx hy

theorem contracted (hx : x ∈ h.group) : F.Contracts η x :=
  (Submonoid.closure_le.mpr (show S ⊆ (F.contracting η : Set (G.Point K))
    from fun _ hy => h.contracts _ hy)) hx

def together (h : ContractedSet F η S) : Subgroup (G.Point K) where
  carrier := {g | ∃ t ∈ F.T.τ.range, ∃ x ∈ h.group, t*x = g}
  one_mem' := ⟨1,F.T.τ.range.one_mem,1,h.group.one_mem,one_mul _⟩
  mul_mem' := by
    rintro _ _ ⟨t,ht,x,hx,rfl⟩ ⟨s,hs,y,hy,rfl⟩
    exact ⟨_,F.T.τ.range.mul_mem ht hs,_,h.group.mul_mem (h.normalize hs hx) hy,
      by simp only [mul_assoc,mul_inv_cancel_left]⟩
  inv_mem' := by
    rintro _ ⟨t,ht,x,hx,rfl⟩
    exact ⟨_,F.T.τ.range.inv_mem ht,_,h.normalize (F.T.τ.range.inv_mem ht) (h.group.inv_mem hx),
      by simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]⟩

theorem torus : F.T.τ.range ≤ h.together := fun t ht => ⟨t,ht,1,h.group.one_mem,mul_one _⟩

theorem subset : S ⊆ (h.together : Set (G.Point K)) :=
  fun x hx => ⟨1,F.T.τ.range.one_mem,x,Submonoid.subset_closure hx,one_mul _⟩

theorem power (ht : t ∈ F.T.τ.range) (hx : x ∈ h.group) (m : ℕ) :
    ∃ y ∈ h.group, t^m*y = (t*x)^m := by
  induction m with
  | zero => exact ⟨1,h.group.one_mem,by rw [pow_zero,pow_zero,one_mul]⟩
  | succ m ih =>
    obtain ⟨y,hy,he⟩ := ih
    exact ⟨_,h.group.mul_mem (h.normalize ht hy) hx,by
      rw [pow_succ,pow_succ,← he]
      simp only [mul_assoc,mul_inv_cancel_left]⟩

theorem disjoint [Infinite K] (ht : t ∈ F.T.τ.range) (hx : t ∈ h.group) : t = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨P,hp,he⟩ := h.contracted hx a
  have hP : P = C (t.eval a) := by
    apply poly_units_ext
    intro z
    rw [he,eval_C]
    obtain ⟨v,rfl⟩ := MonoidHom.mem_range.mp ht
    rw [← map_mul,mul_comm, map_mul,mul_inv_cancel_right]
  rw [hP,eval_C] at hp
  exact hp

theorem unipotent [Infinite K] [CharP K 2] (hx : x ∈ h.together)
    (hn : ∃ n : ℕ, x^(2^n : ℕ) = 1) : x ∈ Submonoid.closure S := by
  obtain ⟨n,hn⟩ := hn
  obtain ⟨t,ht,u,hu,rfl⟩ := hx
  obtain ⟨v,hv,he⟩ := h.power ht hu (2^n)
  have ht' : t^(2^n : ℕ) ∈ h.group := (h.group.mul_mem_cancel_right hv).mp
    (by rw [he,hn]; exact h.group.one_mem)
  have ht₀ := h.disjoint (F.T.τ.range.pow_mem ht _) ht'
  obtain ⟨r,rfl⟩ := MonoidHom.mem_range.mp ht
  have hr : r^(2^n : ℕ) = 1 := F.T.injective (by rw [map_pow,ht₀,map_one])
  have he' : r = 1 := by
    funext i
    apply Units.ext
    apply iterateFrobenius_inj K 2 n
    change (r i : K)^(2^n : ℕ) = ((1 : Kˣ) : K)^(2^n : ℕ)
    rw [← Units.val_pow_eq_pow_val,← Pi.pow_apply,hr,Units.val_one,one_pow]
    rfl
  rw [he',map_one,one_mul]
  exact hu

end ContractedSet
end
end CharTwo.AffineGroup.Flag
