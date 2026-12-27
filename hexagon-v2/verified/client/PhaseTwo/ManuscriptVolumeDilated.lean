import PhaseTwo.ManuscriptVolumeTransitive

/-!
# Weights in the full polynomial dual
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

open CharTwo.Vertex CharTwo.Vertex.Injective
variable {P B R : Type} [CommRing P] [CommRing B] [CommRing R]
    [Algebra K P] [Algebra K B] [Algebra K R]
    [Algebra P R] [IsScalarTower K P R] {α : Kˣ → R ≃ₐ[K] R} {k : ℤ}

/-- The coefficient in the polynomial subring is viewed in the ambient ring.
For a functional lowering degrees by k, this records all input degrees at once. -/
def Dilated (α : Kˣ → R ≃ₐ[K] R) (k : ℤ) (f : R →ₗ[P] P) : Prop :=
  ∀ (c : Kˣ) (x : R),
    algebraMap P R (f (α c x)) = (↑(c^k) : K) • α c (algebraMap P R (f x))

theorem scalar_shift (f : R →ₗ[P] P) (c : Kˣ) (x z : R) (i : ℤ) :
    algebraMap P R (f (z * ((↑(c^i) : K) • x))) =
      (↑(c^i) : K) • algebraMap P R (f (z*x)) := by
  rw [mul_smul_comm,LinearMap.map_smul_of_tower]
  exact map_smul (IsScalarTower.toAlgHom K P R) _ _

theorem weighted {f : R →ₗ[P] P} (hf : Perfect f) (hi : Function.Injective (algebraMap P R))
    (hs : Dilated α k f) (i : ℤ) (x : R) :
    (∀ c : Kˣ, α c x = (↑(c^i) : K) • x) ↔ Dilated α (k - i) (hf.equiv x).lin := by
  constructor
  · intro hx c z
    have ht := hs c (z*x)
    rw [map_mul,hx,scalar_shift] at ht
    change algebraMap P R (f (α c z * x)) =
      (↑(c^(k-i)) : K) • α c (algebraMap P R (f (z*x)))
    apply smul_right_injective R (c^i).ne_zero
    dsimp only
    rw [ht,smul_smul,← Units.val_mul,← zpow_add,add_sub_cancel]
  intro he c
  apply hf.equiv.injective
  refine Coind.ext fun z => hi ?_
  obtain ⟨z,rfl⟩ := (α c).surjective z
  rw [hf.equiv_apply,hf.equiv_apply,← map_mul,hs,scalar_shift]
  have hw := he c z
  change algebraMap P R (f (α c z * x)) =
    (↑(c^(k-i)) : K) • α c (algebraMap P R (f (z*x))) at hw
  rw [hw,smul_smul,← Units.val_mul,← zpow_add,add_sub_cancel]

variable [Algebra P B] [Algebra B R] [IsScalarTower K B R] [IsScalarTower K P B]
    [IsScalarTower P B R] {β : Kˣ → B ≃ₐ[K] B}

omit [IsScalarTower K P R] in
theorem Dilated.trans {f : R →ₗ[B] B} {g : B →ₗ[P] P} {m : ℤ}
    (hf : ∀ (c : Kˣ) (a : R), f (α c a) = (↑(c^m) : K) • β c (f a))
    (hg : Dilated β k g)
    (he : ∀ (c : Kˣ) b, α c (algebraMap B R b) = algebraMap B R (β c b)) :
    Dilated α (m+k) (g.comp (f.restrictScalars P)) := by
  intro c x
  change algebraMap P R (g (f (α c x))) = _ • α c (algebraMap P R (g (f x)))
  rw [hf,LinearMap.map_smul_of_tower,IsScalarTower.algebraMap_apply P B R,
    IsScalarTower.algebraMap_apply P B R,he]
  change (IsScalarTower.toAlgHom K B R) ((IsScalarTower.toAlgHom K P B) (_ • _)) = _
  rw [map_smul,map_smul]
  change (↑(c^m) : K) • (IsScalarTower.toAlgHom K B R) (algebraMap P B (g (β c (f x)))) = _
  rw [hg c (f x),map_smul,smul_smul,zpow_add,Units.val_mul]
  rfl

end
end PhaseTwo.ManuscriptVolume
