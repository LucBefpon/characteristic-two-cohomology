import CanonicalOrbitEvery

/-!
# Recovering the relative generator from the two absolute generators

The map is characterized by testing its product with every base element.
This also determines its exact weight as a difference.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptVolume (Dilated Perfect scalar_shift)
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {P B R : Type} [CommRing P] [CommRing B] [CommRing R]
    [Algebra P B] [Algebra B R] [Algebra P R] [IsScalarTower P B R]
    {f : R →ₗ[P] P} {g : B →ₗ[P] P}

/-- The full adjoint, even if the larger ring is not free over the base. -/
theorem factor_perfect (hg : Perfect g) (hf : Perfect f) :
    ∃ t : R →ₗ[B] B, Perfect t ∧ (∀ z, g (t z) = f z) ∧
      ∀ s : R →ₗ[B] B, (∀ z, g (s z) = f z) → s = t := by
  let t := hg.equiv.symm.toLinearMap.comp (Coind.adjoint (A := B) f)
  have ht (b : B) (z : R) : g (b*t z) = f (b • z) := by
    rw [← hg.equiv_apply]
    change hg.equiv (hg.equiv.symm _) b = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have he (z : R) : g (t z) = f z := by simpa only [one_mul,one_smul] using ht 1 z
  refine ⟨t,?_,he,?_⟩
  · intro u
    obtain ⟨a,ha,hu⟩ := hf (g.comp (u.restrictScalars P))
    refine ⟨a,fun z => hg.equiv.injective (Coind.ext fun b => ?_),?_⟩
    · rw [hg.equiv_apply,hg.equiv_apply,ht,← mul_smul_comm,ha]
      change g (u (b • z)) = g (b * u z)
      rw [map_smul,smul_eq_mul]
    intro x hx
    exact hu x fun z => by rw [← he,hx]; rfl
  intro s h
  apply LinearMap.ext
  intro z
  apply hg.equiv.injective
  refine Coind.ext fun b => ?_
  rw [hg.equiv_apply,hg.equiv_apply,ht,← smul_eq_mul,← map_smul,h]

variable {K : Type} [Field K] [Algebra K P] [Algebra K B] [Algebra K R]
    [IsScalarTower K P B] [IsScalarTower K B R]
    {α : Kˣ → R ≃ₐ[K] R} {β : Kˣ → B ≃ₐ[K] B} {p q : ℤ}

theorem factor_weight (hi : Function.Injective (algebraMap P R))
    (he : ∀ (c : Kˣ) b, α c (algebraMap B R b) = algebraMap B R (β c b))
    (hg : Perfect g) (hg' : Dilated β q g) (hf : Dilated α p f)
    {t : R →ₗ[B] B} (ht : ∀ z, g (t z) = f z) (c : Kˣ) (z : R) :
    t (α c z) = (↑(c^(p-q)) : K) • β c (t z) := by
  apply hg.equiv.injective
  refine Coind.ext fun b => hi ?_
  obtain ⟨b,rfl⟩ := (β c).surjective b
  have hm (b : B) (z : R) : g (b*t z) = f (algebraMap B R b*z) := by
    rw [← Algebra.smul_def,← ht,map_smul,smul_eq_mul]
  rw [hg.equiv_apply,hg.equiv_apply,hm,← he,← map_mul,hf,← hm,
    IsScalarTower.algebraMap_apply P B R,IsScalarTower.algebraMap_apply P B R,he]
  change _ = (IsScalarTower.toAlgHom K B R) (algebraMap P B (g _))
  rw [scalar_shift,← map_mul (β c),hg',map_smul,map_smul,smul_smul,← Units.val_mul,
    ← zpow_add,sub_add_cancel]
  rfl

#print axioms CanonicalOrbit.factor_perfect
#print axioms CanonicalOrbit.factor_weight

end CanonicalOrbit
