import PhaseTwo.EtaleNeighborhoodJacobian

/-! # Combining successive principal restrictions into one principal open -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Multiplicity PhaseTwo.Etale PhaseTwo.Chart
open CharTwo.ExtensionA204.IntegrationDischarge
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}


theorem principal {b : S} (t : Localization.Away b) :
    ∃ (d : S) (l : Localization.Away b →ₐ[K] Localization.Away d),
      l.comp (loc K b) = loc K d ∧ IsUnit (l t) ∧
      ∀ z : Localization.Away b →ₐ[K] K, z t ≠ 0 →
      ∃ v : Localization.Away d →ₐ[K] K, v.comp l = z := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj b t
  change t * (loc K b b)^n = loc K b a at ha
  let d := b*a
  have h₁ : IsUnit (loc K d b) ∧ IsUnit (loc K d a) :=
    IsUnit.mul_iff.mp ((map_mul (loc K d) b a) ▸ loc_unit K d)
  let l := awayLiftAlgHom (loc K d) h₁.1
  have hl : l.comp (loc K b) = loc K d := loc_eval h₁.1
  have hu : IsUnit (l t) := by
    have he : IsUnit (l (t * (loc K b b)^n)) := by
      rw [ha,← AlgHom.comp_apply,hl]
      exact h₁.2
    rw [map_mul,IsUnit.mul_iff] at he
    exact he.1
  refine ⟨d,l,hl,hu,?_⟩
  intro z hz
  have hy : IsUnit ((z.comp (loc K b)) d) := by
    have hy₁ := (loc_unit K b).map z
    change IsUnit (z (loc K b (b*a)))
    rw [map_mul,map_mul,← ha,map_mul,map_pow]
    exact hy₁.mul ((isUnit_iff_ne_zero.mpr hz).mul (hy₁.pow n))
  exact ⟨awayLiftAlgHom _ hy,loc_ext (by rw [AlgHom.comp_assoc,hl,loc_eval])⟩

/-- Shrinking both schemes produces a marked, faithfully flat étale
presentation of the target open by a single principal source open. -/
def SchemeModelAt (x : R →ₐ[K] K) (y : S →ₐ[K] K) : Prop :=
  ∃ (a : R) (d : S) (v : Localization.Away d →ₐ[K] K)
    (g : Localization.Away a →ₐ[K] Localization.Away d),
    x a ≠ 0 ∧ y d ≠ 0 ∧ v.comp (loc K d) = y ∧ (v.comp g).comp (loc K a) = x ∧
    Certificate g ∧ Fppf g.toRingHom ∧
    (letI := g.toRingHom.toAlgebra; Jacobian (Localization.Away a) (Localization.Away d))


end
end PhaseTwo.EtaleNeighborhood
