import PhaseTwo.InvariantJetLocalize
import PhaseTwo.ChartModel

/-!
# Removing a preliminary principal localization from a local model
-/

namespace PhaseTwo.Chart
noncomputable section
open CharTwo PhaseTwo.Multiplicity CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {x : A →ₐ[K] K} {b : B} {y : Localization.Away b →ₐ[K] K}

theorem ModelAt.unlocalize (h : ModelAt x y) : ModelAt x (y.comp (loc K b)) := by
  obtain ⟨t,u,φ,hu,hφ,hj⟩ := h
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj b t
  change t * (loc K b b)^n = loc K b a at ha
  let d := b*a
  have h₁ : IsUnit (loc K d b) ∧ IsUnit (loc K d a) :=
    IsUnit.mul_iff.mp ((map_mul (loc K d) b a) ▸ loc_unit K d)
  let l := awayLiftAlgHom (loc K d) h₁.1
  have hl : l.comp (loc K b) = loc K d := loc_eval h₁.1
  have ht : IsUnit (l t) := by
    have he : IsUnit (l (t * (loc K b b)^n)) := by
      rw [ha,← AlgHom.comp_apply,hl]
      exact h₁.2
    rw [map_mul,IsUnit.mul_iff] at he
    exact he.1
  let e := awayLiftAlgHom l ht
  have he : e.comp (loc K t) = l := loc_eval ht
  have hy : IsUnit ((y.comp (loc K b)) d) := by
    have hy₁ := (loc_unit K b).map y
    have hy₂ : IsUnit (y t) := by
      rw [← hu]
      exact (loc_unit K t).map u
    change IsUnit (y (loc K b (b*a)))
    rw [map_mul,map_mul,← ha,map_mul,map_pow]
    exact hy₁.mul (hy₂.mul (hy₁.pow n))
  let z := awayLiftAlgHom _ hy
  have hz : z.comp (loc K d) = y.comp (loc K b) := loc_eval hy
  have hu' : z.comp e = u := by
    apply loc_ext
    rw [AlgHom.comp_assoc,he,hu]
    apply loc_ext
    rw [AlgHom.comp_assoc,hl,hz]
  have hj' : JetAt e z := by
    apply jet_ascend (f := loc K t) _ (loc_jet _)
    rw [he]
    apply jet_ascend (f := loc K b) _ (loc_jet _)
    rw [hl]
    exact loc_jet z
  refine ⟨d,z,e.comp φ,hz,?_,hj'.comp (by rwa [hu'])⟩
  rw [← AlgHom.comp_assoc,hu',hφ]

end
end PhaseTwo.Chart

