import PhaseTwo.EtaleCompose

/-!
# Replacing a pointed local model by an everywhere étale chart
-/
namespace PhaseTwo.Etale
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K R S T D E : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [CommRing D] [CommRing E] [Algebra K R] [Algebra K S] [Algebra K T]
    [Algebra K D] [Algebra K E]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S}
    {t : T} {x : S →ₐ[K] K} {z : D →ₐ[K] E}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]

theorem jet_iff : JetAt f x ↔ ∃ d : S, x d = 1 ∧ Certificate ((loc K d).comp f) := by
  refine ⟨of_jet,?_⟩
  rintro ⟨d,hd,H⟩
  have hu : IsUnit (x d) := hd ▸ isUnit_one
  have h := jet_descend (H.jet (awayLiftAlgHom x hu)) (loc_jet _)
  rwa [loc_eval] at h

theorem shrink {b : S} {u : Localization.Away b →ₐ[K] K}
    {φ : R →ₐ[K] Localization.Away b} (hf : JetAt φ u) :
    ∃ (d : S) (v : Localization.Away d →ₐ[K] K) (l : Localization.Away b →ₐ[K] Localization.Away d),
      v.comp l = u ∧ l.comp (loc K b) = loc K d ∧ Certificate (l.comp φ) := by
  let := loc_type K b
  obtain ⟨t,ht,hj⟩ := of_jet hf
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj b t
  change t * (loc K b b)^n = loc K b a at ha
  let d := b*a
  let := loc_type K d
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
  let e := awayLiftAlgHom l hu
  have he : e.comp (loc K t) = l := loc_eval hu
  have hy : IsUnit ((u.comp (loc K b)) d) := by
    have hy₁ := (loc_unit K b).map u
    have hy₂ : IsUnit (u t) := ht ▸ isUnit_one
    change IsUnit (u (loc K b (b*a)))
    rw [map_mul,map_mul,← ha,map_mul,map_pow]
    exact hy₁.mul (hy₂.mul (hy₁.pow n))
  let v := awayLiftAlgHom _ hy
  have hv : v.comp (loc K d) = u.comp (loc K b) := loc_eval hy
  have he' : Lifts e := by
    refine Lifts.ascend (g := e) ?_ (lifts_loc K t)
    rw [he]
    refine Lifts.ascend (g := l) ?_ (lifts_loc K b)
    rw [hl]
    exact lifts_loc _ _
  refine ⟨d,v,l,loc_ext (by rw [AlgHom.comp_assoc,hl,hv]),hl,?_⟩
  rw [← he,AlgHom.comp_assoc]
  exact Lifts.certificate (Lifts.comp he' hj.lifts)


end
end PhaseTwo.Etale

namespace PhaseTwo.Chart
noncomputable section
open PhaseTwo.Etale PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 680000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {x : R →ₐ[K] K} {y : S →ₐ[K] K}

/-- A single principal open of the model maps étale to the variety. -/
def EtaleModelAt (x : R →ₐ[K] K) (y : S →ₐ[K] K) : Prop :=
  ∃ (d : S) (v : Localization.Away d →ₐ[K] K) (ψ : R →ₐ[K] Localization.Away d),
    v.comp (loc K d) = y ∧ v.comp ψ = x ∧ Certificate ψ

theorem ModelAt.etale [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R]
    [Algebra.FiniteType K S] (h : ModelAt x y) : EtaleModelAt x y := by
  obtain ⟨b,u,φ,hu,hφ,hj⟩ := h
  obtain ⟨d,v,l,hv,hl,he⟩ := Etale.shrink hj
  refine ⟨d,v,l.comp φ,?_,?_,he⟩
  · rw [← hl,← AlgHom.comp_assoc,hv,hu]
  rw [← AlgHom.comp_assoc,hv,hφ]

theorem EtaleModelAt.model (h : EtaleModelAt x y) : ModelAt x y := by
  obtain ⟨d,v,ψ,hv,hψ,he⟩ := h
  exact ⟨d,v,ψ,hv,hψ,he.jet v⟩

end
end PhaseTwo.Chart

