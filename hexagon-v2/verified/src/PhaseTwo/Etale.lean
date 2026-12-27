import PhaseTwo.EtaleModel

/-!
# Étale equivalences on affine charts of finite type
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
    [Algebra.FiniteType K T] {g : T →ₐ[K] S}

theorem common (hf : JetAt f x) (hg : JetAt g x) :
    ∃ (d : S) (v : Localization.Away d →ₐ[K] K), v.comp (loc K d) = x ∧
      Certificate ((loc K d).comp f) ∧ Certificate ((loc K d).comp g) := by
  obtain ⟨b,hb,hf'⟩ := of_jet hf
  let := loc_type K b
  have hu : IsUnit (x b) := hb ▸ isUnit_one
  let u := awayLiftAlgHom x hu
  have hu' : u.comp (loc K b) = x := loc_eval hu
  have hj : JetAt ((loc K b).comp g) u := (loc_jet _).comp (by rwa [hu'])
  obtain ⟨d,v,l,hv,hl,he⟩ := shrink hj
  let := loc_type K d
  have hl' : Lifts l := by
    refine Lifts.ascend (g := l) ?_ (lifts_loc K b)
    rw [hl]
    exact lifts_loc _ _
  refine ⟨d,v,?_,?_,?_⟩
  · rw [← hl,← AlgHom.comp_assoc,hv,hu']
  · rw [← hl,AlgHom.comp_assoc]
    exact Lifts.certificate (Lifts.comp hl' hf'.lifts)
  rw [← hl,AlgHom.comp_assoc]
  exact he


end
end PhaseTwo.Etale

namespace PhaseTwo.Multiplicity
noncomputable section
open PhaseTwo.Etale PhaseTwo.Chart
set_option autoImplicit false
set_option maxHeartbeats 680000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {x : R →ₐ[K] K} {y : S →ₐ[K] K}

/-- A common affine finite-type pointed neighbourhood with étale maps
to both varieties, tested on the entire neighbourhood. -/
def EtaleIso (x : R →ₐ[K] K) (y : S →ₐ[K] K) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C)
    (u : C →ₐ[K] K) (f : R →ₐ[K] C) (g : S →ₐ[K] C),
    u.comp f = x ∧ u.comp g = y ∧ Certificate f ∧ Certificate g

theorem LocalIso.etale [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R]
    [Algebra.FiniteType K S] (h : LocalIso x y) : EtaleIso x y := by
  obtain ⟨C,_,_,_,u,f,g,hf,hg,hf',hg'⟩ := h
  obtain ⟨d,v,hv,he,he'⟩ := Etale.common hf' hg'
  refine ⟨_,_,_,loc_type K d,v,_,_,?_,?_,he,he'⟩
  · rw [← AlgHom.comp_assoc,hv,hf]
  rw [← AlgHom.comp_assoc,hv,hg]

theorem EtaleIso.localIso (h : EtaleIso x y) : LocalIso x y := by
  obtain ⟨C,_,_,_,u,f,g,hf,hg,hf',hg'⟩ := h
  exact ⟨C,_,_,inferInstance,u,f,g,hf,hg,hf'.jet u,hg'.jet u⟩

end
end PhaseTwo.Multiplicity

