import PhaseTwo.ChartAway
import PhaseTwo.MultiplicityLocalProduct

/-!
# Pointed local models

An actual morphism from a principal open of the model is required.
The condition at the marked point is unique lifting over nilpotent
augmentations. A local model in this direction gives a common chart.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]

variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}
    {f : R →ₐ[K] B} {g : B →ₐ[K] C}

def ModelAt (x : R →ₐ[K] K) (y : B →ₐ[K] K) : Prop :=
  ∃ (t : B) (u : Localization.Away t →ₐ[K] K) (φ : R →ₐ[K] Localization.Away t),
    u.comp (loc K t) = y ∧ u.comp φ = x ∧ JetAt φ u

theorem jet_descend (h : JetAt (g.comp f) z) (hg : JetAt g z) : JetAt f (z.comp g) := by
  intro D _ _ p hp a ha
  rw [AlgHom.comp_assoc] at ha
  obtain ⟨b,⟨hb,hb'⟩,hu⟩ := h D p hp a ha
  refine ⟨b.comp g,⟨by rw [← AlgHom.comp_assoc,hb],by rw [AlgHom.comp_assoc,hb']⟩,?_⟩
  rintro b' ⟨hv,he⟩
  obtain ⟨c,⟨hc,rfl⟩,_⟩ := hg D p hp b' hv
  rw [hu c ⟨hc,by rw [← AlgHom.comp_assoc,he]⟩]

theorem jet_ascend (h : JetAt (g.comp f) z) (hf : JetAt f (z.comp g)) : JetAt g z := by
  intro D _ _ p hp a ha
  have he : p.comp (a.comp f) = (z.comp g).comp f := by rw [← AlgHom.comp_assoc,ha]
  obtain ⟨b,⟨hb,hb'⟩,hu⟩ := h D p hp (a.comp f) (he.trans (AlgHom.comp_assoc _ _ _))
  refine ⟨b,⟨hb,(hf D p hp _ he).unique ⟨?_,?_⟩ ⟨ha,rfl⟩⟩,?_⟩
  · rw [← AlgHom.comp_assoc,hb]
  · rw [AlgHom.comp_assoc,hb']
  rintro c ⟨hc,hc'⟩
  exact hu c ⟨hc,by rw [← AlgHom.comp_assoc,hc']⟩

theorem ModelAt.of_jet (hf : JetAt f y) (he : y.comp f = x) : ModelAt x y := by
  let u := awayLiftAlgHom y (show IsUnit (y 1) by rw [map_one]; exact isUnit_one)
  have hu : u.comp (loc K 1) = y := loc_eval _
  exact ⟨1,u,(loc K 1).comp f,hu,by rw [← AlgHom.comp_assoc,hu,he],
    (loc_jet u).comp (by rwa [hu])⟩

theorem ModelAt.localIso [Algebra.FiniteType K B] (h : ModelAt x y) : LocalIso x y := by
  obtain ⟨t,u,φ,h₁,h₂,hφ⟩ := h
  exact ⟨_,_,_,loc_type K t,u,φ,loc K t,h₂,h₁,hφ,loc_jet _⟩

theorem ModelAt.source_equiv (h : ModelAt x y) (e : B ≃ₐ[K] C)
    (he : z.comp e.toAlgHom = y) : ModelAt x z := by
  obtain ⟨t,u,φ,h₁,h₂,hφ⟩ := h
  let q := (loc K (e t)).comp e.toAlgHom
  have hq : IsUnit (q t) := loc_unit K (e t)
  let b := awayLiftAlgHom q hq
  have hb : b.comp (loc K t) = q := loc_eval hq
  have ht : IsUnit (z (e t)) := by
    change IsUnit ((z.comp e.toAlgHom) t)
    rw [he,← h₁]
    exact (loc_unit K t).map u
  let v := awayLiftAlgHom z ht
  have hv : v.comp (loc K (e t)) = z := loc_eval ht
  have hu : v.comp b = u := by
    apply loc_ext
    rw [AlgHom.comp_assoc,hb,show q = _ from rfl,← AlgHom.comp_assoc,hv,he,h₁]
  have h' : JetAt b v := by
    apply jet_ascend (f := loc K t) _ (loc_jet _)
    rw [hb]
    exact (loc_jet v).comp (JetAt.of_equiv e _)
  exact ⟨_,v,b.comp φ,hv,by rw [← AlgHom.comp_assoc,hu,h₂],h'.comp (by rwa [hu])⟩

theorem ModelAt.target_jet (h : ModelAt y z) (hf : JetAt f y) (he : y.comp f = x) :
    ModelAt x z := by
  obtain ⟨t,u,φ,h₁,h₂,hφ⟩ := h
  exact ⟨t,u,φ.comp f,h₁,by rw [← AlgHom.comp_assoc,h₂,he],hφ.comp (by rwa [h₂])⟩

end
end PhaseTwo.Chart
