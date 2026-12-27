import PhaseTwo.EtaleNeighborhoodOpen
import PhaseTwo.RepDChange

/-! # Étale covers on arbitrary affine base changes -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Etale
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}

variable {D : Type} [CommRing D] [Algebra K D] {p : R →ₐ[K] T}
    {g : T →ₐ[K] D} {q : S →ₐ[K] D}

theorem pullback_lifts (h : Certificate f) (sq : Cartesian f p g q) : Lifts g := by
  intro U V _ _ _ _ z hz hn a v he
  have h₀ : z.comp (a.comp p) = (v.comp q).comp f := by
    rw [← AlgHom.comp_assoc,he,AlgHom.comp_assoc,sq.square,AlgHom.comp_assoc]
  obtain ⟨b,⟨hb,hb'⟩,hb₁⟩ := h.lifts hz hn _ _ h₀
  obtain ⟨w,⟨hw,hw'⟩,hw₁⟩ := sq.lift a b hb'.symm
  refine ⟨w,⟨?_,hw⟩,?_⟩
  · have h₂ : (v.comp g).comp p = (v.comp q).comp f := by
      rw [AlgHom.comp_assoc,sq.square,AlgHom.comp_assoc]
    have hu := sq.lift _ _ h₂
    exact hu.unique ⟨by rw [AlgHom.comp_assoc,hw,he],by rw [AlgHom.comp_assoc,hw',hb]⟩ ⟨rfl,rfl⟩
  rintro d ⟨hd,hd'⟩
  refine hw₁ d ⟨hd',hb₁ _ ⟨?_,?_⟩⟩
  · rw [← AlgHom.comp_assoc,hd]
  rw [AlgHom.comp_assoc,← sq.square,← AlgHom.comp_assoc,hd']

/-- Every base change exists as an actual affine pullback with an étale
covering projection. There are no finiteness or reducedness restrictions
on the base change. -/
theorem pullback (h : Certificate f) (hf : Fppf f.toRingHom) (p : R →ₐ[K] T) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra K D) (g : T →ₐ[K] D) (q : S →ₐ[K] D),
      Cartesian f p g q ∧ Certificate g ∧ Fppf g.toRingHom ∧
      Function.Surjective (PrimeSpectrum.comap g.toRingHom) := by
  obtain ⟨D,_,_,g,q,hg,sq⟩ := Rep.fppf_square hf p
  exact ⟨D,_,_,g,q,sq,⟨hg.presentation,pullback_lifts h sq⟩,hg,fppf_spectrum hg⟩


end
end PhaseTwo.EtaleNeighborhood
