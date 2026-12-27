import PhaseTwo.ManuscriptIntervalProduct

/-! # Corollary 9.4. Transporting both rows of a pullback through compatible equivalences -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

theorem change_cartesian (e : S ≃ₐ[K] A) (i : T ≃ₐ[K] B)
    (he : i.toAlgHom.comp q = p.comp e.toAlgHom) (h : Cartesian f p g r) :
    Cartesian (f.comp e.toAlgHom) q (g.comp i.toAlgHom) r := by
  refine ⟨by rw [AlgHom.comp_assoc,he,← AlgHom.comp_assoc,h.square,AlgHom.comp_assoc],?_⟩
  intro W _ _ a b hab
  have he' : (a.comp i.symm.toAlgHom).comp p = b.comp f := by
    apply AlgHom.ext
    intro t
    obtain ⟨u,rfl⟩ := e.surjective t
    change a (i.symm ((p.comp e.toAlgHom) u)) = b (f (e u))
    rw [← he,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,i.symm_apply_apply]
    exact DFunLike.congr_fun hab u
  obtain ⟨c,⟨hc,hc'⟩,hu⟩ := h.lift _ _ he'
  refine ⟨c,⟨?_,hc'⟩,?_⟩
  · rw [← AlgHom.comp_assoc,hc]
    exact AlgHom.ext fun u => congrArg a (i.symm_apply_apply u)
  rintro d ⟨hd,hd'⟩
  refine hu d ⟨?_,hd'⟩
  apply AlgHom.ext
  intro t
  obtain ⟨u,rfl⟩ := i.surjective t
  exact (DFunLike.congr_fun hd u).trans (congrArg a (i.symm_apply_apply u).symm)

theorem change_surjective (e : S ≃ₐ[K] A) (i : T ≃ₐ[K] B)
    (he : i.toAlgHom.comp q = p.comp e.toAlgHom) (hp : Function.Surjective p) :
    Function.Surjective q := by
  intro y
  obtain ⟨a,ha⟩ := hp (i y)
  obtain ⟨s,rfl⟩ := e.surjective a
  exact ⟨s,i.injective ((DFunLike.congr_fun he s).trans ha)⟩

theorem change_certificate [Algebra.FiniteType K A] (e : S ≃ₐ[K] A) (h : Certificate f) :
    Certificate (f.comp e.toAlgHom) := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K A U := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let := h.presentation
  let := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A)
    (inferInstance : Algebra.FiniteType A U)
  let := Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  apply Lifts.certificate
  refine Lifts.comp h.lifts ?_
  intro D E _ _ _ _ z hz hn a b he
  refine ⟨a.comp e.symm.toAlgHom,⟨?_,AlgHom.ext fun s => congrArg a (e.symm_apply_apply s)⟩,?_⟩
  · rw [← AlgHom.comp_assoc,he]
    exact AlgHom.ext fun t => congrArg b (e.apply_symm_apply t)
  rintro c ⟨_,hc⟩
  rw [← hc]
  exact AlgHom.ext fun t => congrArg c (e.apply_symm_apply t).symm

end
end PhaseTwo.ManuscriptInterval
