import PhaseTwo.ManuscriptIntervalEquiv

/-! # Corollary 9.4. Changing markings or a presentation of the ambient coordinate rings -/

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

open MvPolynomial

theorem change_poly {I : Type} (a : S ≃ₐ[K] A) (b : T ≃ₐ[K] B)
    (he : b.toAlgHom.comp q = p.comp a.toAlgHom) :
    (mapAlgEquiv I b).toAlgHom.comp (mapAlgHom q) =
      (mapAlgHom p).comp (mapAlgEquiv I a).toAlgHom := by
  change (mapAlgHom b.toAlgHom).comp (mapAlgHom q) =
    (mapAlgHom (σ := I) p).comp (mapAlgHom a.toAlgHom)
  apply poly_ext
  · intro z
    simp only [AlgHom.comp_apply,mapAlgHom_apply,map_C]
    exact congrArg C (DFunLike.congr_fun he z)
  intro i
  simp only [AlgHom.comp_apply,mapAlgHom_apply,map_X]

variable {A' B' S' T' : Type} [CommRing A'] [Algebra K A'] [CommRing B'] [Algebra K B']
    [CommRing S'] [Algebra K S'] [CommRing T'] [Algebra K T']
    {p' : A' →ₐ[K] B'} {q' : S' →ₐ[K] T'} {n : ℕ} {x' : B' →ₐ[K] K} {y' : T' →ₐ[K] K}

theorem Restricts.change [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (h : Restricts p q x y n)
    (a : A' ≃ₐ[K] A) (b : B' ≃ₐ[K] B) (s : S' ≃ₐ[K] S) (t : T' ≃ₐ[K] T)
    (he : b.toAlgHom.comp p' = p.comp a.toAlgHom)
    (he' : t.toAlgHom.comp q' = q.comp s.toAlgHom) (hx : x.comp b.toAlgHom = x')
    (hy : y.comp t.toAlgHom = y') : Restricts p' q' x' y' n := by
  obtain ⟨hp,hq,U,V,_,_,_,_,j,k,r,f,g,v,hj,hk,hjk,hf,hg,hfg,hx₀,hy₀⟩ := h
  have h₁ := change_poly (I := Fin n) s t he'
  refine ⟨change_surjective a b he hp,change_surjective _ _ h₁ hq,U,V,_,_,_,_,
    _,_,r,_,_,v,.comp hj (.equiv _),.comp hk (.equiv _),change_cartesian _ _ h₁ hjk,
    change_certificate a hf,change_certificate b hg,change_cartesian a b he hfg,?_,?_⟩
  · rw [← AlgHom.comp_assoc,hx₀,hx]
  rw [← AlgHom.comp_assoc,hy₀,← hy]
  exact Rep.origin_map _ _ _

end
end PhaseTwo.ManuscriptInterval
