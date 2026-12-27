import PhaseTwo.ManuscriptIntervalNatural

/-! # Corollary 9.4. Restricting the invariant chart after identifying ambient coefficients -/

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

open PhaseTwo.Residual MvPolynomial

variable {ι C : Type} [Fintype ι] [CommRing C] [Algebra K C] {m n l : ℕ}

theorem open_product [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [Algebra.FiniteType K T]
    {f : A →ₐ[K] OpenProduct ι m n C} {g : B →ₐ[K] OpenProduct ι m n T}
    (e : S ≃ₐ[K] C) {σ : C →ₐ[K] T} (hσ : σ.comp e.toAlgHom = q)
    (hl : Fintype.card ι + m + n = l) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : g.comp p = (push ι m n σ).comp f)
    (hf : JetAt f (OpenProduct.origin (y.comp σ) ι m n))
    (hg : JetAt g (OpenProduct.origin y ι m n)) (hx : (OpenProduct.origin y ι m n).comp g = x) :
    Restricts p q x y l := by
  let := OpenProduct.finite_type K ι m n C
  let := OpenProduct.finite_type K ι m n T
  let I := ι ⊕ Fin m ⊕ Fin n
  have hi : Fintype.card (ι ⊕ Fin m ⊕ Fin n) = l := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,← Nat.add_assoc,hl]
  have hr : Function.Surjective σ := by
    intro t
    obtain ⟨a,rfl⟩ := hq t
    exact ⟨_,DFunLike.congr_fun hσ a⟩
  let a := mapAlgEquiv I e
  have ha : (mapAlgHom σ).comp a.toAlgHom = mapAlgHom (σ := I) q := by
    change (mapAlgHom σ).comp (mapAlgHom e.toAlgHom) = _
    apply poly_ext
    · intro t
      simp only [AlgHom.comp_apply,mapAlgHom_apply,map_C]
      exact congrArg MvPolynomial.C (DFunLike.congr_fun hσ t)
    intro i
    simp only [AlgHom.comp_apply,mapAlgHom_apply,map_X]
  refine reindex hi hp hq (push_surj ι m n σ hr)
    (.comp (.away _) (.equiv a)) (.away _) he ?_ ?_ hg hx (OpenProduct.origin_embed _ _ _ _)
  · rw [← AlgHom.comp_assoc,push_embed,AlgHom.comp_assoc,ha]
  rw [push_origin]
  exact hf

end
end PhaseTwo.ManuscriptInterval
