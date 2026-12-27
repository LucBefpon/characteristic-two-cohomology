import PhaseTwo.ManuscriptLateMixedCones

/-! # Corollary 12.5, Gorensteinness under products of the indicated presentations -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.Vertex CharTwo.Vertex.Injective
attribute [local instance] tensor_finiteType

def Base (K S : Type) [Field K] [CommRing S] [Algebra K S] : Prop :=
  ∀ (σ : Type) [Fintype σ], Gorenstein (MvPolynomial σ K ⊗[K] S)

def Stable (K R : Type) [Field K] [CommRing R] [Algebra K R] : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] [Algebra.FiniteType K S],
    Base K S → Gorenstein (R ⊗[K] S)

theorem Stable.field : Stable K K := by
  intro T _ _ _ h
  have e := (MvPolynomial.isEmptyAlgEquiv K PEmpty)
  exact gorenstein_equiv (Algebra.TensorProduct.congr e.symm
    (AlgEquiv.refl (R := K) (A₁ := T))).toRingEquiv (h PEmpty)

theorem Stable.poly (σ : Type) [Fintype σ] : Stable K (MvPolynomial σ K) :=
  fun _ _ _ _ h => h σ

theorem Stable.gor (h : Stable K R) : Gorenstein R := by
  refine gorenstein_equiv (Algebra.TensorProduct.rid K R R).symm.toRingEquiv (h K ?_)
  intro σ _
  exact gorenstein_equiv (Algebra.TensorProduct.rid K K (MvPolynomial σ K)).toRingEquiv
    ⟨inferInstance,_,Injective.polynomial K σ (MvPolynomial σ K)⟩

theorem Stable.of_iso (e : R ≃ₐ[K] S) (h : Stable K S) : Stable K R := by
  intro T _ _ _ ht
  exact gorenstein_equiv (Algebra.TensorProduct.congr e
    (AlgEquiv.refl (R := K) (A₁ := T))).toRingEquiv (h T ht)

theorem Base.poly (h : Base K S) (σ : Type) [Fintype σ] :
    Base K (MvPolynomial σ K ⊗[K] S) := by
  intro τ _
  let e := ((MvPolynomial.algebraTensorAlgEquiv K (MvPolynomial τ K)
    (σ := σ)).restrictScalars K).trans (MvPolynomial.sumAlgEquiv K σ τ).symm
  exact gorenstein_equiv ((Algebra.TensorProduct.assoc K K K (MvPolynomial τ K)
    (MvPolynomial σ K) S).symm.trans (Algebra.TensorProduct.congr e
    (AlgEquiv.refl (R := K) (A₁ := S)))).toRingEquiv (h (σ ⊕ τ))

theorem Stable.prod [Algebra.FiniteType K S] (h : Stable K R) (g : Stable K S) :
    Stable K (R ⊗[K] S) := by
  intro T _ _ _ ht
  refine gorenstein_equiv (Algebra.TensorProduct.assoc K K K _ _ _).toRingEquiv (h _ ?_)
  intro σ _
  exact gorenstein_equiv (Algebra.TensorProduct.leftComm K _ _ _).toRingEquiv
    (g _ (ht.poly σ))

end
end PhaseTwo.ManuscriptLate.Mixed
