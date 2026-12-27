import PhaseTwo.ManuscriptLateMixedDual
import PhaseTwo.ManuscriptEarlyProjectiveDescent

/-! # Corollary 12.5, finite free transfer for the cone factors -/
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
variable {ι : Type} [Algebra R S] [IsScalarTower K R S]

def change (T : Type) [CommRing T] [Algebra K T] :
    (S ⊗[K] T) ≃+* ((R ⊗[K] T) ⊗[R] S) :=
  (Algebra.TensorProduct.cancelBaseChange K R R S T).symm.toRingEquiv.trans
    (Algebra.TensorProduct.comm R _ _).toRingEquiv

theorem Stable.up [Fintype ι] (h : Stable K R) (b : Module.Basis ι R S) (p : S →ₗ[R] R)
    (hp : Function.Bijective (Coind.adjoint (A := S) p)) : Stable K S := by
  intro T _ _ _ ht
  exact gorenstein_equiv (change (R := R) T) (trace_base_change b p hp (h T ht))

theorem Stable.down [Algebra.FiniteType K R] (h : Stable K S) (b : Module.Basis ι R S)
    (i : ι) : Stable K R := by
  intro T _ _ _ ht
  let u := b.baseChange (R ⊗[K] T)
  let := Module.Free.of_basis u
  let := Algebra.FiniteType.isNoetherianRing K (R ⊗[K] T)
  refine Manuscript.Descent.gorenstein_of_split_projective
    ((u.coord i).comp (LinearMap.mulRight _ (u i))) ?_
    (gorenstein_equiv (change (R := R) (K := K) T).symm (h T ht))
  change u.coord i (1 * u i) = 1
  simp [Module.Basis.coord_apply]

open CharTwo.Vertex.Free MvPolynomial

theorem presentation {H : ℤ → C → Prop} {J : Increasing K R} {d : ℕ} {σ I : Type}
    [Fintype σ] [Fintype I] {w : I → ℕ} {r : σ → C} {g : I → C} [IsDomain C]
    (E : Transfer.Height K J H) (G : Vertex.Regular.Grading (algebraMap K C) H)
    (P : Presentation K H d w r g) (hw : Symmetric w) : Stable K R := by
  let := Transfer.Associated.domain E.equiv E.bottom
  obtain ⟨s,u,U⟩ := E.lifts P
  let Q := U.presentation P G
  let := (aeval (R := K) s).toRingHom.toAlgebra
  let : IsScalarTower K (Poly σ K) R :=
    IsScalarTower.of_algebraMap_eq fun a => ((aeval (R := K) s).commutes a).symm
  have hm (f : Poly σ K) : algebraMap (Poly σ K) R f = aeval s f := rfl
  obtain ⟨b,τ,ht⟩ := hw
  exact (Stable.poly σ).up (Q.moduleBasis hm) (Q.linearCoord hm b)
    (Q.adjoint_of_surjective hm (U.pairing_surjective P G ht))

theorem height {H : ℤ → C → Prop} {J : Increasing K R}
    [IsDomain C] [IsAlgClosed K] [Algebra.FiniteType K C]
    (E : Transfer.Height K J H) (G : Vertex.Regular.Grading (algebraMap K C) H)
    (hc : Connected K H) (hs : BoundedPairing K H) : Stable K R := by
  obtain ⟨d,σ,I,hσ,hI,w,r,g,P,hw⟩ := bounded_presentation G hc hs
  exact presentation E G P hw

end
end PhaseTwo.ManuscriptLate.Mixed
