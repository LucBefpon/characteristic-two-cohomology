import PhaseTwo.RootFieldCoefficients

/-! # Descent of a root homomorphism over arbitrary test algebras -/
namespace PhaseTwo.RootField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]

theorem polynomial_lift (P : A →ₐ[K] L[X])
    (h : ∀ n x, (P x).coeff n ∈ (algebraMap K L).range) :
    ∃ q : A →ₐ[K] K[X], ∀ x, (q x).map (algebraMap K L) = P x := by
  let i := mapRingHom (algebraMap K L)
  have hi : Function.Injective i := Polynomial.map_injective _ (algebraMap K L).injective
  have hr (x : A) : ∃ p, i p = P x := (mem_map_range _).mpr fun n => h n x
  choose f hf using hr
  have he (c : K) : i (algebraMap K K[X] c) = algebraMap K L[X] c := by
    rw [Polynomial.algebraMap_eq,Polynomial.algebraMap_apply]
    change (C c).map (algebraMap K L) = C (algebraMap K L c)
    rw [Polynomial.map_C]
  exact ⟨{ toFun := f
           map_one' := hi (by rw [hf,map_one,map_one])
           map_mul' := fun x y => hi (by rw [hf,map_mul,map_mul,hf,hf])
           map_zero' := hi (by rw [hf,map_zero,map_zero])
           map_add' := fun x y => hi (by rw [hf,map_add,map_add,hf,hf])
           commutes' := fun c => hi (by rw [hf,P.commutes,he]) },hf⟩

variable [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    {a : F.P} {P : (G.extendField L).Point L[X]} (h : Path.Scaled F a P)

include hs h in
theorem hom (d : F.Data) (hr : d.RootRank) (hd : d.NoDouble) (ha : a ∈ d.signedRoots)
    (h₁ : ∀ x : A, (P.eval ((1 : L) ⊗ₜ[K] x)).coeff 1 ∈ (algebraMap K L).range) :
    ∃! φ : (additiveLine K).Hom G,
      ∀ x : A, (φ.pull x).map (algebraMap K L) = P.eval ((1 : L) ⊗ₜ[K] x) := by
  obtain ⟨q,hq⟩ := polynomial_lift (G.restrictPoint L L[X] P).eval (coefficients hs h d hr hd ha h₁)
  let ψ := pathHom P (h.add hr.support hd ha)
  obtain ⟨φ,hφ⟩ := LineField.descends (ψ := ψ) hq
  refine ⟨φ,by intro x; rw [hφ]; exact hq x,fun v hv => Hom.ext (AlgHom.ext fun x => ?_)⟩
  rw [hφ]
  exact Polynomial.map_injective _ (algebraMap K L).injective ((hv x).trans (hq x).symm)

end
end PhaseTwo.RootField

