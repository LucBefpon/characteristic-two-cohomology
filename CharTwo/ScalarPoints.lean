import CharTwo.ScalarReduced
import CharTwo.ScalarCone
import CharTwo.ScalarInvolution

/-!
# Point tests on both reduced schemes over the ground field

The two maps into the extended reductions are always injective. Families
of geometric points detecting functions on those schemes therefore
detect functions on the original reductions. To prove the factorization
criterion it suffices to compare ordinary coordinates on involutions,
or linear jet coordinates on the cone.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] {ι : Type*}
    {R S : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    [CommRing S] [Algebra L S] [IsReduced S]

theorem scalarI_injective : Function.Injective (G.scalarI L) :=
  (Scalar.Extends.original K L A).reduction_injective (G.extendField_equations L)

def scalarIPoint (p : (G.extendField L).Involutions →ₐ[L] R) : G.Involutions →ₐ[K] R :=
  (Scalar.Extends.original K L A).reductionPoint (G.extendField_equations L) p

theorem scalarIPoint_apply (p : (G.extendField L).Involutions →ₐ[L] R) (x : G.Involutions) :
    G.scalarIPoint L p x = p (G.scalarI L x) := rfl

theorem scalarI_dense (p : ι → (G.extendField L).Involutions →ₐ[L] L)
    (hd : ∀ x, (∀ i, p i x = 0) → x = 0) :
    ∀ x, (∀ i, G.scalarIPoint L (p i) x = 0) → x = 0 :=
  (Scalar.Extends.original K L A).reduction_dense (G.extendField_equations L) p hd

omit [IsScalarTower K L R] in
theorem scalarI_factors (p : (G.extendField L).Involutions →ₐ[L] L) (g : L →ₐ[K] R)
    (q : (G.extendField L).Involutions →ₐ[L] S) (u : S →ₐ[L] R)
    (hp : ∀ a : A, u (q (Inversion.restrict (G.extendField L).σ ((1 : L) ⊗ₜ[K] a))) =
      g (p (Inversion.restrict (G.extendField L).σ ((1 : L) ⊗ₜ[K] a)))) :
    Scalar.Factors g (G.scalarIPoint L p) :=
  (Scalar.Extends.original K L A).reduction_factors (G.extendField_equations L) p g q u hp

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] (s : G.Smooth)

theorem scalarCone_injective : Function.Injective (G.scalarCone L s) :=
  (G.scalarQ_extends L s).reduction_injective ((G.scalarQ_extends L s).equations _ _ (G.scalarQ_d L s))

def scalarConePoint (p : (G.extendField L).Cone →ₐ[L] R) : G.Cone →ₐ[K] R :=
  (G.scalarQ_extends L s).reductionPoint ((G.scalarQ_extends L s).equations _ _ (G.scalarQ_d L s)) p

theorem scalarConePoint_apply (p : (G.extendField L).Cone →ₐ[L] R) (x : G.Cone) :
    G.scalarConePoint L s p x = p (G.scalarCone L s x) := rfl

theorem scalarCone_dense (p : ι → (G.extendField L).Cone →ₐ[L] L)
    (hd : ∀ x, (∀ i, p i x = 0) → x = 0) :
    ∀ x, (∀ i, G.scalarConePoint L s (p i) x = 0) → x = 0 :=
  (G.scalarQ_extends L s).reduction_dense
    ((G.scalarQ_extends L s).equations _ _ (G.scalarQ_d L s)) p hd

theorem scalarCone_factors (p : (G.extendField L).Cone →ₐ[L] L) (g : L →ₐ[K] R)
    (q : (G.extendField L).Cone →ₐ[L] S) (u : S →ₐ[L] R)
    (hp : ∀ a : A, u (q ((G.extendField L).polyD.restrict
        ((G.extendField L).linearJet ((1 : L) ⊗ₜ[K] a)))) =
      g (p ((G.extendField L).polyD.restrict ((G.extendField L).linearJet ((1 : L) ⊗ₜ[K] a))))) :
    Scalar.Factors g (G.scalarConePoint L s p) := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he : (u.restrictScalars K).comp ((G.scalarConePoint L s q).comp G.polyD.restrict) =
      g.comp ((G.scalarConePoint L s p).comp G.polyD.restrict) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,G.scalarConePoint_apply,G.scalarCone_restrict,G.scalarQ_X]
    exact hp (G.coordLift i)
  refine ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    G.scalarConePoint L s q,u,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := G.polyD.restrict_surjective x
  exact DFunLike.congr_fun he a

end
end CharTwo.AffineGroup
