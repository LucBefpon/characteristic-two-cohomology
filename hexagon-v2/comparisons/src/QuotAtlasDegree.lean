import QuotAtlasRank
import QuotAtlasTrivial

/-! Genuine defect at y and the degree of the canonical map of
fraction fields, together with its pointed fibre and product. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D n : ℕ}

def OriginalDegree [CharP K 2] (Y : G.AlgebraAction B) (y : B →ₐ[K] K)
    (j : R →ₐ[K] A) (n : ℕ) : Prop :=
  FibreConclusion Y y j n ∧
  ∃ (D : ℕ) (_ : IsDomain B) (_ : IsDomain R),
    ringKrullDim B = D ∧ ringKrullDim R = D ∧
    Module.finrank K (Y.orbitDifferential y).range + n = D ∧
    ∃! σ : B →ₐ[K] R, j.comp σ = Y.orbitAt y ∧
      ∃ inj : Function.Injective σ, Degree.degree σ.toRingHom inj = 2 ^ n

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem root_degree (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (hr : Module.finrank K (Y.orbitDifferential z).range + n = D) :
    OriginalDegree Y y (Y.orbitRoot y f red.smooth) n := by
  let := row.domain
  let := source_domain red row
  have dim := (row.squareRoot red.smooth).toRingEquiv.ringKrullDim.trans row.right_dimension
  have hp := ordinary_pull row red.smooth e
  refine ⟨root_fibre red e row Z hf he hr,D,row.domain,source_domain red row,row.dimension,
    dim,by rw [←translated_rank e]; exact hr,ordinary row red.smooth,⟨hp,
      ordinary_injective row red.smooth,ordinary_degree red row hr⟩,?_⟩
  intro φ hφ
  exact AlgHom.ext fun b => root_injective red.smooth e row (DFunLike.congr_fun
    (hφ.1.trans hp.symm) b)

#print axioms root_degree

end
end QuotAtlas
