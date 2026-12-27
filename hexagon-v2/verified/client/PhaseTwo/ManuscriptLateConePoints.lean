import PhaseTwo.ManuscriptLateConeSquares
import CharTwo.VertexSymmetricPolynomial

/-! # Corollary on translations, the additive Frobenius kernel

A Lie point over a test algebra R is specified by its linear coordinates,
that is, a K-linear map from the dual Lie algebra to R. We exhibit
the equations of the first Frobenius kernel of the additive Lie kernel
and recover a translation parameter from any two points of one fiber.
-/
namespace PhaseTwo.ManuscriptLate.ConeDescent
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

/-- R-valued points of the first Frobenius kernel of the additive Lie
kernel, in linear coordinates. -/
def KernelOne (π : L.Hom G) (w : Module.Dual K L.lie →ₗ[K] R) : Prop :=
  (∀ f : Module.Dual K G.lie, w (f.comp π.tangent) = 0) ∧
  ∀ f : Module.Dual K L.lie, (w f)^2 = 0

theorem KernelOne.coordinates {w : Module.Dual K L.lie →ₗ[K] R} (hw : KernelOne π w)
    {ι : Type} [Fintype ι] (b : Module.Basis ι K L.lie) :
    ∃ z : ι → L.lie, (∀ i, π.tangent (z i) = 0) ∧
      ∀ f, w f = ∑ i, w (b.coord i) * algebraMap K R (f (z i)) := by
  classical
  obtain ⟨s,hs⟩ := section_exists π
  let P := LinearMap.id - s.comp π.tangent
  refine ⟨fun i => P (b i),fun i => ?_,fun f => ?_⟩
  · change π.tangent (b i - s (π.tangent (b i))) = 0
    rw [map_sub,hs,sub_self]
  have he : f - (f.comp s).comp π.tangent = ∑ i, f (P (b i)) • b.coord i := by
    apply b.ext
    intro i
    simp [LinearMap.sum_apply,Module.Basis.coord_apply,Finsupp.single_apply,P]
  have hh := congrArg w he
  rw [map_sub,hw.1,sub_zero,map_sum] at hh
  exact hh.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul,Algebra.smul_def,mul_comm])

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

def values (x : L.Cone →ₐ[K] R) : Module.Dual K L.lie →ₗ[K] R :=
  (x.comp L.polyD.restrict).toLinearMap.comp L.polynomialModel.linear

theorem values_apply (x : L.Cone →ₐ[K] R) (f : Module.Dual K L.lie) :
    values x f = x (L.polyD.restrict (L.model.linear f)) := rfl

theorem values_ext {x y : L.Cone →ₐ[K] R} (he : values x = values y) : x = y := by
  have h : x.comp L.polyD.restrict = y.comp L.polyD.restrict :=
    L.polynomialModel.hom_ext fun f => LinearMap.congr_fun he f
  apply AlgHom.ext
  intro b
  obtain ⟨p,rfl⟩ := L.polyD.restrict_surjective b
  exact DFunLike.congr_fun h p

theorem values_pull (π : L.Hom G) (x : L.Cone →ₐ[K] R) (f : Module.Dual K G.lie) :
    values (x.comp π.pullN) f = values x (f.comp π.tangent) := by
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective f
  have he : (G.jetCovector a).comp π.tangent = L.jetCovector (π.pull a) :=
    LinearMap.ext fun v => π.tangent_apply v a
  rw [he,values_apply,AlgHom.comp_apply,Hom.pullN_restrict,← G.linearJet_apply,
    Hom.pullQ_linearJet]
  rfl

theorem values_map (u : R →ₐ[K] S) (x : L.Cone →ₐ[K] R) (f : Module.Dual K L.lie) :
    values (u.comp x) f = u (values x f) := rfl

theorem values_point (R : Type) [CommRing R] [Algebra K R] {x : L.lie} (hx : L.rsq x = 0)
    (f : Module.Dual K L.lie) :
    values ((Algebra.ofId K R).comp (coneEval x hx)) f = algebraMap K R (f x) := by
  rw [values_apply,AlgHom.comp_apply,coneEval_poly,Restricted.atVector_linear]
  rfl

theorem projection {x y : L.Cone →ₐ[K] R} (h : KernelOne π (values x - values y)) :
    x.comp π.pullN = y.comp π.pullN := by
  apply values_ext
  apply LinearMap.ext
  intro f
  rw [values_pull,values_pull]
  exact sub_eq_zero.mp (h.1 f)

theorem difference [IsAlgClosed K] (red : L.Reductive) (hπ : CentralIsogeny π)
    {x y : L.Cone →ₐ[K] R} (he : x.comp π.pullN = y.comp π.pullN) :
    KernelOne π (values x - values y) := by
  constructor
  · intro f
    rw [LinearMap.sub_apply,← values_pull,← values_pull,he,sub_self]
  intro f
  obtain ⟨b,hb⟩ := squares red hπ (L.polyD.restrict (L.model.linear f))
  change π.pullN b = _ at hb
  have h : x (π.pullN b) = y (π.pullN b) := DFunLike.congr_fun he b
  rw [hb,map_pow,map_pow] at h
  rw [LinearMap.sub_apply,values_apply,values_apply,sub_eq_add_neg,
    AffineGroup.add_sq K,neg_sq,h,twice K]

theorem unique_translation [IsAlgClosed K] (red : L.Reductive) (hπ : CentralIsogeny π)
    {x y : L.Cone →ₐ[K] R} (he : x.comp π.pullN = y.comp π.pullN) :
    ∃! w, KernelOne π w ∧ values x = w + values y := by
  refine ⟨_,⟨difference red hπ he,(sub_add_cancel _ _).symm⟩,?_⟩
  exact fun _ h => (sub_eq_iff_eq_add.mpr h.2).symm

end
end PhaseTwo.ManuscriptLate.ConeDescent
