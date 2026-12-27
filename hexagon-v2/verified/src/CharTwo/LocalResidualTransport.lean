import CharTwo.LocalOperatorTransport
import CharTwo.LocalLawDomain
import CharTwo.LocalRootDimension

/-!
# Invariance of the residual bound under conjugacy and scalar dilation

Changing the square-zero vector by a nonzero scalar leaves its
centralizer quotient unchanged. Conjugation acts by a restricted
isomorphism on the quotient and an algebra isomorphism in cohomology.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {s : G.Smooth} {n m : ℕ} {x : G.lie} {hx : G.rsq x = 0}

abbrev residualLaw (G : AffineGroup K A) (x : G.lie) (hx : G.rsq x = 0) (s : G.Smooth) :
    Law K (G.centralizerQuotient x hx) (G.centralizerOperator x hx).Z :=
  G.model.quotientLaw x (G.model_zero x hx) (G.centralizerBases x hx) (G.stable_image s x hx)

theorem residual_square (s : G.Smooth) (x : G.lie) (hx : G.rsq x = 0)
    (v : (G.centralizerOperator x hx).kernel) :
    (G.residualLaw x hx s).sq ((G.centralizerOperator x hx).inside.mkQ v) =
      (G.centralizerOperator x hx).inside.mkQ
        ⟨G.rsq v.val,by rw [← G.model_rsq];exact G.model.kernel_square x _ v.property⟩ := by
  have h := G.model.residueSq_mk x (G.model_zero x hx) (G.stable_image s x hx) v
  exact h.trans (congrArg _ (Subtype.ext (G.model_rsq _)))

theorem ResidualBound.of_domain (h : (G.residualLaw x hx s).Domain m)
    (hm : Module.finrank K (LinearMap.range (G.model.ad x)) + m ≤ n) : ResidualBound s x hx n := by
  refine ⟨h.1,?_⟩
  have hd : ringKrullDim (G.quotientD x hx s).H = ↑m := h.2
  rw [hd,← Nat.cast_add]
  exact Nat.cast_le.mpr hm

theorem localAd_ad (g : G.Point K) (x y : G.lie) :
    G.model.ad (localAd g x) (localAd g y) = localAd g (G.model.ad x y) := by
  have h := G.model.squareMap_add (localAd g x) (localAd g y)
  rw [← map_add,G.model_rsq,localAd_sq,← G.model_rsq,G.model.squareMap_add,map_add,map_add,
    G.model_rsq,G.model_rsq,G.model_rsq,G.model_rsq,localAd_sq,localAd_sq] at h
  exact (add_left_cancel h).symm

namespace ResidualBound
variable (g : G.Point K) {c : K} (hc : c ≠ 0) {y : G.lie} {hy : G.rsq y = 0}
    (he : y = c • localAd g x)

include hc he

theorem intertwines : (G.centralizerOperator x hx).Intertwines
    (G.centralizerOperator y hy) (localAdEquiv g) c := by
  refine ⟨hc,fun v => ?_⟩
  change G.model.ad y (localAd g v) = c • localAd g (G.model.ad x v)
  rw [he,G.model.ad_symm,map_smul,G.model.ad_symm,localAd_ad]

theorem scaled :
    (G.residualLaw x hx s).Scaled (G.residualLaw y hy s)
      (intertwines (hx := hx) (hy := hy) g hc he).residue.toLinearMap 1 := by
  let t := intertwines (hx := hx) (hy := hy) g hc he
  intro v
  obtain ⟨w,rfl⟩ := (G.centralizerOperator x hx).inside.mkQ_surjective v
  rw [one_smul,LinearEquiv.coe_coe,t.residue_mk,residual_square,residual_square,
    t.residue_mk]
  apply congrArg
  apply Subtype.ext
  exact localAd_sq g w.val

set_option maxHeartbeats 600000 in
theorem move (h : ResidualBound s x hx n) : ResidualBound s y hy n := by
  let t := intertwines (hx := hx) (hy := hy) g hc he
  let f : (G.quotientD y hy s).H ≃ₐ[K] (G.quotientD x hx s).H :=
    (scaled (s := s) (hx := hx) (hy := hy) g hc he).equiv one_ne_zero
  let := h.1
  refine ⟨Function.Injective.isDomain f f.injective,?_⟩
  have hr : Module.finrank K (LinearMap.range (G.model.ad x)) =
      Module.finrank K (LinearMap.range (G.model.ad y)) := t.rank
  have hd : ringKrullDim (G.quotientD y hy s).H = ringKrullDim (G.quotientD x hx s).H :=
    f.toRingEquiv.ringKrullDim
  rw [← hr,hd]
  exact h.2

end ResidualBound
end
end CharTwo.AffineGroup
