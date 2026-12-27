import RealizationToral
import RealizationQuadratic

/-! # Ordinary root spaces are lines

The Gauss identity bounds the orbit polynomial of a reflected root
vector by degree two. Its middle coefficient is toral. Translating
that coefficient by the positive parameter displaces it by twice the
original vector, which therefore lies on the parameter's tangent line.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Polynomial Realization
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {a : D.P} {v : H.lie}

namespace Pin
variable (p : Pin E a)

/-- The linear coefficient of the reflected vector's positive orbit. -/
def between (v : H.lie) : H.lie :=
  localAd (p.plus.u 1) (localAd p.n v) - localAd p.n v - v

section
variable [Infinite L] (g : Geometry E) (ha : a ∈ E.roots) (hv : D.T.Weight a v)
include g ha hv

theorem quadraticOrbit (t : L) :
    localAd (p.plus.u t) (localAd p.n v) =
      localAd p.n v + t • p.between v + t^2 • v := by
  apply Subtype.ext
  apply Dual.ext
  intro x
  let ℓ := H.jetCovector x
  have hℓ (u : H.Point L) (y : H.lie) : u.eval (ad_function y x) = ℓ (localAd u y) :=
    ad_function_eval y x u
  obtain ⟨f,hf⟩ := p.minus.regular (ad_function v x)
  obtain ⟨q,hq⟩ := p.plus.regular (ad_function (localAd p.n v) x)
  have h (z : Lˣ) : f.eval (z : L) = (z : L)^2 * q.eval (↑(z⁻¹) : L) := by
    rw [hf,hq,hℓ,hℓ,p.gauss,localAd_mul,parameterFixed g ha p.plus hv,
      localAd_mul,hv,character_pair,(E.reflection _ ha).1,zpow_ofNat,
      Units.val_pow_eq_pow_val,map_smul,map_smul,smul_eq_mul,localAd_mul]
  have ht := gaussQuadratic h t
  simp only [hq,hf,hℓ,p.plus.zero,p.minus.zero,localAd_one] at ht
  change ℓ (localAd (p.plus.u t) (localAd p.n v)) =
    ℓ (localAd p.n v + t • p.between v + t^2 • v)
  rw [map_add,map_add,map_smul,map_smul,between,map_sub,map_sub,smul_eq_mul,smul_eq_mul]
  exact ht

theorem betweenZero : D.T.Weight 0 (p.between v) := by
  have hw := p.implements.adjoint hv
  rw [E.reflection_neg _ ha] at hw
  intro t
  let c := character a t
  have hc : (↑(c⁻¹) : L) * (c : L) = 1 := c.inv_val
  have he : D.T.τ t * p.plus.u 1 = p.plus.u (c : L) * D.T.τ t := by
    have h := p.plus.scales t 1
    rw [mul_one] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  rw [character_zero,Units.val_one,one_smul]
  conv_lhs => rw [between,map_sub,map_sub,← localAd_mul,he,localAd_mul,hw,hv,character_neg,
    map_smul,p.quadraticOrbit g ha hv]
  change (↑(c⁻¹) : L) • (localAd p.n v + (c : L) • p.between v + (c : L)^2 • v)
    - (↑(c⁻¹) : L) • localAd p.n v - (c : L) • v = _
  rw [smul_add,smul_add,smul_smul,hc,one_smul,smul_smul,pow_two,← mul_assoc,hc,one_mul]
  abel

theorem betweenTranslate :
    localAd (p.plus.u 1) (p.between v) - p.between v = (2 : L) • v := by
  have hm := p.quadraticOrbit g ha hv (-1)
  have hh := congrArg (localAd (p.plus.u 1)) hm
  rw [← localAd_mul,← p.plus.add,add_neg_cancel,p.plus.zero,localAd_one,
    neg_one_smul,neg_sq,one_pow,one_smul,map_add,map_add,map_neg,
    parameterFixed g ha p.plus hv,p.quadraticOrbit g ha hv 1,
    one_pow,one_smul,one_smul] at hh
  rw [two_smul]
  exact sub_eq_iff_eq_add.mpr (by
    apply sub_eq_zero.mp
    have he := sub_eq_zero.mpr hh
    convert he using 1
    abel)

end

theorem spans [Infinite L] [CharZero L] (g : Geometry E) (ha : a ∈ E.roots) (hv : D.T.Weight a v) :
    ∃ c : L, v = c • Forms.Parameter.vector p.plus := by
  have ht := toralDisplacement p.plus (g.central _ (p.betweenZero g ha hv))
  rw [p.betweenTranslate g ha hv] at ht
  refine ⟨(2 : L)⁻¹ * (-D.T.dChar a (p.between v)),?_⟩
  rw [← smul_smul,← ht,inv_smul_smul₀ two_ne_zero]

end Pin

#print axioms Pin.quadraticOrbit
#print axioms Pin.spans

end PhaseTwo.Manuscript.Forms
