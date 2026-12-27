import CharTwo.SymbolJetDensity
import CharTwo.Conjugation

/-!
# Density of the conjugates of an open part of a subgroup

A surjective differential of conjugation at one point suffices. For
each tangent vector, use arbitrarily long jets in both factors and
translate the output by the inverse of the chosen point. The argument
works over a connected closed subgroup of a smooth ambient group.
-/
namespace CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing R] [Algebra K R] {H D : Subgroup (G.Point K)} {x y : G.Point R}
    {t : G.Point K} {z b : A}

theorem InSubgroup.product (hx : InSubgroup D x) (hy : InSubgroup H y)
    (u : A ⊗[K] A) (hu : ∀ d ∈ D, ∀ h ∈ H, productMap d.eval h.eval u = 0) :
    productMap x.eval y.eval u = 0 := by
  let f := TensorProduct.map x.eval.toLinearMap y.eval.toLinearMap
  have he (a : A ⊗[K] A) :
      productMap x.eval y.eval a = productMap (AlgHom.id K R) (AlgHom.id K R) (f a) := by
    induction a using TensorProduct.inductionOn with
    | add a s ha hs => rw [map_add,map_add,map_add,ha,hs]
    | tmul a b =>
      rw [productMap_apply_tmul,show f = _ from rfl,TensorProduct.map_tmul,productMap_apply_tmul]
      rfl
  rw [he]
  suffices f u = 0 by rw [this,map_zero]
  apply slice_ext
  intro l
  rw [map_zero]
  have he₁ (a : A ⊗[K] A) : slice l (f a) = y.eval (slice (l.comp x.eval.toLinearMap) a) := by
    induction a using TensorProduct.inductionOn with
    | add a s ha hs => rw [map_add,map_add,map_add,map_add,ha,hs]
    | tmul a b =>
      rw [show f = _ from rfl,TensorProduct.map_tmul,slice_tmul,slice_tmul,map_smul]
      rfl
  rw [he₁]
  apply hy
  intro g hg
  have he₂ (a : A ⊗[K] A) : g.eval (slice (l.comp x.eval.toLinearMap) a) =
      l (x.eval (productMap (AlgHom.id K A) (base A g).eval a)) := by
    induction a using TensorProduct.inductionOn with
    | add a s ha hs => rw [map_add,map_add,map_add,map_add,map_add,ha,hs]
    | tmul a b =>
      rw [slice_tmul,map_smul,productMap_apply_tmul,AlgHom.id_apply]
      change l (x.eval a) • g.eval b = l (x.eval (a * algebraMap K A (g.eval b)))
      rw [mul_comm a,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [he₂,hx,map_zero]
  intro d hd
  rw [← hu _ hd _ hg]
  clear hu
  induction u using TensorProduct.inductionOn with
  | add a s ha hs => rw [map_add,map_add,map_add,ha,hs]
  | tmul a b =>
    rw [productMap_apply_tmul,productMap_apply_tmul,map_mul,AlgHom.id_apply]
    change d.eval a * d.eval (algebraMap K A (g.eval b)) = _
    rw [AlgHom.commutes,Algebra.algebraMap_self_apply]

theorem InSubgroup.conjugation (hx : InSubgroup D x) (hy : InSubgroup H y)
    (hz : ∀ h ∈ H, ∀ d ∈ D, (h⁻¹*d*h).eval z = 0) : (y⁻¹*x*y).eval z = 0 := by
  rw [← G.conjugation_eval x.eval y]
  apply hx.product hy
  intro d hd h hh
  have he := hz h hh d hd
  rw [← G.conjugation_eval d.eval h] at he
  exact he

theorem InSubgroup.base_mem (ht : t ∈ D) : InSubgroup D (base R t) := by
  intro a ha
  change algebraMap K R (t.eval a) = 0
  rw [ha _ ht,map_zero]

def conjugatesOf (H : Subgroup (G.Point K)) (S : Set (G.Point K)) : Set (G.Point K) :=
  {g | ∃ h ∈ H, ∃ d ∈ S, h⁻¹*d*h = g}

def conjugatePatch (H D : Subgroup (G.Point K)) (b : A) : Set (G.Point K) :=
  conjugatesOf H {d | d ∈ D ∧ d.eval b ≠ 0}

def HitsTangent (H D : Subgroup (G.Point K)) (t : G.Point K) : Prop :=
  ∀ v ∈ subgroupLie H, ∃ w ∈ subgroupLie H, ∃ u ∈ subgroupLie D, w+u+localAd t w = v

theorem conjugatePatch_subset (hd : D ≤ H) (b : A) :
    conjugatePatch H D b ⊆ (H : Set (G.Point K)) := by
  rintro _ ⟨h,hh,d,⟨hd',_⟩,rfl⟩
  exact H.mul_mem (H.mul_mem (H.inv_mem hh) (hd hd')) hh

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem conjugatePatch_dense (s : G.Smooth)
    (hc : G.Connected (H : Set (G.Point K))) (hd : G.Connected (D : Set (G.Point K)))
    (hle : D ≤ H) (ht : t ∈ D) (hb : t.eval b ≠ 0) (htan : HitsTangent H D t)
    (hz : ∀ g ∈ conjugatePatch H D b, g.eval z = 0) : ∀ g ∈ H, g.eval z = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  have hzero (h) (hh : h ∈ H) (d) (hD : d ∈ D) : (h⁻¹*d*h).eval z = 0 := by
    have hp : b * (conjugate h).pull z ∈ vanishIdeal (D : Set (G.Point K)) := by
      intro x hx
      rw [map_mul,← Hom.point_eval,conjugate_at]
      by_cases he : x.eval b = 0
      · rw [he,zero_mul]
      rw [hz _ ⟨h,hh,x,⟨hx,he⟩,rfl⟩,mul_zero]
    rw [← conjugate_at,Hom.point_eval]
    exact (hd.prime.mem_or_mem hp).resolve_left (fun h => hb (h _ ht)) d hD
  have hv : JetVanishing H (G.regularR t z) := by
    intro v hv n hn
    obtain ⟨w,hw,u,hu,rfl⟩ := htan v hv
    obtain ⟨p,hp,hp'⟩ := hc.jet hw n hn
    obtain ⟨q,hq,hq'⟩ := hd.jet hu n hn
    let T := base (Symbol.Jets.Trunc K n) t
    have hT : InSubgroup D T := InSubgroup.base_mem ht
    have hH : InSubgroup H T := fun a ha => hT a (fun x hx => ha x (hle hx))
    have hqH : InSubgroup H q := fun a ha => hq a (fun x hx => ha x (hle hx))
    let y := p⁻¹*q*(T*p*T⁻¹)
    refine ⟨y,(hp.inv.mul hqH).mul ((hH.mul hp).mul hH.inv),
      (hp'.inv.mul hq').mul (hp'.transport t),?_⟩
    change (Point.extend y.eval (G.generic * base A t)).eval z = 0
    rw [map_mul,extend_generic,extend_base]
    have he : y*T = p⁻¹*(q*T)*p := by simp only [y,mul_assoc,inv_mul_cancel,mul_one]
    rw [he]
    exact (hq.mul hT).conjugation hp hzero
  intro g hg
  have hev := hv.dense s hc (g*t⁻¹) (H.mul_mem hg (H.inv_mem (hle ht)))
  change G.regular (G.regularR t z) (g*t⁻¹) = 0 at hev
  rwa [G.regular_right,inv_mul_cancel_right,G.regular_apply] at hev

end
end CharTwo.AffineGroup
