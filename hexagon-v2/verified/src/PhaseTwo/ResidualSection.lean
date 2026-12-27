import PhaseTwo.ResidualRatios
import CharTwo.VertexOrbitOpenFlat

/-!
# Local product and the scheme kernel of the central torus quotient

A module splitting of the invariant inclusion gives universal lifts after
an injective extension. Normalized lifts descend uniquely on a principal
open, yielding a local section over arbitrary test rings.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [Infinite K] {r : ℕ} {T : G.Torus r} {a b : A} {i j : Lattice r}

omit [Infinite K] in
theorem base_lift {B : Subalgebra K A} (f : B →ₐ[K] R)
    (h : ∃ p : A →ₗ[B] B, p 1 = 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (j : R →ₐ[K] S) (x : A →ₐ[K] S),
      Function.Injective j ∧ x.comp B.val = j.comp f := by
  let := f.toAlgebra
  let : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let S := A ⊗[B] R
  let j : R →ₐ[K] S := (Algebra.TensorProduct.includeRight (A := A) (R := B)).restrictScalars K
  let x : A →ₐ[K] S := Algebra.TensorProduct.includeLeft
  obtain ⟨p,hp⟩ := h
  refine ⟨S,inferInstance,inferInstance,j,x,OrbitOpen.pure_of_split p hp R,AlgHom.ext fun b => ?_⟩
  change (b.val ⊗ₜ[B] (1:R)) = ((1:A) ⊗ₜ[B] f b)
  have he : b • (1:A) = b.val := mul_one _
  have hf : b • (1:R) = f b := mul_one _
  rw [← he,← hf,TensorProduct.smul_tmul]

namespace Frame
variable (d : Frame T) {p : G.rightInvariants T.τ.range →ₐ[K] R}

omit [Infinite K] in
theorem positive_unit (hp : IsUnit (p d.disc)) (x : G.Point R)
    (he : x.eval.comp (G.rightInvariants T.τ.range).val = p) (k : Fin r) :
    IsUnit (x.eval (d.u k)) := by
  have h := d.units hp k
  rw [← he] at h
  change IsUnit (x.eval (d.u k * d.v k)) at h
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

theorem adjusted (hp : IsUnit (p d.disc)) (x : G.Point R)
    (he : x.eval.comp (G.rightInvariants T.τ.range).val = p) :
    ∃ t : Fin r → Rˣ, d.Fixed (x * T.splitMap.hom R t) ∧
      (x * T.splitMap.hom R t).eval.comp (G.rightInvariants T.τ.range).val = p := by
  obtain ⟨t,ht⟩ := d.adjust x (d.positive_unit hp x he)
  refine ⟨t,ht,AlgHom.ext fun a => ?_⟩
  exact (invariant_test x t a.property).trans (DFunLike.congr_fun he a)

theorem local_section (hp : IsUnit (p d.disc)) :
    ∃! x : G.Point R, d.Fixed x ∧ x.eval.comp (G.rightInvariants T.τ.range).val = p := by
  obtain ⟨S,_,_,j,a,hj,ha⟩ := base_lift p (reynolds T)
  obtain ⟨t,ht,he⟩ := d.adjusted (p := j.comp p) (hp.map j) ⟨a⟩ ha
  let y := (⟨a⟩ : G.Point S) * T.splitMap.hom S t
  have hy (b) : y.eval b ∈ j.range := by
    obtain ⟨z,hz⟩ := d.all_values hp b
    exact ⟨z,(hz j y ht he).symm⟩
  let e := AlgEquiv.ofInjective j hj
  let x : G.Point R := ⟨e.symm.toAlgHom.comp (y.eval.codRestrict _ hy)⟩
  have hx (b) : j (x.eval b) = y.eval b := congrArg Subtype.val (e.apply_symm_apply _)
  have hf : d.Fixed x := fun k => hj (by rw [hx,ht k,map_one])
  have hg : x.eval.comp (G.rightInvariants T.τ.range).val = p := by
    refine AlgHom.ext fun b => hj ?_
    rw [AlgHom.comp_apply,hx]
    exact DFunLike.congr_fun he b
  exact ⟨x,⟨hf,hg⟩,fun z hz => d.unique hp hz.1 hf hz.2 hg⟩

omit [Infinite K] in
theorem identity_fixed {R : Type} [CommRing R] [Algebra K R] :
    d.Fixed (1 : G.Point R) := fun k => by rw [Point.one_eval,d.u_one,map_one]

include d in
theorem fibre_one (x : G.Point R) :
    x.eval.comp (G.rightInvariants T.τ.range).val =
      (1 : G.Point R).eval.comp (G.rightInvariants T.τ.range).val ↔
      x ∈ (T.splitMap.hom R).range := by
  constructor
  · intro hx
    have hp : IsUnit (((1 : G.Point R).eval.comp (G.rightInvariants T.τ.range).val) d.disc) := by
      change IsUnit ((1 : G.Point R).eval d.disc.val)
      rw [Point.one_eval,d.disc_one,map_one]
      exact isUnit_one
    obtain ⟨t,ht,he⟩ := d.adjusted hp x hx
    have ht' := d.unique hp ht d.identity_fixed he rfl
    exact ⟨t⁻¹,by rw [map_inv]; exact (eq_inv_of_mul_eq_one_left ht').symm⟩
  rintro ⟨t,rfl⟩
  exact AlgHom.ext fun a => by
    change (T.splitMap.hom R t).eval a.val = (1 : G.Point R).eval a.val
    simpa only [one_mul] using invariant_test (1 : G.Point R) t a.property

end Frame

theorem fibre (hs : G.separating) (hc : T.τ.range ≤ Subgroup.center (G.Point K)) (x : G.Point R) :
    (projection hs hc).point x = 1 ↔ x ∈ (T.splitMap.hom R).range := by
  obtain ⟨d⟩ := frame_exists T
  rw [← map_one (projection hs hc).point,← d.fibre_one x]
  exact ⟨fun h => congrArg Point.eval h,Point.ext⟩

end
end PhaseTwo.Residual
