import CharTwo.LocalImageDimension
import CharTwo.LocalUniversal

/-!
# Closures of families of null vectors

A reduced closed subscheme of the zero locus is specified by a
surjective polynomial pullback. It carries the square-containing
cohomology evaluation. If the evaluation kernel is nil then the
closed subscheme is the entire reduced zero locus.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K R A B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

theorem PointInjective.lift {f : R →ₐ[K] B} (h : PointInjective f)
    (g : R →ₐ[K] A) (hs : Function.Surjective g)
    (hk : RingHom.ker g.toRingHom ≤ RingHom.ker f.toRingHom) :
    PointInjective (g.liftOfSurjective hs f hk) := by
  intro x y he
  apply h
  refine AlgHom.ext (fun a => ?_)
  have hx := DFunLike.congr_fun he (g a)
  change x (g.liftOfSurjective hs f hk (g a)) = y (g.liftOfSurjective hs f hk (g a)) at hx
  rwa [AlgHom.liftOfSurjective_apply] at hx

structure ClosedFamily (D : Differential K R) (A : Type) [CommRing A] [Algebra K A] where
  poly : R →ₐ[K] A
  surj : Function.Surjective poly
  kills : ∀ p, poly (D.d p) = 0

namespace ClosedFamily
variable {D : Differential K R} (C : ClosedFamily D A)

def cohom : D.H →ₐ[K] A := D.descend C.poly C.kills

theorem cls (z : D.cycles) : C.cohom (D.cls z) = C.poly z.val :=
  D.descend_cls C.poly C.kills _

include C in
theorem affine [Algebra.FiniteType K R] : Algebra.FiniteType K A :=
  Algebra.FiniteType.of_surjective C.poly C.surj

variable [CharP K 2]

theorem squares : Squares C.cohom.toRingHom := by
  intro a
  obtain ⟨p,rfl⟩ := C.surj a
  exact ⟨D.cls ⟨p^2,D.sq_cycle p⟩,(C.cls _).trans (map_pow C.poly p 2)⟩

theorem lower [IsAlgClosed K] [Algebra.FiniteType K B] {f : R →ₐ[K] B}
    (h : PointInjective f) (hk : RingHom.ker C.poly.toRingHom ≤ RingHom.ker f.toRingHom) :
    ringKrullDim B ≤ ringKrullDim A := (h.lift C.poly C.surj hk).dim

variable [IsReduced A]

omit [CharP K 2] in
theorem vanishes : D.equations.radical ≤ RingHom.ker C.poly := by
  have he : D.equations ≤ RingHom.ker C.poly := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact C.kills p
  rintro p ⟨n,hn⟩
  have hz : C.poly (p^n) = 0 := he hn
  rw [map_pow] at hz
  exact IsNilpotent.eq_zero (show IsNilpotent (C.poly p) from ⟨n,hz⟩)

def cone : D.Cone →ₐ[K] A := Ideal.Quotient.liftₐ _ C.poly fun _ h => C.vanishes h

omit [CharP K 2] in
theorem cone_restrict (p : R) : C.cone (D.restrict p) = C.poly p := rfl

omit [CharP K 2] in
theorem cohom_eq (x : D.H) : C.cohom x = C.cone (D.eval x) := by
  obtain ⟨z,rfl⟩ := D.cls_surjective x
  rw [cls,D.eval_cls,cone_restrict]

def Full : Prop := RingHom.ker C.cohom.toRingHom ≤ nilradical D.H

namespace Full
variable {C} (h : C.Full)
include h

omit [IsReduced A] in
theorem dim : ringKrullDim D.H = ringKrullDim A := C.squares.dim h

theorem injective : Function.Injective C.cone := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x,hx⟩ := D.square_in_range a
  have hn : C.cohom x = 0 := by rw [C.cohom_eq,hx,map_pow,ha,zero_pow (by decide : 2 ≠ 0)]
  let := D.cone_reduced
  exact IsNilpotent.eq_zero (show IsNilpotent a from
    ⟨2,hx.symm.trans ((D.eval_eq_zero_iff _).mpr (mem_nilradical.mp (h hn)))⟩)

theorem domain [IsDomain A] : IsDomain D.Cone := Function.Injective.isDomain C.cone h.injective

theorem polynomials {p : R} (hp : C.poly p = 0) : p ∈ D.equations.radical := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply h.injective
  change C.cone (D.restrict p) = _
  rw [C.cone_restrict,hp,map_zero]

theorem dense [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K R]
    [IsDomain A] {f : R →ₐ[K] B} (hi : PointInjective f)
    (hk : RingHom.ker C.poly.toRingHom ≤ RingHom.ker f.toRingHom)
    (hd : ringKrullDim D.H ≤ ringKrullDim B) {p : R} (hp : f p = 0) :
    p ∈ D.equations.radical := by
  let := C.affine
  apply h.polynomials
  apply injective_of_dim (f := C.poly.liftOfSurjective C.surj f hk)
    (hi.lift _ _ hk).strict (h.dim.ge.trans hd)
  rw [AlgHom.liftOfSurjective_apply,hp,map_zero]

end Full
end ClosedFamily
end
end CharTwo.Local
