import CharTwo.LocalOpen

/-!
# Passing from root points to their degenerations

Two rational points linked by a domain-valued family lie on a common
irreducible closed subset. A polynomial degeneration whose nonzero
values are induced by automorphisms also propagates local reducedness
from its limit to the original point.
-/

namespace CharTwo.Local
noncomputable section
open Polynomial
set_option autoImplicit false
variable {R A K : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A]

def maximal (x : R →ₐ[K] K) : Ideal R := RingHom.ker x

instance (x : R →ₐ[K] K) : (maximal x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective x
    (fun c => ⟨algebraMap K R c, (x.commutes c).trans (Algebra.algebraMap_self_apply c)⟩)

instance (x : R →ₐ[K] K) : (maximal x).IsPrime := RingHom.ker_isPrime x

theorem mem_maximal (x : R →ₐ[K] K) (a : R) : a ∈ maximal x ↔ x a = 0 := Iff.rfl

abbrev At (x : R →ₐ[K] K) := Localization.AtPrime (maximal x)

def Linked (x y : R →ₐ[K] K) : Prop :=
  ∃ P : Ideal R, P.IsPrime ∧ P ≤ maximal x ∧ P ≤ maximal y

variable {x y : R →ₐ[K] K}

theorem Linked.via {B : Type} [CommRing B] [IsDomain B] (f : R →+* B)
    (hx : ∀ r, f r = 0 → x r = 0) (hy : ∀ r, f r = 0 → y r = 0) : Linked x y :=
  ⟨RingHom.ker f,RingHom.ker_isPrime _,fun r hr => hx r hr,fun r hr => hy r hr⟩

theorem Linked.symm (h : Linked x y) : Linked y x := by
  obtain ⟨p,hp,hx,hy⟩ := h
  exact ⟨p,hp,hy,hx⟩

theorem Linked.propagate [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    (h : Linked x y) {f : R →+* A} (hf : Squares f) (hy : RingHom.ker f ≤ maximal y)
    [IsDomain (At y)] (hd : ringKrullDim (At y) ≤ ringKrullDim A) :
    RingHom.ker f ≤ maximal x := by
  obtain ⟨p,hp,hpx,hpy⟩ := h
  rw [hf.kernel_eq K _ hy hd]
  exact (atKernel_le hpy).trans hpx

/-- A family t ↦ x(t) with x(0) = y, x(1) = x, and x(t) in the
automorphism orbit of x for every t ≠ 0. -/
structure Degeneration (x y : R →ₐ[K] K) where
  curve : R →ₐ[K] K[X]
  zero : ∀ r, (curve r).eval 0 = y r
  one : ∀ r, (curve r).eval 1 = x r
  moves : ∀ t : K, t ≠ 0 → ∃ e : R ≃ₐ[K] R, ∀ r, (curve r).eval t = x (e r)

theorem Degeneration.linked (D : Degeneration x y) : Linked x y :=
  Linked.via D.curve.toRingHom
    (fun r h => (D.one r).symm.trans (by change D.curve r = 0 at h; rw [h,eval_zero]))
    (fun r h => (D.zero r).symm.trans (by change D.curve r = 0 at h; rw [h,eval_zero]))

theorem nonzero_specialization [Infinite K] {p : K[X]} (hp : p ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ p.eval t ≠ 0 := by
  by_contra h
  apply mul_ne_zero (X_ne_zero (R := K)) hp
  apply Polynomial.funext
  intro t
  rw [eval_mul,eval_X,eval_zero]
  by_cases hz : t = 0
  · rw [hz,zero_mul]
  have he : p.eval t = 0 := by_contra fun hn => h ⟨t,hz,hn⟩
  rw [he,mul_zero]

theorem Degeneration.reduced [Infinite K] [IsNoetherianRing R] (D : Degeneration x y)
    [IsReduced (At y)] : IsReduced (At x) := by
  obtain ⟨b,hb,h⟩ := nil_annihilator (maximal y)
  have hp : D.curve b ≠ 0 := by
    intro he
    exact hb ((D.zero b).symm.trans (by rw [he,eval_zero]))
  obtain ⟨t,ht,htb⟩ := nonzero_specialization hp
  obtain ⟨e,he⟩ := D.moves t ht
  rw [he] at htb
  apply (reduced_at_iff (maximal x)).mpr
  intro a ha
  apply (atKernel_iff _ _).mpr
  refine ⟨e b,htb,?_⟩
  have hz := congrArg e (h _ ((mem_nilradical.mp ha).map e.symm))
  rw [map_mul, AlgEquiv.apply_symm_apply, map_zero] at hz
  exact hz

end
end CharTwo.Local
