import CharTwo.LocalRootLimit
import CharTwo.LocalClosedFamily

/-!
# The tangent orbit as a closed family

The coordinate ring of the closure is the range of the actual orbit
pullback to the group. The closure contains all translates of its
points, and the entire specialization of a polynomial family once it
contains its nonzero fibers.
-/

namespace CharTwo.AffineGroup
open CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]

def LiesOn (C : ClosedFamily G.polyD B) (x : G.lie) (hx : G.rsq x = 0) : Prop :=
  RingHom.ker C.cohom.toRingHom ≤ maximal (R := G.polyD.H) (K := K) (rootPoint x hx)

namespace LiesOn
variable {C : ClosedFamily G.polyD B} {x : G.lie} {hx : G.rsq x = 0}

theorem iff : LiesOn C x hx ↔ ∀ p, C.poly p = 0 → G.model.atVector x p = 0 := by
  constructor
  · intro h p hp
    let z : G.polyD.cycles := ⟨p^2,G.polyD.sq_cycle p⟩
    have he : C.cohom (G.polyD.cls z) = 0 := by
      rw [C.cls]
      exact (map_pow C.poly p 2).trans (by rw [hp,zero_pow (by decide : 2 ≠ 0)])
    have hr : rootPoint x hx (G.polyD.cls z) = 0 := h he
    rw [rootPoint_cls] at hr
    change G.model.atVector x (p^2) = 0 at hr
    rw [map_pow] at hr
    exact eq_zero_of_pow_eq_zero hr
  · intro h z hz
    obtain ⟨y,rfl⟩ := G.polyD.cls_surjective z
    change C.cohom (G.polyD.cls y) = 0 at hz
    rw [C.cls] at hz
    exact h y.val hz

theorem specialize [Infinite K] (c : G.model.law.Curve) (h₀ : c.w 0 = x)
    (h : ∀ t : K, t ≠ 0 → ∀ p, C.poly p = 0 → G.model.atVector (c.w t) p = 0) :
    LiesOn C x hx := by
  apply iff.mpr
  intro p hp
  have he : c.poly p = 0 := by
    by_contra hn
    obtain ⟨t,ht,hne⟩ := nonzero_specialization hn
    exact hne ((c.evaluate t p).trans (h t ht p hp))
  have h' := c.evaluate 0 p
  rw [he,Polynomial.eval_zero,h₀] at h'
  exact h'.symm

end LiesOn

variable [IsAlgClosed K] [IsReduced A] (x : G.lie) (hx : G.rsq x = 0)

theorem localOrbit_vanish (p : G.Q) :
    localOrbit (G := G) x p = 0 ↔ ∀ g : G.Point K, G.model.atVector (localAd g x) p = 0 := by
  constructor
  · intro h g
    rw [← localOrbit_eval,h,map_zero]
  · intro h
    apply G.separating_of_reduced
    intro g
    rw [localOrbit_eval,h,map_zero]

include hx in
theorem localOrbit_kills (p : G.Q) : localOrbit (G := G) x (G.polyD.d p) = 0 := by
  apply (localOrbit_vanish x _).mpr
  intro g
  have hg : G.rsq (localAd g x) = 0 := by rw [localAd_sq,hx,map_zero]
  exact (G.poly_zeroOf _ hg).annihilates p

def orbitFamily : ClosedFamily G.polyD ↥(localOrbit (G := G) x).range where
  poly := (localOrbit (G := G) x).rangeRestrict
  surj := AlgHom.rangeRestrict_surjective _
  kills p := Subtype.ext (localOrbit_kills x hx p)

theorem orbitFamily_vanish (p : G.Q) :
    (orbitFamily x hx).poly p = 0 ↔ ∀ g : G.Point K, G.model.atVector (localAd g x) p = 0 :=
  (show (orbitFamily x hx).poly p = 0 ↔ localOrbit (G := G) x p = 0 from
    ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩).trans (localOrbit_vanish x p)

theorem orbitFamily_self : LiesOn (orbitFamily x hx) x hx := by
  apply LiesOn.iff.mpr
  intro p hp
  simpa only [localAd_one] using (orbitFamily_vanish x hx p).mp hp 1

theorem orbitFamily_move {y : G.lie} (hy : G.rsq y = 0) (h : LiesOn (orbitFamily x hx) y hy)
    (g : G.Point K) (hg : G.rsq (localAd g y) = 0) :
    LiesOn (orbitFamily x hx) (localAd g y) hg := by
  apply LiesOn.iff.mpr
  intro p hp
  rw [localAd,← Hom.pullQ_eval_atVector]
  apply LiesOn.iff.mp h
  apply (orbitFamily_vanish x hx _).mpr
  intro u
  rw [Hom.pullQ_eval_atVector]
  change G.model.atVector (localAd g (localAd u x)) p = 0
  rw [← localAd_mul]
  exact (orbitFamily_vanish x hx p).mp hp _

end
end CharTwo.AffineGroup
