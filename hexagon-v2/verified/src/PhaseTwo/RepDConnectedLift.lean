import PhaseTwo.RepDCorootLift
import PhaseTwo.RepDCover

/-!
# Normalized lifts from split tori

Two lifts into a finite cover that agree at one point of a reduced
irreducible test scheme agree everywhere. Apply this to the universal
pair of torus coordinates to prove multiplicativity on every test ring.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

variable [IsAlgClosed K]

theorem finite_lift_constant [IsDomain R] (hπ : CentralIsogeny π)
    {x : L.Point R} (hx : π.point x = 1) (f : R →ₐ[K] K)
    (hf : Point.extend f x = 1) : x = 1 := by
  let p : isoKernel π →ₐ[K] R := (kernelPoint π R).symm ⟨x,hx⟩
  let : Module.Finite K (isoKernel π) := isoKernel_finite hπ.finite
  let : Module.Finite K p.range := Module.Finite.of_surjective p.rangeRestrict.toLinearMap
    p.rangeRestrict_surjective
  let := Algebra.IsIntegral.of_finite K p.range
  apply Point.ext
  apply AlgHom.ext
  intro b
  obtain ⟨k,hk⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).surjective
    (p.rangeRestrict (Ideal.Quotient.mk _ b))
  have he : algebraMap K R k = x.eval b := congrArg Subtype.val hk
  have hg := congrArg (fun z => z.eval b) hf
  change f (x.eval b) = _ at hg
  rw [← he,f.commutes,Point.one_eval,Algebra.algebraMap_self_apply] at hg
  rw [← he,Point.one_eval,hg,Algebra.algebraMap_self_apply]

theorem finite_lift_unique [IsDomain R] (hπ : CentralIsogeny π)
    {x y : L.Point R} (h : π.point x = π.point y) (f : R →ₐ[K] K)
    (hf : Point.extend f x = Point.extend f y) : x = y := by
  apply mul_inv_eq_one.mp
  exact finite_lift_constant hπ (by rw [map_mul,map_inv,h,mul_inv_cancel]) f
    (by rw [map_mul,map_inv,hf,mul_inv_cancel])

open SplitMap
variable {r : ℕ}

omit [IsAlgClosed K] in
theorem ltorus_extend (x : L.Point (Laurent K r)) (f : R →ₐ[K] S) (t : Fin r → Rˣ) :
    Point.extend f (Point.extend (eval K t) x) =
    Point.extend (eval K (fun i => Units.map f.toRingHom.toMonoidHom (t i))) x := by
  have he : f.comp (eval K t) = eval K (fun i => Units.map f.toRingHom.toMonoidHom (t i)) := by
    rw [← eval_tuple (f.comp (eval K t))]
    exact congrArg (eval K) (funext fun i => congrArg (Units.map f.toRingHom.toMonoidHom)
      (congrFun (tuple_eval t) i))
  change Point.extend (f.comp (eval K t)) x = _
  rw [he]

omit [IsAlgClosed K] in
theorem ltorus_mul_extend (x : L.Point (Laurent K r)) (f : R →ₐ[K] S) (a b : Fin r → Rˣ) :
    Point.extend f (Point.extend (eval K (a*b)) x) =
    Point.extend (eval K ((fun i => Units.map f.toRingHom.toMonoidHom (a i)) *
      (fun i => Units.map f.toRingHom.toMonoidHom (b i)))) x := by
  rw [ltorus_extend]
  simp only [Pi.mul_apply,map_mul]
  rfl

theorem ltorus_mul (hπ : CentralIsogeny π) (x : L.Point (Laurent K r))
    (h₁ : Point.extend (eval K (1 : Fin r → Kˣ)) x = 1)
    (h : ∀ (R : Type) [CommRing R] [Algebra K R] (a b : Fin r → Rˣ),
      π.point (Point.extend (eval K (a*b)) x) =
      π.point (Point.extend (eval K a) x * Point.extend (eval K b) x))
    (a b : Fin r → Rˣ) :
    Point.extend (eval K (a*b)) x = Point.extend (eval K a) x * Point.extend (eval K b) x := by
  let U := Laurent K (r+r)
  let p : Fin r → Uˣ := fun i => universal K (r+r) (Fin.castAdd r i)
  let q : Fin r → Uˣ := fun i => universal K (r+r) (Fin.natAdd r i)
  have ep {D : Type} [CommRing D] [Algebra K D] (c d : Fin r → Dˣ) :
      (fun i => Units.map (eval K (Fin.append c d)).toRingHom.toMonoidHom (p i)) = c :=
    funext fun i => (congrFun (tuple_eval (Fin.append c d)) (Fin.castAdd r i)).trans
      (Fin.append_left c d i)
  have eq {D : Type} [CommRing D] [Algebra K D] (c d : Fin r → Dˣ) :
      (fun i => Units.map (eval K (Fin.append c d)).toRingHom.toMonoidHom (q i)) = d :=
    funext fun i => (congrFun (tuple_eval (Fin.append c d)) (Fin.natAdd r i)).trans
      (Fin.append_right c d i)
  have he := finite_lift_unique hπ (h U p q)
    (eval K (Fin.append (1 : Fin r → Kˣ) (1 : Fin r → Kˣ))) (by
      rw [map_mul,ltorus_mul_extend,ltorus_extend,ltorus_extend,ep,eq,one_mul,h₁,one_mul])
  have h' := congrArg (Point.extend (eval K (Fin.append a b))) he
  rwa [map_mul,ltorus_mul_extend,ltorus_extend,ltorus_extend,ep,eq] at h'

end PhaseTwo.Rep
