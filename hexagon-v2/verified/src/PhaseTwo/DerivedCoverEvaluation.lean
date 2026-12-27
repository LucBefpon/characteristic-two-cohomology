import PhaseTwo.DerivedCoverFixed

/-!
# Extending root identities from translates to scheme points
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X]
namespace Realization
variable (D : Realization G I X)

variable {R : Type} [CommRing R] [Algebra K R]

theorem test_pair {a b : D.ring} {z : D.group.Point R} {r : R}
    (h : ∀ x : X, (z * base R (D.point x)).eval a = r * (base R (D.point x)).eval b)
    (y : D.group.Point R) : (z*y).eval a = r * y.eval b := by
  let l : R →ₐ[K] R ⊗[K] D.ring := includeLeft
  let u : D.group.Point (R ⊗[K] D.ring) := ⟨includeRight⟩
  let v := Point.extend l z * u
  have hv (p : D.group.Point R) :
      productMap (AlgHom.id K R) p.eval (v.eval a) = (z*p).eval a ∧
      productMap (AlgHom.id K R) p.eval (l r * u.eval b) = r * p.eval b := by
    let m := productMap (AlgHom.id K R) p.eval
    have hl : Point.extend m (Point.extend l z) = z := by
      apply Point.ext
      apply AlgHom.ext
      intro s
      change m (z.eval s ⊗ₜ[K] (1 : D.ring)) = z.eval s
      rw [show m = productMap (AlgHom.id K R) p.eval from rfl,productMap_apply_tmul,map_one,mul_one]
      rfl
    have hu : Point.extend m u = p := by
      apply Point.ext
      apply AlgHom.ext
      intro s
      change m ((1 : R) ⊗ₜ[K] s) = p.eval s
      rw [show m = productMap (AlgHom.id K R) p.eval from rfl,productMap_apply_tmul,map_one,one_mul]
    constructor
    · change (Point.extend m v).eval a = _
      rw [show v = Point.extend l z * u from rfl,map_mul,hl,hu]
    rw [map_mul]
    change productMap _ _ (r ⊗ₜ[K] (1 : D.ring)) * (Point.extend m u).eval b = _
    rw [hu,productMap_apply_tmul,map_one,mul_one]
    rfl
  have he : v.eval a = l r * u.eval b := by
    apply tensor_ext
    intro x
    have k := hv (base R (D.point x))
    have w := k.1.trans ((h x).trans k.2.symm)
    rw [← show (D.point x).eval = eval D.ring x from rfl,← specialize_apply,← specialize_apply]
    exact w
  rw [← (hv y).1,← (hv y).2,he]

def minor (i : I) : D.ring := D.e i 1 1

theorem point_minor (i : I) (x : X) : (D.point x).eval (D.minor i) = D.c i x := by
  change D.c i (1*x*1) = _
  rw [one_mul,mul_one]

theorem minor_norm (i : I) : D.group.ε (D.minor i) = 1 :=
  (D.point_minor i 1).trans (D.one i)

theorem factor_identity (i : I) (y : X) :
    ∃ a : A, G.ε a = D.c i y ∧
      D.group.rightPull (D.point y) (D.minor i) * D.morph.pull (D.f i) =
        D.minor i * D.morph.pull a := by
  obtain ⟨a,ha,h⟩ := D.factor i y
  refine ⟨a,ha,?_⟩
  apply eval_ext
  intro x
  rw [← show (D.point x).eval = eval D.ring x from rfl,map_mul,map_mul]
  have he : (D.point x).eval (D.group.rightPull (D.point y) (D.minor i)) =
      (D.point (x*y)).eval (D.minor i) := by
    rw [map_mul]
    exact D.group.regular_right (D.minor i) (D.point y) (D.point x)
  rw [he,D.point_minor,D.point_minor]
  exact h x

theorem minor_covariant {z : D.group.Point R} (hz : D.morph.point z = 1) (i : I)
    (y : D.group.Point R) :
    (z*y).eval (D.minor i) = z.eval (D.minor i) * y.eval (D.minor i) := by
  refine D.test_pair ?_ y
  intro x
  obtain ⟨a,ha,he⟩ := D.factor_identity i x
  have hv := congrArg z.eval he
  rw [map_mul,map_mul,← Hom.point_eval,← Hom.point_eval,hz,Point.one_eval,Point.one_eval,
    D.norm,ha,map_one,mul_one] at hv
  rw [show (base R (D.point x)).eval (D.minor i) = algebraMap K R (D.c i x) from
    congrArg (algebraMap K R) (D.point_minor i x),← hv]
  change _ = (Point.extend z.eval (D.group.generic * base D.ring (D.point x))).eval _
  rw [map_mul,extend_generic,extend_base]

theorem characteristic (i : I) : KernelCharacter D.morph (D.minor i) :=
  ⟨D.minor_norm i,fun _ _ _ _ y hx _ => D.minor_covariant hx i y⟩

end Realization
end
end PhaseTwo.DerivedCover

