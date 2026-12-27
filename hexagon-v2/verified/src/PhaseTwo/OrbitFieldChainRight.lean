import PhaseTwo.OrbitFieldModel

/-! # Right invariance under a closed subscheme, tested on arbitrary algebras -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit


/-- This makes sense for all closed subschemes, even when the reduction
of a subgroup scheme over an imperfect field need not be a subgroup. -/
def right (G : AffineGroup K A) (I : Ideal A) : Subalgebra K A where
  carrier := {a | ∀ (R : Type) [CommRing R] [Algebra K R] (g j : G.Point R),
    I ≤ RingHom.ker j.eval.toRingHom → (g*j).eval a = g.eval a}
  algebraMap_mem' _ _ _ _ _ _ _ := by rw [AlgHom.commutes,AlgHom.commutes]
  zero_mem' _ _ _ _ _ _ := by rw [map_zero,map_zero]
  one_mem' _ _ _ _ _ _ := by rw [map_one,map_one]
  add_mem' hu hv R _ _ g j hj := by rw [map_add,hu R g j hj,hv R g j hj,map_add]
  mul_mem' hu hv R _ _ g j hj := by rw [map_mul,hu R g j hj,hv R g j hj,map_mul]

theorem right_mono {I J : Ideal A} (h : I ≤ J) : right G I ≤ right G J :=
  fun _ ha R _ _ g j hj => ha R g j (h.trans hj)

theorem right_iff (U : G.SubgroupEquations) (a : A) :
    a ∈ right G U.ideal ↔ U.incl.RightFixed a := by
  constructor
  · intro h R _ _ g j
    apply h R g (U.incl.point j)
    rw [← U.test,← U.range]
    exact ⟨j,rfl⟩
  intro h R _ _ g j hj
  obtain ⟨t,rfl⟩ := (U.range R).ge ((U.test R j).mpr hj)
  exact h R g t

theorem orbit_right (X : G.AlgebraAction B) (p : B →ₐ[K] K) :
    (X.orbitAt p).range ≤ right G (X.schemeStabilizer p).ideal := by
  rintro _ ⟨b,rfl⟩ R _ _ g j hj
  have hm := ((X.schemeStabilizer p).test _ _).mpr hj
  change X.point ((Algebra.ofId K R).comp p) j⁻¹ = _ at hm
  change ((g*j).eval.comp (X.orbitAt p)) b = (g.eval.comp (X.orbitAt p)) b
  rw [X.orbitAt_comp,X.orbitAt_comp,mul_inv_rev,X.point_mul,hm]

variable (G) (I : Ideal A)

def left : G.Point (A ⊗[K] (A ⧸ I)) := ⟨includeLeft⟩

def test : G.Point (A ⊗[K] (A ⧸ I)) :=
  ⟨includeRight.comp (Ideal.Quotient.mkₐ K I)⟩

theorem test_mem : I ≤ RingHom.ker (test G I).eval.toRingHom := by
  intro a ha
  change (includeRight : (A ⧸ I) →ₐ[K] A ⊗[K] (A ⧸ I)) (Ideal.Quotient.mk I a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]

theorem right_test (a : A) : a ∈ right G I ↔
    (left G I * test G I).eval a = (left G I).eval a := by
  constructor
  · exact fun h => h _ _ _ (test_mem G I)
  intro h R _ _ g j hj
  let v := Ideal.Quotient.liftₐ I j.eval (fun _ hb => hj hb)
  let f := productMap g.eval v
  have hg : Point.extend f (left G I) = g :=
    Point.ext (AlgHom.ext (product_left _ _))
  have he : Point.extend f (test G I) = j :=
    Point.ext (AlgHom.ext fun b => product_right g.eval v (Ideal.Quotient.mk I b))
  have h' := congrArg f h
  change (Point.extend f (left G I * test G I)).eval a =
    (Point.extend f (left G I)).eval a at h'
  rwa [map_mul,hg,he] at h'

end
end PhaseTwo.OrbitFieldChain
