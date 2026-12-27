import PhaseTwo.OrbitFieldChainIntersection
import PhaseTwo.KernelFieldOrbit
import CharTwo.ScalarDescent

/-! # The reduction of a scheme stabilizer and its geometric right invariants -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {L : Type} [Field L] [Algebra K L]
open Scalar


theorem detect [IsAlgClosed L] [Algebra.FiniteType K A] [IsReduced A] {x y : A}
    (h : ∀ f : A →ₐ[K] L, f x = f y) : x = y := by
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  obtain ⟨n,hn⟩ := (Vertex.vanishes_iff_radical L ⊥ ((1:L) ⊗ₜ[K] (x-y))).mp
    (fun f _ => show restrict L f (x-y) = 0 by rw [map_sub,h,sub_self])
  refine ⟨n,(Extends.original K L A).injective ?_⟩
  rw [map_zero,map_pow]
  exact hn

theorem kills_radical {D : Type} [CommRing D] [IsReduced D] {f : A →+* D}
    {I : Ideal A} (h : I ≤ RingHom.ker f) : I.radical ≤ RingHom.ker f := by
  rintro a ⟨n,ha⟩
  exact IsNilpotent.eq_zero ⟨n,(map_pow f a n).symm.trans (h ha)⟩

variable [IsAlgClosed L] [Algebra.FiniteType K A] [CharP K 2]

theorem right_detect (s : G.Smooth) (I : Ideal A) (a : A) :
    a ∈ right G I.radical ↔ ∀ (g j : G.Point L), I ≤ RingHom.ker j.eval.toRingHom →
      (g*j).eval a = g.eval a := by
  constructor
  · exact fun ha g j hj => ha L g j (kills_radical hj)
  intro ha
  apply (right_test G I.radical a).mpr
  let := reduced_quotient I
  let := s.tensor_reduced (A ⧸ I.radical)
  let : Algebra.FiniteType K (A ⊗[K] (A ⧸ I.radical)) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (Algebra.FiniteType.baseChange A)
  apply detect (K := K) (L := L)
  intro f
  let j := test G I.radical
  have hj : I ≤ RingHom.ker (Point.extend f j).eval.toRingHom := by
    intro b hb
    change f (j.eval b) = 0
    rw [show j.eval b = 0 from test_mem G _ (Ideal.le_radical hb),map_zero]
  change (Point.extend f (left G I.radical * j)).eval a =
    (Point.extend f (left G I.radical)).eval a
  rw [map_mul]
  exact ha _ _ hj

variable {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))

include hw hp in
theorem right_geometric [CharP L 2] (s : G.Smooth) (a : A) :
    a ∈ redRight X p ↔ (1:L) ⊗ₜ[K] a ∈ (G.extendField L).rightInvariants (Y.stabilizer q) := by
  let H := G.extendField L
  let r := G.restrictPoint L L
  have hj (u : H.Point L) : u ∈ Y.stabilizer q ↔
      (X.schemeStabilizer p).ideal ≤ RingHom.ker (r u).eval.toRingHom := by
    rw [← schemeStabilizer_field,KernelField.stabilizer_point w hw hp,SubgroupEquations.test]
  rw [redRight,right_detect (L := L) s]
  constructor
  · intro h u hu
    apply (G.extendField L).separating_of_smooth (s.extendField L)
    intro g
    change H.regular (H.regularR u ((1:L) ⊗ₜ[K] a)) g = (r g).eval a
    rw [H.regular_right]
    change (r (g*u)).eval a = _
    rw [map_mul]
    exact h _ _ ((hj u).mp hu)
  intro h g u hu
  obtain ⟨g,rfl⟩ := r.surjective g
  obtain ⟨u,rfl⟩ := r.surjective u
  rw [← map_mul]
  exact (H.regular_right ((1:L) ⊗ₜ[K] a) u g).symm.trans
    (congrArg g.eval (h u ((hj u).mpr hu)))

end
end PhaseTwo.OrbitFieldChain
