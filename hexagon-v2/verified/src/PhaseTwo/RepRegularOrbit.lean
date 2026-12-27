import PhaseTwo.RepJointDegree

/-!
# Regularity of a correspondence on orbits

For a pointwise map taking g·y to g·x, a coordinate on the target
must locally be a quotient of coordinates on the source, with denominator
nonzero at the chosen source point. The identity is checked after
pullback to G. A birational graph gives such formulas everywhere by
translating a common principal open.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}

def orbit_regular (X : G.AlgebraAction B) (x : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (y : C →ₐ[K] K) : Prop :=
  ∀ (g : G.Point K) (b : B), ∃ c d : C, g.eval (Y.orbitAt y d) ≠ 0 ∧
    X.orbitAt x b * Y.orbitAt y d = Y.orbitAt y c

def regular_coordinates (X : G.AlgebraAction B) (x : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (y : C →ₐ[K] K) (g : G.Point K) : Subalgebra K B where
  carrier := {b | ∃ c d : C, g.eval (Y.orbitAt y d) ≠ 0 ∧
    X.orbitAt x b * Y.orbitAt y d = Y.orbitAt y c}
  mul_mem' := by
    rintro a b ⟨m,s,hs,ha⟩ ⟨n,t,ht,hb⟩
    refine ⟨m*n,s*t,by rw [map_mul,map_mul]; exact mul_ne_zero hs ht,?_⟩
    rw [map_mul,map_mul,map_mul,← ha,← hb,mul_mul_mul_comm]
  one_mem' := ⟨1,1,by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨m,s,hs,ha⟩ ⟨n,t,ht,hb⟩
    refine ⟨m*t+n*s,s*t,by rw [map_mul,map_mul]; exact mul_ne_zero hs ht,?_⟩
    rw [map_add,map_mul,map_add,map_mul,map_mul,← ha,← hb]
    ring
  zero_mem' := ⟨0,1,by simp,by simp⟩
  algebraMap_mem' k := ⟨algebraMap K C k,1,by simp,by simp⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_regular_of_point (k : G.Point K)
    (hk : ∀ b, b ∈ regular_coordinates X x Y y k) : orbit_regular X x Y y := by
  intro g b
  let u := k * g⁻¹
  obtain ⟨c,d,hd,he⟩ := hk (X.act u b)
  refine ⟨Y.act u⁻¹ c,Y.act u⁻¹ d,?_,?_⟩
  · rw [Y.orbitAt_act]
    change G.regular _ g ≠ 0
    rw [G.regular_left,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
    exact hd
  have h := congrArg (Arc.leftPull u⁻¹) he
  rw [map_mul,← G.regularL_apply,← G.regularL_apply,← G.regularL_apply] at h
  rw [← Y.orbitAt_act,← Y.orbitAt_act] at h
  rw [← X.orbitAt_act] at h
  change X.orbitAt x (X.act u⁻¹ (X.act u b)) * _ = _ at h
  rw [← AlgHom.comp_apply (X.act u⁻¹),← act_mul,inv_mul_cancel,act_one] at h
  exact h

theorem orbit_regular_of_fractions [Algebra.FiniteType K B] (red : G.Reductive)
    (h : ∀ b : B, ∃ c d : C, Y.orbitAt y d ≠ 0 ∧
      X.orbitAt x b * Y.orbitAt y d = Y.orbitAt y c) : orbit_regular X x Y y := by
  let := red.domain
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := B)
  choose c d hd he using h
  have hn : ∏ b ∈ S, Y.orbitAt y (d b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hd b
  obtain ⟨k,hk⟩ : ∃ k : G.Point K, k.eval (∏ b ∈ S, Y.orbitAt y (d b)) ≠ 0 := by
    by_contra! hzero
    exact hn (G.separating_of_smooth red.smooth fun g => by rw [hzero,map_zero])
  rw [map_prod,Finset.prod_ne_zero_iff] at hk
  apply orbit_regular_of_point k
  have hle : Algebra.adjoin K (S : Set B) ≤ regular_coordinates X x Y y k :=
    Algebra.adjoin_le fun b hb => ⟨c b,d b,hk b hb,he b⟩
  rw [hS] at hle
  exact fun _ => hle trivial

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_regular_kernel (h : orbit_regular X x Y y) :
    (Y.orbitDifferential y).ker ≤ (X.orbitDifferential x).ker := by
  intro v hv
  have hd (b : C) : v.val.lin (G.σ (Y.orbitAt y b)) = 0 := by
    rw [← Y.orbitDifferential_inverse,LinearMap.mem_ker.mp hv]
    rfl
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro b
  obtain ⟨c,d,hn,he⟩ := h 1 b
  have h' := congrArg (fun a => v.val.lin (G.σ a)) he
  change v.val.lin (G.σ (_ * _)) = v.val.lin (G.σ _) at h'
  rw [map_mul,((AffineGroup.mem_lie _).mp v.property) _ _,hd,hd,mul_zero,zero_add,
    counit_inv] at h'
  rw [X.orbitDifferential_inverse]
  exact (mul_eq_zero.mp h').resolve_left hn


end PhaseTwo.Rep
