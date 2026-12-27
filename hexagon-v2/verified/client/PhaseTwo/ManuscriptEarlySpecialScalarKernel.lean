import PhaseTwo.ManuscriptEarlySpecialScalarQuotient

/-! # Parity of the differential of the scalar quotient -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

omit [NeZero n] [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem kernel_step (v : (group K n).lie) :
    π.tangent v = 0 ↔ π.point (step v) = 1 := by
  rw [← (step_injective (G := G)).eq_iff]
  exact by rw [step,step,dual_zero,dual_map]

omit [IsAlgClosed K] in
theorem dual_square_one (z : Trunc K 2) (hz : res K z = 1) : z*z = 1 := by
  apply first_ext
  · rw [map_mul,hz,one_mul,map_one]
  · rw [vel_one,vel,DualTest.slope_mul,CharTwo.add_self_eq_zero]

omit [NeZero n] [CharP K 2] in
theorem scale_res (u : (Trunc K 2)ˣ) (hu : u^(n+1) = 1) :
    Point.extend (res K) (scale K n u) = 1 ↔ res K u = 1 := by
  have e (i j : I n) : points K n K (Point.extend (res K) (scale K n u)) i j =
      if i = j then res K u else 0 := by
    change res K (points K n _ (scale K n u) i j) = _
    rw [scale_entry K u hu,apply_ite (res K),map_zero]
  constructor
  · intro hx
    have h := e 0 0
    rw [hx,map_one,ite_eq_left rfl] at h
    exact h.symm.trans (Matrix.one_apply.trans (ite_eq_left rfl))
  intro hx
  apply (points K n K).injective
  rw [map_one]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [e,hx]
  exact Matrix.one_apply.symm

namespace ScalarQuotient
variable (q : ScalarQuotient π p)
include q
omit [NeZero n] [Algebra.FiniteType K A] in
theorem odd_kernel (hp : Odd p) : π.tangent.ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  obtain ⟨u,hu,he⟩ := (q.kernel _ _).mp ((kernel_step v).mp hv)
  have h := (scale_res u (powered q.divides hu)).mp (he ▸ step_res v)
  have hs : u^2 = 1 := by
    rw [pow_two u]
    exact Units.ext (dual_square_one (K := K) u h)
  obtain ⟨j,hj⟩ := hp
  rw [hj,pow_succ u,pow_mul u,hs,one_pow,one_mul] at hu
  rw [hu,scale_one] at he
  change v = 0
  exact step_injective (he.trans (dual_zero _).symm)

omit [NeZero n] [Algebra.FiniteType K A] in
theorem even_kernel (hp : Even p) : ∃ v ∈ π.tangent.ker, tangent K n v = 1 := by
  have e := dual_square_one (term (1 : K) 1) (res_term _ _)
  let u : (Trunc K 2)ˣ := ⟨_,_,e,e⟩
  have hu : u^p = 1 := powered (even_iff_two_dvd.mp hp) (by rw [pow_two u]; exact Units.ext e)
  have hm := powered q.divides hu
  obtain ⟨v,hv⟩ := step_surjective _ ((scale_res u hm).mpr (res_term _ _))
  refine ⟨v,(kernel_step v).mpr ((q.kernel _ _).mpr ⟨u,hu,hv⟩),?_⟩
  ext i j
  rw [tangent_apply,← dual_slope]
  change vel K (points K n _ (step v) i j) = _
  rw [hv,scale_entry K u hm,apply_ite (vel K),map_zero,Matrix.one_apply]
  exact if_congr Iff.rfl (vel_term (1 : K) 1) rfl

end ScalarQuotient

end
end PhaseTwo.Manuscript.Special
