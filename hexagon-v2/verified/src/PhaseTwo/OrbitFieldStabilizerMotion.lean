import PhaseTwo.OrbitFieldStabilizerTest

/-! # Transport of full stabilizers by a specified geometric conjugator -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
variable {p p' : Null G} {q q' : Invol G} {g : G.Point K}

theorem fixes_move (hp : localAd g p.val = p'.val) (hq : g * q.val * g⁻¹ = q'.val) :
    Fixes p q ↔ Fixes p' q' := by
  have h (v : G.lie) : G.model.ad p'.val (localAd g v) = localAd g (G.model.ad p.val v) := by
    rw [← hp,localAd_ad]
  have k (v : G.lie) : localAd q'.val (localAd g v) = localAd g (localAd q.val v) := by
    rw [← localAd_mul,← hq,inv_mul_cancel_right,localAd_mul]
  have i : Function.Injective (localAd g) := (localAdEquiv g).injective
  constructor
  · intro f w hw
    obtain ⟨v,hv⟩ := (localAdEquiv g).surjective w
    change localAd g v = w at hv
    rw [← hv,h] at hw
    rw [← hv,k,f v (i (hw.trans (map_zero _).symm))]
  intro f v hv
  exact i ((k v).symm.trans (f _ (by rw [h,hv,map_zero])))

theorem group_carries (hq : g⁻¹ * q.val * g = q'.val) :
    Carries g (GroupStab red q).ideal (GroupStab red q').ideal := by
  intro R _ _ t
  change (GroupStab red q).ideal ≤ RingHom.ker t.eval.toRingHom ↔
    (GroupStab red q').ideal ≤ RingHom.ker ((base R g)⁻¹ * t * base R g).eval.toRingHom
  rw [← SubgroupEquations.test,← SubgroupEquations.test,GroupStab,GroupStab,
    involution_stabilizer_test,involution_stabilizer_test,← hq,base_mul,base_mul,base_inv]
  let u := base R g
  let n := base R q.val
  change t * n * t⁻¹ = n ↔ (u⁻¹*t*u) * (u⁻¹*n*u) * (u⁻¹*t*u)⁻¹ = u⁻¹*n*u
  rw [show (u⁻¹*t*u) * (u⁻¹*n*u) * (u⁻¹*t*u)⁻¹ = u⁻¹ * (t*n*t⁻¹) * u by group,
    mul_left_inj,mul_right_inj]

theorem paired_carries (hp : Pair red p q) (hq : g⁻¹ * q.val * g = q'.val) :
    Fixes p q ↔ Carries g (LieStab red p).ideal (GroupStab red q').ideal := by
  rw [show Fixes p q ↔ (LieStab red p).ideal = (GroupStab red q).ideal from
    (tests red hp).out 1 7]
  have he := group_carries red hq
  constructor
  · intro h
    rw [h]
    exact he
  intro h
  exact h.inverse.equations.trans he.inverse.equations.symm

variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable {x : Null (G.extendField L)} {y : Invol (G.extendField L)}
variable {u : (G.extendField L).Point L}

theorem cone_carries (hp : Pair (red.extendField L) (extendNull red L p) y)
    (hq : u⁻¹ * y.val * u = extendPoint L q.val) :
    ConeTest red p ↔ Carries u ((LieStab red p).ideal.map (Scalar.incl K L A))
      ((GroupStab red q).ideal.map (Scalar.incl K L A)) := by
  rw [lie_ideal,group_ideal,cone_test red hp]
  exact paired_carries _ hp hq

theorem matched_tests [IsAlgClosed L]
    (hq : u⁻¹ * (expPoint (red.extendField L) (extendNull red L p)).val * u = extendPoint L q.val) :
    ConeTest red p ↔ GroupTest red q := by
  let z := extendNull red L p
  let w := extendGroup L q
  let s := tr z u⁻¹
  have hp : Pair (red.extendField L) z (expPoint (red.extendField L) z) :=
    SquarePair.exponential _ _
  have hf : Pair (red.extendField L) s w := by
    apply (LineField.exp_iff _ _ _).mp
    apply Subtype.ext
    rw [show s = tr z u⁻¹ from rfl,LineField.exp_equivariant,LineField.exp_closed,inv_inv]
    exact hq
  rw [cone_test red hp,group_test red hf]
  exact fixes_move (g := u⁻¹) rfl (by rw [inv_inv];exact hq)

theorem matched_iff (h : Match red p q) : ConeTest red p ↔ GroupTest red q := by
  obtain ⟨_,he,_⟩ := conjugate_reductions red h (AlgebraicClosure K)
  exact matched_tests red he

end
end PhaseTwo.OrbitFieldStabilizer
