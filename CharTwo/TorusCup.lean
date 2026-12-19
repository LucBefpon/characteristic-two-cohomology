import CharTwo.Characters
import CharTwo.GroupCohomology
import CharTwo.PointSeparation

/-!
# A contraction for the cohomology of a torus

A finite collection of Laurent characters spans the coordinate ring of
the first kernel. Multiplicativity of their coproducts gives an explicit
normalized integral in its distribution algebra. The complementary
idempotent is a left unit on the augmentation ideal.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace Bar
variable {K V : Type} [Field K] [NonUnitalRing V] [Module K V]
  [IsScalarTower K V V] [SMulCommClass K V V]

theorem scalar_of_left_unit (e : V) (he : ∀ v, e * v = v) :
    Function.Surjective (algebraMap K (H K V)) := by
  intro x
  obtain ⟨z,rfl⟩ := cls_surjective K V x
  refine ⟨z.val [], ?_⟩
  rw [← (cls K V).commutes]
  apply cls_eq_iff.mpr
  refine ⟨Cochain.shift e z.val, Cochain.ext fun l => ?_⟩
  change Raw.d (Raw.shift e z.val.val) l =
    (algebraMap K (Cochain K V) (z.val []) - z.val) l
  rw [Cochain.sub_apply, Cochain.algebraMap_apply]
  cases l with
  | nil => rw [Raw.d_nil, Raw.unit_nil, mul_one, sub_self]
  | cons v l =>
    have h := congrArg (fun f : Cochain K V => f (e :: v :: l)) (d_cycle K V z)
    change Raw.d z.val.val (e :: v :: l) = 0 at h
    rw [Raw.d_cons, Raw.prepend_cons, he] at h
    rw [Raw.unit_cons, mul_zero]
    exact eq_sub_iff_add_eq.mpr h

end Bar

namespace AffineGroup.Torus
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)

def monomial (a : Lattice r) : A := (T.character_regular a).choose

@[simp] theorem eval_monomial (a : Lattice r) (t : TorusPoints K r) :
    (T.τ t).eval (T.monomial a) = (character a t : K) :=
  (T.character_regular a).choose_spec t

@[simp] theorem counit_monomial (a : Lattice r) : G.ε (T.monomial a) = 1 := by
  have h := T.eval_monomial a 1
  rw [map_one, Point.one_eval, character_one, Units.val_one] at h
  exact h

variable (full : Function.Surjective T.τ) (sep : G.separating)
include full sep

theorem monomial_zero : T.monomial 0 = 1 := by
  apply sep
  intro g
  obtain ⟨t,rfl⟩ := full g
  rw [eval_monomial, character_zero, Units.val_one, map_one]

theorem monomial_inverse (a : Lattice r) : G.σ (T.monomial a) = T.monomial (-a) := by
  apply sep
  intro g
  obtain ⟨t,rfl⟩ := full g
  rw [← Point.inv_eval, ← map_inv, eval_monomial, eval_monomial, character_neg, character_inv]

theorem monomials_span (x : A) :
    ∃ (S : Finset (Lattice r)) (c : Lattice r → K), x = ∑ i ∈ S, c i • T.monomial i := by
  obtain ⟨S,c,h⟩ := T.regular x
  refine ⟨S,c,sep fun g => ?_⟩
  obtain ⟨t,rfl⟩ := full g
  simp only [h, map_sum, map_smul, eval_monomial, smul_eq_mul]

theorem group_like (a : Lattice r) (u v : G.Dual) :
    (u * v).lin (T.monomial a) = u.lin (T.monomial a) * v.lin (T.monomial a) := by
  have hp (g : G.Point K) (w : G.Dual) :
      (G.pointDual g * w).lin (T.monomial a) =
      g.eval (T.monomial a) * w.lin (T.monomial a) := by
    rw [G.dual_right]
    suffices slice (G.pointDual g).lin (G.Δ (T.monomial a)) =
        g.eval (T.monomial a) • T.monomial a by rw [this, map_smul, smul_eq_mul]
    apply sep
    intro h
    change (G.pointDual h).lin _ = _
    rw [← G.dual_right, ← map_mul, pointDual_apply, map_smul, smul_eq_mul]
    obtain ⟨t,rfl⟩ := full g
    obtain ⟨s,rfl⟩ := full h
    rw [← map_mul, eval_monomial, eval_monomial, eval_monomial, character_mul, Units.val_mul]
  rw [G.dual_left]
  suffices Bar.FiniteGroup.slice v.lin (G.Δ (T.monomial a)) = v.lin (T.monomial a) • T.monomial a by
    rw [this, map_smul, smul_eq_mul, mul_comm]
  apply sep
  intro g
  change (G.pointDual g).lin _ = _
  rw [← G.dual_left, hp, map_smul, smul_eq_mul, mul_comm]

variable [CharP K 2]

theorem first_group_like (a : Lattice r) (u v : G.Dist) :
    (u*v).lin (G.π (T.monomial a)) = u.lin (G.π (T.monomial a)) * v.lin (G.π (T.monomial a)) := by
  change (G.firstInclusion.dual (u*v)).lin _ = _
  rw [map_mul, T.group_like full sep]
  rfl

theorem finite_integral (S : Finset (Lattice r)) :
    ∃ u : G.Dist, G.aug u = 1 ∧ ∀ a ∈ S, G.π (T.monomial a) ≠ 1 →
      u.lin (G.π (T.monomial a)) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, map_one _, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨u,hu,h⟩ := ih
    by_cases he : G.π (T.monomial a) = 1
    · refine ⟨u,hu,fun b hb hb' => ?_⟩
      exact h _ ((Finset.mem_insert.mp hb).resolve_left (by rintro rfl; contradiction)) hb'
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr he)
    rw [map_sub] at hf
    let v : G.Dist := f (G.π (T.monomial a)) • (1 : G.Dist) - Dual.ofLin _ f
    have h1 : G.aug v = 1 := by
      rw [show G.aug v = v.lin 1 from rfl]
      simp only [v, Dual.lin_sub, Dual.lin_smul, Dual.lin_one, Dual.lin_ofLin, LinearMap.sub_apply,
        LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one, smul_eq_mul, mul_one, hf]
    have hv : v.lin (G.π (T.monomial a)) = 0 := by
      simp only [v, Dual.lin_sub, Dual.lin_smul, Dual.lin_one, Dual.lin_ofLin, LinearMap.sub_apply,
        LinearMap.smul_apply, AlgHom.toLinearMap_apply, firstGroup_ε, counit_monomial,
        smul_eq_mul, mul_one, sub_self]
    refine ⟨u*v, by rw [map_mul, hu, h1, one_mul], fun b hb hb' => ?_⟩
    rw [T.first_group_like full sep]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [hv, mul_zero]
    · rw [h b hb hb', zero_mul]

variable [Algebra.FiniteType K A]

theorem normalized_integral : ∃ u : G.Dist, G.aug u = 1 ∧ ∀ v : G.Aug, u * v.val = 0 := by
  classical
  let := G.finite_first
  let b := Module.finBasis K G.First
  choose x hx using fun i => G.π_surjective (b i)
  choose S c h using fun i => T.monomials_span full sep (x i)
  obtain ⟨u,hu,hu'⟩ := T.finite_integral full sep (Finset.univ.biUnion S)
  refine ⟨u,hu,fun v => Dual.ext fun a => ?_⟩
  suffices (u * v.val).lin = 0 by rw [this]; rfl
  apply b.ext
  intro i
  rw [← hx, h, map_sum, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [map_smul, map_smul]
  by_cases he : G.π (T.monomial j) = 1
  · rw [he, ← Dual.augmentation_apply, map_mul, show G.aug v.val = 0 from v.property, mul_zero, smul_zero]
  · rw [T.first_group_like full sep, hu' j (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hj⟩) he,
      zero_mul, smul_zero]

theorem aug_unit : ∃ e : G.Aug, ∀ v : G.Aug, e * v = v := by
  obtain ⟨u,h,h'⟩ := T.normalized_integral full sep
  refine ⟨⟨1-u, by change G.aug (1-u) = 0; rw [map_sub, map_one, h, sub_self]⟩,fun v => ?_⟩
  apply Subtype.ext
  change (1-u) * v.val = v.val
  rw [sub_mul, one_mul, h', sub_zero]

theorem cup_scalar : Function.Surjective (algebraMap K G.H) := by
  obtain ⟨e,he⟩ := T.aug_unit full sep
  exact Bar.scalar_of_left_unit e he

end AffineGroup.Torus
end
end CharTwo
