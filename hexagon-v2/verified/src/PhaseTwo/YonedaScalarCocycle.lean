import PhaseTwo.YonedaScalarRestriction

/-! # The change of cohomology class on a scalar-extended Yoneda diagram -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 200000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist finiteAug

local notation "E" => G.extendField L
local notation "ε" => G.aug
local notation "θ" => AffineGroup.aug (G.extendField L)
local notation "F" => G.scalarDist L
local notation "κ" => G.barChange_semilinear L
local notation "B" => AffineGroup.Dist (G.extendField L)
variable {X Y Z : Obj G.Dist} {X' Y' Z' : Obj B} {n : ℕ}

def coefficient (u : L →ₗ[K] K) : Projection ε θ F where
  proj := down G u
  add := down_add G u
  act := down_act G u
  term := down_term G u
  diff := down_d G u

theorem restrict_into (u : L →ₗ[K] K) (z : Cycle θ) :
    restrict (coefficient G u) (triv G) (into θ z) = into ε ((κ).coeffCycle u z) := by
  apply LinearMap.ext
  intro x
  change down G u (algebraMap K L (val ε x) • embed θ z.val) =
    val ε x • embed ε ((κ).coeff u z.val)
  apply Coind.ext
  intro a
  rw [down_apply,Coind.smul_apply,Coind.smul_apply,coeff_scale,embed_apply,
    G.scalarDist_aug,coeff_scale,embed_apply]

theorem restrict_unit (u : L →ₗ[K] K) :
    restrict (coefficient G u) (triv G) (unitMap θ) = u 1 • unitMap ε := by
  rw [unitMap,restrict_into,unitMap,← into_scale]
  apply congrArg (into ε)
  apply Subtype.ext
  have t := (κ).coeff_smul u 1 1
  rw [map_one,one_smul] at t
  exact t

omit [Algebra.FiniteType K A] in
theorem diagram_iff {x : Extension ε n} {y : Extension θ n} :
    BaseChange G x y ↔ Diagram K L (triv G) x y := by
  cases x <;> cases y <;> exact Iff.rfl

theorem coeff_class {x : Extension ε n} {y : Extension θ n}
    (c : BaseChange G x y) {z : Cycle ε} {w : Cycle θ}
    (hz : x.Checks z) (hw : y.Checks w) (u : L →ₗ[K] K) :
    cls K (V ε) ((κ).coeffCycle u w) = u 1 • cls K (V ε) z :=
  diagram_class (coefficient G u) (triv G) (u 1) ((κ).coeffCycle u)
    (restrict_into G u) (restrict_unit G u) (fun {_ _} hw => coeff_piece G u hw)
    ((diagram_iff G).mp c) hz hw

theorem coeff_cycle (z : Cycle ε) (u : L →ₗ[K] K) :
    (κ).coeffCycle u ((G.barChange L).cycle z) = u 1 • z := by
  apply Subtype.ext
  have t := (κ).coeff_smul u 1 z.val
  rw [one_smul] at t
  exact t

theorem cycle_eq {z : Cycle ε} {w : Cycle θ}
    (p : ∀ u : L →ₗ[K] K, cls K (V ε) ((κ).coeffCycle u w) = u 1 • cls K (V ε) z) :
    G.scalarBarH L (cls K (V ε) z) = cls L (V θ) w := by
  let v := w - (G.barChange L).cycle z
  have hv (u : L →ₗ[K] K) : cls K (V ε) ((κ).coeffCycle u v) = 0 := by
    have r : (κ).coeffCycle u v =
        (κ).coeffCycle u w - (κ).coeffCycle u ((G.barChange L).cycle z) :=
      Subtype.ext (map_sub ((κ).coeff u) w.val ((G.barChange L).cycle z).val)
    rw [r,coeff_cycle,map_sub,map_smul,p,sub_self]
  change cls L (V θ) ((G.barChange L).cycle z) = cls L (V θ) w
  rw [eq_comm,← sub_eq_zero,← map_sub]
  change cls L (V θ) v = 0
  obtain ⟨s,hs⟩ := (κ).expand_cycle v
  rw [← hs,map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul,← Change.cohomology_cls,hv,map_zero,smul_zero]

theorem value {x : Extension ε n} {y : Extension θ n} (c : BaseChange G x y) :
    G.scalarBarH L x.value = y.value := by
  obtain ⟨z,hz⟩ := x.checks_some
  obtain ⟨w,hw⟩ := y.checks_some
  rw [hz.value_eq,hw.value_eq]
  exact cycle_eq G (coeff_class G c hz hw)

end
end PhaseTwo.YonedaScalar
