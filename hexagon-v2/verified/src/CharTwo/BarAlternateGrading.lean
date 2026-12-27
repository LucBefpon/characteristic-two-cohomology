import CharTwo.BarAlternateStandard

/-!
# Exhaustion, independence and homogeneous representatives

Every class in the full endomorphism quotient has a unique finite
decomposition into nonnegative degrees. In each degree all ordinary
Hom cocycles are obtained up to a boundary from normalized cochains.
-/

namespace CharTwo.Bar.Alternate
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [Ring A] [Algebra K A] [Module.Finite K A]
  {ε : A →ₐ[K] K} (R : Model ε) {q : ℕ}

theorem grade_independent : iSupIndep R.grade := by
  have h := iSupIndep.map_orderIso (Submodule.orderIsoMapComap (bar R).toLinearEquiv)
    (degree_independent K (V ε))
  have e : (Submodule.orderIsoMapComap (bar R).toLinearEquiv) ∘ degree K (V ε) = R.grade :=
    funext (bar_degree R)
  rwa [e] at h

theorem grade_exhaustive : (⨆ n, R.grade n) = ⊤ := by
  have e : (fun n => (degree K (V ε) n).map (bar R).toLinearMap) = R.grade :=
    funext (bar_degree R)
  rw [← e,← Submodule.map_iSup,degree_exhaustive,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (bar R).surjective

theorem grade_internal : DirectSum.IsInternal R.grade :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (grade_independent R) (grade_exhaustive R)

theorem standard_homotopy_iff (u : E ε) (q : ℕ) :
    (standard ε).HomotopyDegree (standard ε) u q ↔ HomotopyDegree ε u q := by
  cases q with
  | zero =>
    exact ⟨fun h => ⟨fun x hx => h.1 x hx rfl,h.2.2⟩,
      fun h => ⟨fun x hx _ => h.1 x hx,fun x hx =>
        show u (x : I ε) ∈ term ε 0 from by rw [h.1 x hx]; exact Submodule.zero_mem _,
        h.2⟩⟩
  | succ n =>
    change _ ↔ Raises ε u n
    constructor
    · rintro ⟨_,h,k⟩ m x hx
      cases m with
      | zero => rw [zero_add]; exact h x hx
      | succ m => rw [Nat.succ_add,← Nat.add_succ]; exact k m x hx
    intro h
    refine ⟨fun _ _ he => (Nat.succ_ne_zero _ he).elim,?_,?_⟩
    · intro x hx
      have hh := h 0 x hx
      rw [zero_add] at hh
      exact hh
    · intro m x hx
      rw [Nat.add_succ,← Nat.succ_add]
      exact h _ x hx

def barCycle (z : cycles K (V ε)) (hz : z.val ∈ piece K (V ε) q) : (standard ε).Z q :=
  (standard ε).restrict (liftCycles ε z) (lift_degree ε hz)

theorem fromHom_barCycle (u : (standard ε).Comparison R) (z : cycles K (V ε))
    (hz : z.val ∈ piece K (V ε) q) :
    R.fromHom q (R.classOf q (u.onCycles (barCycle z hz))) = bar R (cls K (V ε) z) := by
  rw [← u.natural,(standard ε).fromHom_transport]
  exact congrArg ((standard ε).equiv R)
    ((standard ε).fromHom_restrict (liftCycles ε z) (lift_degree ε hz))

theorem cohomology_representative (u : (standard ε).Comparison R) (x : R.Cohomology q) :
    ∃ z : cycles K (V ε), ∃ hz : z.val ∈ piece K (V ε) q,
      R.classOf q (u.onCycles (barCycle z hz)) = x := by
  have hx := R.fromHom_mem x
  rw [← bar_degree] at hx
  obtain ⟨y,hy,he⟩ := hx
  obtain ⟨z,hz,rfl⟩ := mem_degree.mp hy
  exact ⟨z,hz,R.fromHom_injective q ((fromHom_barCycle R u z hz).trans he)⟩

end
end CharTwo.Bar.Alternate
