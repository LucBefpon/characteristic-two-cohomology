import TargetBridgeGeneric

/-! Restriction to a generalization, constructed on representatives.
For a point on a domain chart it is injective. -/
namespace TargetBridge
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K Y : Type} [Field K] [TopologicalSpace Y] (P : LRS K Y)
    {x y : Y} {U V : Opens Y}

namespace LRS

theorem gen_rep (h : x ⤳ y) (a : P.stalk y) :
    ∃ b : P.stalk x, ∀ (V : Opens Y) (hv : y ∈ V) (t : P.obj V),
      P.germ hv t = a → b = P.germ (h.mem_open V.isOpen hv) t := by
  obtain ⟨U, hu, s, rfl⟩ := P.rep y a
  refine ⟨P.germ (h.mem_open U.isOpen hu) s, fun V hv t ht => ?_⟩
  obtain ⟨W, hw, i, j, e⟩ := P.eq hu hv s t ht.symm
  have ex := congrArg (P.germ (h.mem_open W.isOpen hw)) e
  rw [P.germ_res, P.germ_res] at ex
  exact ex

theorem gen_exists (h : x ⤳ y) :
    ∃ f : P.stalk y →ₐ[K] P.stalk x, ∀ (V : Opens Y) (hv : y ∈ V) (t : P.obj V),
      f (P.germ hv t) = P.germ (h.mem_open V.isOpen hv) t := by
  choose f hf using P.gen_rep h
  have e (U : Opens Y) (hu : y ∈ U) (t : P.obj U) :
      f (P.germ hu t) = P.germ (h.mem_open U.isOpen hu) t := hf _ U hu t rfl
  have pair (a b : P.stalk y) : ∃ (W : Opens Y) (m : y ∈ W) (s t : P.obj W),
      P.germ m s = a ∧ P.germ m t = b := by
    obtain ⟨U, hu, s, rfl⟩ := P.rep y a
    obtain ⟨V, hv, t, rfl⟩ := P.rep y b
    exact ⟨U ⊓ V, ⟨hu, hv⟩, P.res inf_le_left s, P.res inf_le_right t,
      P.germ_res _ _ _, P.germ_res _ _ _⟩
  refine ⟨{ toFun := f
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_ }, e⟩
  · simpa only [map_one] using e ⊤ trivial 1
  · intro a b
    obtain ⟨W, m, s, t, rfl, rfl⟩ := pair a b
    rw [← map_mul, e, map_mul, e, e]
  · simpa only [map_zero] using e ⊤ trivial 0
  · intro a b
    obtain ⟨W, m, s, t, rfl, rfl⟩ := pair a b
    rw [← map_add, e, map_add, e, e]
  · intro k
    simpa only [AlgHom.commutes] using e ⊤ trivial (algebraMap K _ k)

def genMap (h : x ⤳ y) : P.stalk y →ₐ[K] P.stalk x := (P.gen_exists h).choose

theorem gen_germ (h : x ⤳ y) (hy : y ∈ U) (s : P.obj U) :
    P.genMap h (P.germ hy s) = P.germ (h.mem_open U.isOpen hy) s :=
  (P.gen_exists h).choose_spec U hy s

end LRS

variable {P} {R : Type} [CommRing R] [Algebra K R] (c : Chart P R U)

theorem Chart.gen_eval (h : x ⤳ y) (hy : y ∈ U) (r : R) :
    P.genMap h (c.eval ⟨y, hy⟩ r) = c.eval ⟨x, h.mem_open U.isOpen hy⟩ r :=
  P.gen_germ h hy _

include c in
theorem Chart.gen_injective [IsDomain R] (h : x ⤳ y) (hy : y ∈ U) :
    Function.Injective (P.genMap h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  obtain ⟨a, b, hb, e⟩ := c.present ⟨y, hy⟩ s
  have ha : a = 0 := by
    apply c.eval_injective ⟨x, h.mem_open U.isOpen hy⟩
    rw [← c.gen_eval h hy, ← e, map_mul, hs, zero_mul, map_zero]
  rw [ha, map_zero] at e
  exact ((c.unit _ _).mpr hb).mul_right_cancel (e.trans (zero_mul _).symm)

#print axioms LRS.genMap
#print axioms Chart.gen_injective

end
end TargetBridge
