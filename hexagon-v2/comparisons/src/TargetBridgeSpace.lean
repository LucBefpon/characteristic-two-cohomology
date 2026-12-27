import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
An explicit locally ringed space over K. Section and stalk rings are independent
types. The two germ axioms express the colimit by representatives and equality
on a neighborhood. No function field or coordinate rings occur in these data.
-/
namespace TargetBridge
open TopologicalSpace
noncomputable section
set_option autoImplicit false

structure LRS (K Y : Type) [Field K] [TopologicalSpace Y] where
  obj : Opens Y → Type
  [ring : ∀ U, CommRing (obj U)]
  [alg : ∀ U, Algebra K (obj U)]
  res : ∀ {U V}, V ≤ U → (obj U →ₐ[K] obj V)
  id : ∀ U (s : obj U), res le_rfl s = s
  comp : ∀ {U V W} (i : V ≤ U) (j : W ≤ V) (s : obj U), res j (res i s) = res (j.trans i) s
  glue : ∀ {U : Opens Y} {ι : Type} (W : ι → Opens Y) (i : ∀ a, W a ≤ U),
    (∀ x : U, ∃ a, x.val ∈ W a) → ∀ s : ∀ a, obj (W a),
    (∀ a b, res (inf_le_left : W a ⊓ W b ≤ W a) (s a) = res inf_le_right (s b)) →
    ∃! t : obj U, ∀ a, res (i a) t = s a
  stalk : Y → Type
  [sring : ∀ y, CommRing (stalk y)]
  [salg : ∀ y, Algebra K (stalk y)]
  [sloc : ∀ y, IsLocalRing (stalk y)]
  germ : ∀ {U : Opens Y} {y : Y}, y ∈ U → obj U →ₐ[K] stalk y
  germ_res : ∀ {U V : Opens Y} {y : Y} (i : V ≤ U) (h : y ∈ V) (s : obj U),
    germ h (res i s) = germ (i h) s
  rep : ∀ (y : Y) (a : stalk y), ∃ (U : Opens Y) (h : y ∈ U) (s : obj U), germ h s = a
  eq : ∀ {U V : Opens Y} {y : Y} (hu : y ∈ U) (hv : y ∈ V) (s : obj U) (t : obj V),
    germ hu s = germ hv t → ∃ (W : Opens Y) (_ : y ∈ W) (i : W ≤ U) (j : W ≤ V), res i s = res j t

attribute [instance] LRS.ring LRS.alg LRS.sring LRS.salg LRS.sloc

namespace LRS
variable {K Y : Type} [Field K] [TopologicalSpace Y] (P : LRS K Y)
    {U V : Opens Y} {y : Y}

theorem ext {s t : P.obj U} (h : ∀ y : Y, ∀ hy : y ∈ U, P.germ hy s = P.germ hy t) :
    s = t := by
  choose W m i j e using fun x : U => P.eq x.property x.property s t (h _ _)
  have a (x z : U) :
      P.res (inf_le_left : W x ⊓ W z ≤ W x) (P.res (i x) s) =
        P.res inf_le_right (P.res (i z) s) := by rw [P.comp, P.comp]
  exact (P.glue W i (fun x => ⟨x, m x⟩) _ a).unique (fun _ => rfl) (fun x => (e x).symm)

/-- A unit at a stalk is a unit after shrinking the given open. -/
theorem unit_near (h : y ∈ U) (s : P.obj U) (hu : IsUnit (P.germ h s)) :
    ∃ (W : Opens Y) (_ : y ∈ W) (i : W ≤ U), IsUnit (P.res i s) := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨V, hv, t, rfl⟩ := P.rep y b
  have hw : y ∈ U ⊓ V := ⟨h, hv⟩
  have he : P.germ hw (P.res inf_le_left s * P.res inf_le_right t) =
      P.germ hw 1 := by rw [map_mul, P.germ_res, P.germ_res, map_one]; exact hb
  obtain ⟨W, m, i, _, e⟩ := P.eq hw hw _ _ he
  rw [map_mul, P.comp, P.comp, map_one] at e
  exact ⟨W, m, i.trans inf_le_left, IsUnit.of_mul_eq_one _ e⟩

/-- Local sections having the desired germs glue to one section on U. -/
theorem realize (v : ∀ x : U, P.stalk x.val)
    (h : ∀ x : U, ∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ≤ U) (s : P.obj W),
      ∀ y : Y, ∀ hy : y ∈ W, P.germ hy s = v ⟨y, i hy⟩) :
    ∃ s : P.obj U, ∀ (y : Y) (hy : y ∈ U), P.germ hy s = v ⟨y, hy⟩ := by
  choose W m i s e using h
  have a (x z : U) :
      P.res (inf_le_left : W x ⊓ W z ≤ W x) (s x) = P.res inf_le_right (s z) := by
    apply P.ext
    intro y hy
    rw [P.germ_res, P.germ_res, e, e]
  obtain ⟨t, ht, _⟩ := P.glue W i (fun x => ⟨x, m x⟩) s a
  refine ⟨t, fun y hy => ?_⟩
  let x : U := ⟨y, hy⟩
  exact (P.germ_res (i x) (m x) t).symm.trans (by rw [ht]; exact e x _ _)

#print axioms ext
#print axioms unit_near
#print axioms realize

end LRS
end
end TargetBridge
