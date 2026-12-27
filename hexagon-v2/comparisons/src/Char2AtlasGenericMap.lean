import Char2AtlasRingedMap

/-!
Agreement of regular morphisms with the generic formula. It suffices to
check functions from R once inside the inverse image of the common open.
-/
namespace Char2Atlas.RingedMap
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Q H Y Z R : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [TopologicalSpace Y] [TopologicalSpace Z] {L : Y → Subalgebra K E}
    {M : Z → Subalgebra K Q} {U O : Opens Y}
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing H] {j : Q →+* H} {φ : E →+* H}
    [PreirreducibleSpace Y] [PreirreducibleSpace Z]
    (f : RingedMap L M) (o : Identification L (Base.rings K R E) O)

/-- Comparison on one point of the preimage means equality in the
ambient function field on the coordinate functions. -/
def Agrees (j : Q →+* H) (φ : E →+* H) : Prop :=
  ∃ (x : Z) (h : f.pt x ∈ O), ∀ r : R,
    j ((f.app O (baseOn o.regular le_rfl r)).val ⟨x, h⟩) = φ (algebraMap R E r)

theorem formula (ha : f.Agrees o j φ) (s : Sec L U) (x : Z) (hx : f.pt x ∈ U) :
    j ((f.app U s).val ⟨x, hx⟩) = φ (s.val ⟨f.pt x, hx⟩) := by
  obtain ⟨y, hy, h⟩ := ha
  let V := preimage f.cont U
  let W := preimage f.cont O
  obtain ⟨w, hw, hw'⟩ := nonempty_preirreducible_inter V.isOpen W.isOpen
    ⟨x, hx⟩ ⟨y, hy⟩
  let i : U ⊓ O ≤ U := inf_le_left
  let k : U ⊓ O ≤ O := inf_le_right
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj (nonZeroDivisors R) (s.val ⟨f.pt x, hx⟩)
  let r := baseOn o.regular le_rfl
  have eq : restrict i s * restrict k (r b) = restrict k (r a) := by
    apply sec_ext
    intro u
    change s.val (Opens.inclusion i u) * algebraMap R E b = algebraMap R E a
    rw [constant_field s _ ⟨f.pt x, hx⟩]
    exact he
  have hm := congrArg (f.app (U ⊓ O)) eq
  rw [map_mul, ← f.natural i, ← f.natural k, ← f.natural k] at hm
  have hv := congrArg (fun t : Sec M (preimage f.cont (U ⊓ O)) => j (t.val ⟨w, hw, hw'⟩)) hm
  change j ((f.app U s).val ⟨w, hw⟩ * (f.app O (r b)).val ⟨w, hw'⟩) =
    j ((f.app O (r a)).val ⟨w, hw'⟩) at hv
  rw [map_mul, constant_field (f.app U s) _ ⟨x, hx⟩, constant_field (f.app O (r b)) _ ⟨y, hy⟩,
    constant_field (f.app O (r a)) _ ⟨y, hy⟩, h b, h a] at hv
  apply ((IsLocalization.map_units E b).map φ).mul_right_cancel
  rw [← map_mul, he]
  exact hv

theorem center (rep : Representatives L) (ha : f.Agrees o j φ) (x : Z) :
    Center L (j.comp (M x).val.toRingHom) φ (f.pt x) := by
  obtain ⟨u, hu, he⟩ := f.stalk rep x
  refine ⟨u, hu, ?_⟩
  intro a
  obtain ⟨U, h, s, rfl⟩ := rep (f.pt x) a
  rw [he]
  exact f.formula o ha s x h

end
end Char2Atlas.RingedMap
