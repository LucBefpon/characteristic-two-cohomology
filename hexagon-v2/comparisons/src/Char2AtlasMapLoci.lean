import Char2AtlasAffineCenter
import Char2AtlasContinuity

/-!
Recover continuity of centers in a varying local source. A rational
function may become regular after pullback even if it was not regular on
the target. Only simultaneous regularity of a whole chart is used.
-/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Q H Y Z ι : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [CommRing H] {M : Z → Subalgebra K Q} {j : Q →+* H} {φ : E →+* H}

def SameScalars (K : Type) [Field K] [Algebra K Q] [Algebra K E] (j : Q →+* H) (φ : E →+* H) :
    Prop := ∀ a : K, j (algebraMap K Q a) = φ (algebraMap K E a)

namespace SameScalars
variable (h : SameScalars K j φ)

def regular (h : SameScalars K j φ) (M : Z → Subalgebra K Q) (x : Z) : Subalgebra K E where
  carrier := {z | ∃ a : M x, j (a : Q) = φ z}
  algebraMap_mem' a := ⟨algebraMap K (M x) a, h a⟩
  add_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [Subalgebra.coe_add, map_add, hu, hv, map_add]⟩
  mul_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by rw [Subalgebra.coe_mul, map_mul, hu, hv, map_mul]⟩

theorem lifts (hj : Function.Injective j) {B : Subalgebra K E} {x : Z}
    (hB : B ≤ h.regular M x) :
    ∃ u : B →ₐ[K] M x, ∀ b, j (u b) = φ b := by
  have hs (b : B) : ∃ a : M x, j (a : Q) = φ b := hB b.property
  choose u hu using hs
  refine ⟨{ toFun := u
            map_zero' := Subtype.ext (hj ?_)
            map_one' := Subtype.ext (hj ?_)
            map_add' := fun a b => Subtype.ext (hj ?_)
            map_mul' := fun a b => Subtype.ext (hj ?_)
            commutes' := fun a => Subtype.ext (hj ?_) }, hu⟩
  · rw [hu, Subalgebra.coe_one, Subalgebra.coe_one, map_one, map_one]
  · rw [hu, Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, map_mul, hu, hu]
  · rw [hu, Subalgebra.coe_zero, Subalgebra.coe_zero, map_zero, map_zero]
  · rw [hu, Subalgebra.coe_add, Subalgebra.coe_add, map_add, map_add, hu, hu]
  · exact (hu _).trans (h _).symm

variable [TopologicalSpace Z]

theorem isOpen_regular {κ : Type} {A : κ → Subalgebra K Q} {d : ∀ i, Affine M (A i)}
    (cover : ∀ x, ∃ i, x ∈ (d i).domain) (z : E) :
    IsOpen {x | z ∈ h.regular M x} := by
  have he : {x | z ∈ h.regular M x} = ⋃ a : {a : Q // j a = φ z}, {x | a.val ∈ M x} := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨a, ha⟩ => ⟨⟨a, ha⟩, a.property⟩, fun ⟨a, ha⟩ => ⟨⟨_, ha⟩, a.property⟩⟩
  rw [he]
  exact isOpen_iUnion fun _ => Char2Atlas.isOpen_regular cover _

variable [TopologicalSpace Y] [PreirreducibleSpace Y] {L : Y → Subalgebra K E}
    [∀ y, IsLocalRing (L y)] [∀ z, IsLocalRing (M z)]
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}
    {f : Z → Y}

omit [TopologicalSpace Z] in
theorem landing (hj : Function.Injective j) (sep : ClosedDiagonal c)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) (x : Z)
    (hx : Center L (j.comp (M x).val.toRingHom) φ (f x)) (i : ι) :
    f x ∈ (c i).domain ↔ T i ≤ h.regular M x := by
  constructor
  · intro hi z hz
    obtain ⟨u, _, hu⟩ := hx
    exact ⟨_, hu ⟨z, (c i).le_at hi hz⟩⟩
  · intro hi
    obtain ⟨u, hu⟩ := h.lifts hj hi
    have hc := (c i).center (j := j.comp (M x).val.toRingHom) (φ := φ) u hu
    have he := sep.unique_center cover (j := j.comp (M x).val.toRingHom)
      (fun _ _ e => Subtype.ext (hj e)) hc hx
    exact ⟨_, he⟩

omit [TopologicalSpace Z] [PreirreducibleSpace Y] [∀ z, IsLocalRing (M z)] in
theorem basic (hj : Function.Injective j) (x : Z)
    (hx : Center L (j.comp (M x).val.toRingHom) φ (f x))
    (i : ι) (b : T i) (hb : (b : E) ≠ 0) :
    f x ∈ (c i).basic b ↔ f x ∈ (c i).domain ∧ (b : E)⁻¹ ∈ h.regular M x := by
  rw [(c i).basic_iff hb]
  obtain ⟨u, hu, e⟩ := hx
  refine ⟨fun ⟨hy, hm⟩ => ⟨hy, _, e ⟨_, hm⟩⟩, ?_⟩
  rintro ⟨hy, w, hw⟩
  let a : L (f x) := ⟨b, (c i).le_at hy b.property⟩
  have unit : IsUnit (u a) := by
    apply IsUnit.of_mul_eq_one w
    apply Subtype.ext
    apply hj
    have he : j (u a : Q) = φ b := e a
    rw [Subalgebra.coe_mul, map_mul, he, hw, ← map_mul, mul_inv_cancel₀ hb,
        map_one, Subalgebra.coe_one, map_one]
  obtain ⟨v, hv⟩ := (hu.map_nonunit a unit).exists_right_inv
  have he : (v : E) = (b : E)⁻¹ := by
    apply mul_left_cancel₀ hb
    exact (show (b : E) * v = 1 from congrArg Subtype.val hv).trans (mul_inv_cancel₀ hb).symm
  exact ⟨hy, he ▸ v.property⟩

end SameScalars
end
end Char2Atlas
