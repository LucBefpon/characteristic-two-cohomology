import SpringerAffineGlobal

/-!
# The dual of a line in rational coordinates

A section of the dual must multiply *all* sections on every subopen
into regular functions. Its local frames are reciprocal to those of
the original line. Global sections of the two multiply to one.
-/
noncomputable section
namespace SpringerAffine.Fractional
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard.Grading
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 110000

variable {R : Type} [CommRing R] [IsDomain R] {U V : Open R} {p : Space R}
    {x y : F R} (S : Fractional R)

def dualSpace (U : Open R) : Submodule R (F R) where
  carrier := {z | ∀ V : Open R, V ≤ U → ∀ a ∈ S.space V, z*a ∈ Regular V}
  zero_mem' V _ a _ := by rw [zero_mul]; exact (Regular V).zero_mem
  add_mem' {z w} hz hw V h a ha := by
    rw [add_mul]
    exact (Regular V).add_mem (hz V h a ha) (hw V h a ha)
  smul_mem' r z hz V h a ha := by
    rw [smul_mul_assoc]
    exact (Regular V).smul_mem r (hz V h a ha)

theorem dual_frame (hx : Frame S.space U x) : Frame S.dualSpace U x⁻¹ := by
  refine ⟨inv_ne_zero hx.1,?_⟩
  intro V h z
  constructor
  · intro hz W hw a ha
    have hq := (hx.iff_div (hw.trans h)).mp ha
    rw [mul_assoc,mul_comm x⁻¹,←div_eq_mul_inv]
    exact reg_mul (restrict hw hz) hq
  intro hz
  have hm := hz V le_rfl x (hx.mem h)
  rwa [mul_assoc,inv_mul_cancel₀ hx.1,mul_one] at hm

def dual : Fractional R where
  space := S.dualSpace
  shrink := fun _ _ h _ hz W hw => hz W (hw.trans h)
  assemble := by
    intro U z h W hw a ha p hp
    obtain ⟨V,hp',_,hv⟩ := h p (hw hp)
    exact hv (W ⊓ V) inf_le_right a (S.shrink inf_le_left ha) p ⟨hp,hp'⟩
  chart p := by
    obtain ⟨U,hp,x,hx⟩ := S.chart p
    exact ⟨U,hp,x⁻¹,S.dual_frame hx⟩

theorem global_product : S.space ⊤ * S.dual.space ⊤ = 1 := by
  apply le_antisymm
  · refine Submodule.mul_le.mpr ?_
    intro x hx y hy
    have h : y*x ∈ On 1 ⊤ := hy ⊤ le_rfl x hx
    rwa [on_top,mul_comm] at h
  rw [Submodule.one_le,←on_top (S.space ⊤ * S.dual.space ⊤)]
  intro p _
  obtain ⟨U,hp,x,hx⟩ := S.chart p
  have hu := hx.mem le_rfl
  have hv : x⁻¹ ∈ S.dual.space U := (S.dual_frame hx).mem le_rfl
  rw [S.recover U] at hu
  rw [S.dual.recover U] at hv
  have e := on_mul hu hv
  rw [mul_inv_cancel₀ hx.1] at e
  exact e p hp

def global : FractionUnits R :=
  ⟨S.space ⊤,S.dual.space ⊤,S.global_product,(mul_comm _ _).trans S.global_product⟩

theorem global_line : PhaseTwo.ManuscriptPicard.Lines.Line R (S.space ⊤) :=
  PhaseTwo.ManuscriptPicard.Lines.invertible S.global

theorem restriction (U : Open R) : S.space U = (fromIdeal S.global).space U :=
  S.recover U

theorem inverse_frame {I : FractionUnits R} (h : Frame (On I.val) U x) :
    Frame (On I.inv) U x⁻¹ := by
  have he : (fromIdeal I).global = I := Units.ext (on_top I.val)
  have hf : Frame (fromIdeal I).dual.space U x⁻¹ := (fromIdeal I).dual_frame h
  have heq : (fromIdeal I).dual.space = On I.inv := by
    funext V
    rw [recover]
    change On (fromIdeal I).global.inv V = _
    rw [he]
  rwa [heq] at hf

theorem tensor_frame {I J : FractionUnits R}
    (h : Frame (On I.val) U x) (k : Frame (On J.val) U y) :
    Frame (On (I*J).val) U (x*y) := by
  refine ⟨mul_ne_zero h.1 k.1,?_⟩
  intro V hv z
  constructor
  · intro hz
    exact reg_mul hz (on_mul (h.mem hv) (k.mem hv))
  intro hz
  have hi := on_mul ((inverse_frame h).mem hv) ((inverse_frame k).mem hv)
  have hm : z*(x*y)*(x*y)⁻¹ ∈ On ((I*J)*(I*J)⁻¹).val V := by
    rw [mul_inv]
    exact on_mul hz (show x⁻¹*y⁻¹ ∈ On ((I*J)⁻¹).val V from by
      change _ ∈ On (J.inv * I.inv) V
      rw [mul_comm J.inv]; exact hi)
  rw [mul_inv_cancel_right₀ (mul_ne_zero h.1 k.1),mul_inv_cancel] at hm
  exact hm

#print axioms dual_frame
#print axioms global_product
#print axioms global_line
#print axioms restriction
#print axioms tensor_frame
end SpringerAffine.Fractional
