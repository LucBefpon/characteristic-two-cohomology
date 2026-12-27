import ProjBridgePowers
import ProjBridgeAlgebra

/-! Nonvanishing means a local generator, equivalently a unit in a
local frame. Affineness below uses the full prime spectrum and all
local rings, as in the quotient atlas. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E Y ι κ : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {D : LineBundleCover P.stalks ι} {n : ℕ}
    {T : κ → Subalgebra K E} [∀ j, IsFractionRing (T j) E]

theorem frame_of_multiple {L : ModSheaf P} {U : Opens Y} {t : L.obj U} {b : P.obj U}
    (h : Frame (b • t)) : Frame t := by
  intro V j
  constructor
  · intro f g e
    apply (h j).injective
    change f • L.res j (b • t) = g • L.res j (b • t)
    rw [L.scale, smul_comm f, smul_comm g]
    exact congrArg ((P.res j b) • ·) e
  · intro s
    obtain ⟨c, hc⟩ := (h j).surjective s
    refine ⟨c * P.res j b, ?_⟩
    change c • L.res j (b • t) = s at hc
    rw [L.scale, ← mul_smul] at hc
    exact hc

def nonvanishing (s : Global D n) : Opens Y := locus (L := powerSheaf D n) s

theorem inverse_at {s : Global D n} {x : Y} (h : x ∈ nonvanishing s)
    (i : ι) (hi : x ∈ D.U i) :
    ∃ w ∈ P.stalks x, w * (s.val i).val ⟨x,trivial,hi⟩ = 1 := by
  obtain ⟨U, hu, hf⟩ := h
  let V := U ⊓ D.U i
  have hv : x ∈ V := ⟨hu,hi⟩
  obtain ⟨w, hw⟩ := (hf (inf_le_left : V ≤ U)).surjective
    (Power.res inf_le_right (Power.basis D n i))
  refine ⟨_,sec_mem (P.toSec V w) ⟨x,hv⟩,?_⟩
  exact (congrArg (fun z : Power D n V => (z.val i).val ⟨x,hv,hi⟩) hw).trans
    (Power.basis_self D n i x hi)

variable (a : P.Cover T)

include a in
theorem mem_nonvanishing_iff (s : Global D n) (x : Y) (i : ι) (hi : x ∈ D.U i) :
    x ∈ nonvanishing s ↔ ∃ w ∈ P.stalks x, w * (s.val i).val ⟨x,trivial,hi⟩ = 1 := by
  refine ⟨fun h => inverse_at h i hi, ?_⟩
  rintro ⟨w, ⟨W, hw, b, rfl⟩, he⟩
  obtain ⟨V,hv,hv',eq⟩ := sec_locally (s.val i) ⟨x,trivial,hi⟩
  let U := W ⊓ V
  have hui : U ≤ D.U i := inf_le_right.trans (hv'.trans inf_le_right)
  let c := P.res (inf_le_left : U ≤ W) b
  have e : c • Power.res (le_top : U ≤ ⊤) s = Power.res hui (Power.basis D n i) := by
    apply Power.ext
    intro j y
    let k := hui y.property.1
    have hgen : (P.toSec U c).val ⟨y.val,y.property.1⟩ = P.gen ⟨x,hw⟩ b :=
      P.compat inf_le_left ⟨y.val,y.property.1⟩ b
    change (P.toSec U c).val ⟨y.val,y.property.1⟩ * (s.val j).val ⟨y.val,trivial,y.property.2⟩ =
      (D.g j i).val ⟨y.val,y.property.2,k⟩ ^ n
    rw [hgen, s.property j i y.val trivial y.property.2 k, mul_left_comm,
      eq ⟨y.val,trivial,k⟩ y.property.1.2, he, mul_one]
  refine ⟨U,⟨hw,hv⟩,frame_of_multiple (b := c) ?_⟩
  change Frame (L := powerSheaf D n) (c • Power.res (le_top : U ≤ ⊤) s)
  rw [e]
  exact Frame.res (Power.frame a D n i) hui

/-- A nonempty affine open with its actual local rings inside E. -/
def AffineOpen (P : GivenSheaf K E Y) (U : Opens Y) : Prop :=
  ∃ (B : Subalgebra K E) (_ : IsFractionRing B E) (c : Affine P.stalks B), c.domain = U

/-- Quasi-compactness and a cover by affine nonvanishing loci of sections
of positive tensor powers. The exponents may vary with the points. -/
def Ample (D : LineBundleCover P.stalks ι) : Prop :=
  CompactSpace Y ∧ ∀ y, ∃ (n : ℕ) (_ : 0 < n) (s : Global D n),
    y ∈ nonvanishing s ∧ AffineOpen P (nonvanishing s)

end ProjBridge
end
