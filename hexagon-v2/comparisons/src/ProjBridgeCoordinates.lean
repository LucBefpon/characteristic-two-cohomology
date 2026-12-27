import ProjBridgeModules
import Char2AtlasTransition

/-!
Tensor-power sections from transition functions. The coefficients on a
chart are functions on its intersection with the given open. The product
is defined coefficientwise before the rational presentation is chosen.
-/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} (D : LineBundleCover P.stalks ι) (n : ℕ) (U : Opens Y)

def coefficients : Submodule K (∀ i, Sec P.stalks (U ⊓ D.U i)) where
  carrier := {s | ∀ i j y (h : y ∈ U) (hi : y ∈ D.U i) (hj : y ∈ D.U j),
    (s i).val ⟨y,h,hi⟩ = (D.g i j).val ⟨y,hi,hj⟩ ^ n * (s j).val ⟨y,h,hj⟩}
  zero_mem' _ _ _ _ _ _ := (mul_zero _).symm
  add_mem' := by
    intro s t hs ht i j y h hi hj
    exact (congrArg₂ (· + ·) (hs i j y h hi hj) (ht i j y h hi hj)).trans (mul_add _ _ _).symm
  smul_mem' := by
    intro k s hs i j y h hi hj
    exact (congrArg (k • ·) (hs i j y h hi hj)).trans (mul_smul_comm _ _ _).symm

abbrev Power := ↥(coefficients D n U)

namespace Power
variable {D n U} {m : ℕ} {V W : Opens Y}

theorem ext {s t : Power D n U} (h : ∀ i x, (s.val i).val x = (t.val i).val x) : s = t :=
  Subtype.ext (funext fun i => sec_ext (h i))

def res (h : V ≤ U) : Power D n U →+ Power D n V where
  toFun s := ⟨fun i => restrict (inf_le_inf_right _ h) (s.val i),
    fun i j y hy hi hj => s.property i j y (h hy) hi hj⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def scale (a : P.obj U) (s : Power D n U) : Power D n U :=
  ⟨fun i => restrict inf_le_left (P.toSec U a) * s.val i, by
    intro i j y h hi hj
    change (P.toSec U a).val ⟨y,h⟩ * (s.val i).val ⟨y,h,hi⟩ =
      _ * ((P.toSec U a).val ⟨y,h⟩ * (s.val j).val ⟨y,h,hj⟩)
    rw [s.property i j y h hi hj, mul_left_comm]⟩

instance module : Module (P.obj U) (Power D n U) where
  smul := scale
  one_smul s := ext fun i x => by
    change (P.toSec U 1).val ⟨x.val,x.property.1⟩ * (s.val i).val x = _
    rw [map_one]; exact one_mul _
  mul_smul a b s := ext fun i x => by
    change (P.toSec U (a*b)).val ⟨x.val,x.property.1⟩ * (s.val i).val x = _
    rw [map_mul]; exact mul_assoc _ _ _
  smul_zero a := ext fun _ _ => mul_zero _
  smul_add a s t := ext fun _ _ => mul_add _ _ _
  zero_smul s := ext fun i x => by
    change (P.toSec U 0).val ⟨x.val,x.property.1⟩ * (s.val i).val x = _
    rw [map_zero]; exact zero_mul _
  add_smul a b s := ext fun i x => by
    change (P.toSec U (a+b)).val ⟨x.val,x.property.1⟩ * (s.val i).val x = _
    rw [map_add]; exact add_mul _ _ _

theorem scale_val (a : P.obj U) (s : Power D n U) (i : ι) (x : ↥(U ⊓ D.U i)) :
    ((a • s).val i).val x = (P.toSec U a).val ⟨x.val,x.property.1⟩ * (s.val i).val x := rfl

theorem scale_res (h : V ≤ U) (a : P.obj U) (s : Power D n U) :
    res h (a • s) = P.res h a • res h s := by
  apply ext
  intro i x
  rw [scale_val, P.natural]
  rfl

def mul (s : Power D n U) (t : Power D m U) : Power D (n+m) U :=
  ⟨fun i => s.val i * t.val i, by
    intro i j y h hi hj
    change (s.val i).val ⟨y,h,hi⟩ * (t.val i).val ⟨y,h,hi⟩ =
      _ * ((s.val j).val ⟨y,h,hj⟩ * (t.val j).val ⟨y,h,hj⟩)
    rw [s.property i j y h hi hj, t.property i j y h hi hj, pow_add, mul_mul_mul_comm]⟩

def unit (D : LineBundleCover P.stalks ι) (U : Opens Y) : Power D 0 U :=
  ⟨fun _ => 1, fun _ _ _ _ _ _ => by rw [pow_zero, one_mul]; rfl⟩

theorem mul_res (h : V ≤ U) (s : Power D n U) (t : Power D m U) :
    mul (res h s) (res h t) = res h (mul s t) := rfl

theorem glue {κ : Type} (W : κ → Opens Y) (sub : ∀ k, W k ≤ U)
    (cover : ∀ x : U, ∃ k, x.val ∈ W k) (s : ∀ k, Power D n (W k))
    (e : ∀ k l, res (inf_le_left : W k ⊓ W l ≤ W k) (s k) = res inf_le_right (s l)) :
    ∃! t : Power D n U, ∀ k, res (sub k) t = s k := by
  have h (i : ι) : ∃! t : Sec P.stalks (U ⊓ D.U i), ∀ k,
      restrict (inf_le_inf_right (D.U i) (sub k)) t = (s k).val i := by
    apply Char2Atlas.sheaf (fun k => W k ⊓ D.U i) (fun k => inf_le_inf_right _ (sub k))
    · intro x
      obtain ⟨k, hk⟩ := cover ⟨_,x.property.1⟩
      exact ⟨k,hk,x.property.2⟩
    intro k l
    apply sec_ext
    intro x
    exact congrArg (fun z : Power D n (W k ⊓ W l) =>
      (z.val i).val ⟨x.val,⟨x.property.1.1,x.property.2.1⟩,x.property.1.2⟩) (e k l)
  choose t ht using fun i => (h i).exists
  refine ⟨⟨t, ?_⟩, fun k => Subtype.ext (funext fun i => ht i k), ?_⟩
  · intro i j y hy hi hj
    obtain ⟨k, hk⟩ := cover ⟨y,hy⟩
    have he := (s k).property i j y hk hi hj
    rw [← ht i k, ← ht j k] at he
    exact he
  · intro u hu
    refine Subtype.ext (funext fun i => (h i).unique (fun k => ?_) (ht i))
    exact congrArg (fun z : Power D n (W k) => z.val i) (hu k)

end Power

def powerSheaf : ModSheaf P where
  obj := Power D n
  res := Power.res
  id _ := rfl
  comp _ _ _ := rfl
  scale := Power.scale_res
  glue := Power.glue

end ProjBridge
end
