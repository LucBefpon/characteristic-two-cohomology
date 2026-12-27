import ProjBridgeRational
import ProjBridgePoles

/-! The pair (line bundle, nonzero section) is the pair (O(D),1),
naturally on all opens. We use a rational frame, but neither a global
frame nor a nowhere-zero section is required. -/
noncomputable section
namespace ProjBridge.Presentation
open TopologicalSpace Char2Atlas ModSheaf CartierData
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {D : LineBundleCover P.stalks ι} {M : CartierData P.stalks}
    {r : ι → E} (h : D.Presentation M r) {n : ℕ} {U V : Opens Y}
    (z : M.piece n) (hz : z.val ≠ 0)

def divide (s : Power D n U) : Tw (zeroIdeal z.property) U :=
  ⟨fun x => value (r := r) s x / z.val, (value_locally h s).map (· / z.val), by
    intro x
    rw [zeroIdeal_poles]
    change M.eqn x.val ^ n * z.val * (value (r := r) s x / z.val) ∈ P.stalks x.val
    rw [mul_assoc, mul_div_cancel₀ _ hz]
    exact value_mem h s x⟩

def restore (v : Tw (zeroIdeal z.property) U) : Power D n U :=
  ⟨fun i => ⟨fun x => r i ^ n * (z.val * v.val ⟨x.val,x.property.1⟩),
    ((tw_locally v).restrict inf_le_left).map (fun w => r i ^ n * (z.val * w)), by
      intro x
      apply ((h.frame i).iff_mem ⟨x.val,x.property.2⟩ _).mp
      rw [← mul_assoc]
      exact (zeroIdeal_poles z.property x.val _).mp (tw_mem v ⟨x.val,x.property.1⟩)⟩, by
    intro i j y hy hi hj
    change r i ^ n * (z.val * v.val ⟨y,hy⟩) =
      _ * (r j ^ n * (z.val * v.val ⟨y,hy⟩))
    rw [← h.ratios i j y hi hj, div_pow, ← mul_assoc (r i ^ n / r j ^ n),
      div_mul_cancel₀ _ (pow_ne_zero n (h.frame j).nz)]⟩

theorem restore_divide (s : Power D n U) : restore h z (divide h z hz s) = s := by
  apply Power.ext
  intro i x
  change r i ^ n * (z.val * (value (r := r) s ⟨x.val,x.property.1⟩ / z.val)) = _
  rw [mul_div_cancel₀ _ hz, value_coord h s _ i x.property.2]

theorem divide_restore (v : Tw (zeroIdeal z.property) U) : divide h z hz (restore h z v) = v := by
  apply tw_ext
  intro x
  obtain ⟨i,hi⟩ := D.cover x.val
  change value (r := r) (restore h z v) x / z.val = v.val x
  rw [value_at h _ x i hi]
  change r i ^ n * (z.val * v.val x) / r i ^ n / z.val = v.val x
  rw [mul_div_cancel_left₀ _ (pow_ne_zero n (h.frame i).nz), mul_div_cancel_left₀ _ hz]

def poleIso : Iso (powerSheaf D n) (poleSheaf (zeroIdeal z.property)) where
  app U := {
    toFun := divide h z hz
    invFun := restore h z
    left_inv := restore_divide h z hz
    right_inv := divide_restore h z hz
    map_add' := by
      intro s t
      apply tw_ext
      intro x
      let i := (D.cover x.val).choose
      have hi := (D.cover x.val).choose_spec
      let u : ↥(U ⊓ D.U i) := ⟨x.val,x.property,hi⟩
      let S : Power D n U := s
      let T : Power D n U := t
      change ((S.val i).val u + (T.val i).val u) / r i ^ n / z.val =
        (S.val i).val u / r i ^ n / z.val + (T.val i).val u / r i ^ n / z.val
      rw [add_div, add_div]
    map_smul' := by
      intro b s
      apply tw_ext
      intro x
      let i := (D.cover x.val).choose
      let u : ↥(U ⊓ D.U i) := ⟨x.val,x.property,(D.cover x.val).choose_spec⟩
      let S : Power D n U := s
      change (P.toSec U b).val x * (S.val i).val u / r i ^ n / z.val =
        (P.toSec U b).val x * ((S.val i).val u / r i ^ n / z.val)
      rw [mul_div_assoc, mul_div_assoc] }
  natural _ _ := rfl

theorem sends_global [PreirreducibleSpace Y] (y : Y) (s : Global D n)
    (hs : (coeff h y n s).val ≠ 0) :
    (poleIso h (coeff h y n s) hs).app ⊤ s = distinguished (zeroIdeal (coeff h y n s).property) := by
  apply tw_ext
  intro x
  change value (r := r) s x / (coeff h y n s).val = 1
  rw [value_global h y, div_self hs]

end ProjBridge.Presentation
end
