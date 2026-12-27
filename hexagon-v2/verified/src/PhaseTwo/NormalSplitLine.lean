import PhaseTwo.DefectGoodSummand

/-! # A projected highest line recovers each geometric row at the identity -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open DefectGood
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {F : G.Flag} {d : F.Data}
    (r : Retract X Y) (p : d.SectionData) (e : d.HeightIso X)
    (u : d.UpperIso X) (h : d.Expansion)

include p in
theorem projected_line {m : ℤ} {i : d.Λ} (hi : d.height i.val = m) (x : d.W Y.rep m) :
    ∃ c : K, r.incl ((d.split Y.rep).proj i.val x.val) = c • (u.monomial i 1).val := by
  rw [(d.split Y.rep).natural (d.split X.rep) r.incl (fun t _ => r.incl_act t)]
  have hh := (d.split X.rep).proj_highest ((p.parameters.contracts p.positive).rational X.rep).1
    (r.incl_level x.property) (i := i.val) hi
  let a := (d.split X.rep).proj i.val (r.incl x.val)
  let z : X.upperFixed F := ⟨a,fun g hg => (X.act_rep g a).symm.trans (hh.2 g hg)⟩
  let c := (u.equiv z).coeff i
  exact ⟨c,((d.split X.rep).proj_same hh.1).symm.trans
    ((u.projected z i).trans (congrArg Subtype.val (u.monomial_smul i c).symm))⟩

theorem detects {m : ℤ} {i : d.Λ} (x : d.W Y.rep m)
    (hn : (r.row e m x i).val 1 ≠ 0) : (d.split Y.rep).proj i.val x.val ≠ 0 := by
  intro hx
  have hz := e.projected_nonzero (i := i) (x := r.liftLevel d m x) hn
  apply hz
  change (d.split X.rep).proj i.val (r.incl x.val) = 0
  rw [← (d.split Y.rep).natural (d.split X.rep) r.incl (fun t _ => r.incl_act t),hx,map_zero]

include p u in
theorem projected_scale {m : ℤ} {i : d.Λ} (hi : d.height i.val = m)
    {y : d.W Y.rep m} (hy : (r.row e m y i).val 1 = 1) (x : d.W Y.rep m) :
    (d.split Y.rep).proj i.val x.val =
      (r.row e m x i).val 1 • (d.split Y.rep).proj i.val y.val := by
  obtain ⟨a,ha⟩ := projected_line r p u hi x
  obtain ⟨b,hb⟩ := projected_line r p u hi y
  have hn : b ≠ 0 := by
    intro hz
    apply detects r e y (i := i) (by rw [hy]; exact one_ne_zero)
    apply r.left_inv.injective
    rw [hb,hz,zero_smul,map_zero]
  have he : (d.split Y.rep).proj i.val x.val = (a/b) • (d.split Y.rep).proj i.val y.val := by
    apply r.left_inv.injective
    rw [ha,map_smul,hb,smul_smul,div_mul_cancel₀ a hn]
  have hz : (r.row e m (x - (a / b) • y) i).val 1 = 0 := by
    by_contra hv
    apply detects r e _ hv
    rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,he,sub_self]
  have hq : (r.row e m x i).val 1 = a / b := by
    rw [map_sub,map_smul] at hz
    change (r.row e m x i).val 1 - (a / b) * (r.row e m y i).val 1 = 0 at hz
    rw [hy,mul_one] at hz
    exact sub_eq_zero.mp hz
  rwa [hq]

include p in
theorem normalized_row {m : ℤ} {i : d.Λ} (hi : i ∈ r.labels h u m) :
    ∃ y : d.W Y.rep m, (r.row e m y i).val 1 = 1 := by
  have hs : d.sectionEntry i (p.normalized i).f ∈ (r.row e m).range :=
    (r.row_range p e u h m).symm ▸ d.support_entry hi _
  obtain ⟨y,hy⟩ := hs
  exact ⟨y,by rw [hy,d.sectionEntry_same,(p.normalized i).norm]⟩

end PhaseTwo.NormalSplit
