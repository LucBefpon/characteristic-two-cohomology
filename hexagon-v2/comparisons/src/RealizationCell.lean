import RealizationDirections
import CharTwo.SymbolCommonTranslate

/-! # Density of the product of the two contracted halves

An invariant field tangent at every point of the product preserves its
vanishing ideal. The additive curve calculation and the dense generating
subgroup propagate vanishing from the product to all matrix points.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}

def respects (Z : Set (H.Point L)) (x : H.Point L) : Prop :=
  ∀ a : B, (∀ z ∈ Z, z.eval a = 0) → ∀ z ∈ Z, (z*x).eval a = 0

theorem respects_mul {Z : Set (H.Point L)} {x y : H.Point L}
    (hx : respects Z x) (hy : respects Z y) : respects Z (x*y) := by
  intro a ha z hz
  rw [← mul_assoc,← H.regular_apply,← H.regular_right,H.regular_apply]
  apply hx _ _ z hz
  intro u hu
  rw [← H.regular_apply,H.regular_right,H.regular_apply]
  exact hy _ ha u hu

theorem product_preserved (sep : H.separating) {P Q : Subgroup (H.Point L)} {v : H.lie}
    (h : ∀ y ∈ Q, localAd y v ∈ subgroupLie P ⊔ subgroupLie Q) :
    Preserves ((P : Set (H.Point L)) * (Q : Set (H.Point L))) v := by
  rintro a ha _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp (h y hy)
  rw [← H.regular_apply,← H.regular_right,Cartier.conjugate,Cartier.value sep,← he]
  change p.val.lin _ + q.val.lin _ = 0
  refine (congrArg₂ (·+·) (hp _ ?_) (hq _ ?_)).trans (add_zero _)
  · intro u hu
    rw [← H.regular_apply,H.regular_left,inv_inv,H.regular_right,H.regular_apply]
    exact ha _ ⟨_,P.mul_mem hx hu,_,hy,rfl⟩
  intro u hu
  rw [← H.regular_apply,H.regular_left,inv_inv,H.regular_right,H.regular_apply,mul_assoc]
  exact ha _ ⟨_,hx,_,Q.mul_mem hu hy,rfl⟩

namespace Operators
open MatrixHull
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {M : Type} [CharZero L]
  [AddCommGroup M] [Module L M] [Module.Finite L M] (S : Operators d L M)

theorem cell_preserved (hp : d.PositiveHeights) {v : S.algebraic.lie}
    (hv : tangent S.group v ∈ S.space) : Preserves (S.T.cell d.twiceRho) v := by
  apply product_preserved (separating S.group)
  intro y _
  have h := S.brackets_split hp (S.all_stable y hv)
  rw [← MatrixHull.tangent_ad,directions,directions,← Submodule.map_sup] at h
  obtain ⟨w,hw,he⟩ := h
  rwa [← tangent_injective S.group he]

theorem flow_respects (hp : d.PositiveHeights) {Y : Module.End L M}
    (h : IsNilpotent Y) (hm : ∀ t : L, flow h t ∈ S.group) (hy : Y ∈ S.space) (t : L) :
    respects (S.T.cell d.twiceRho) (curve h hm t) := by
  obtain ⟨P,v,hP,hv,he⟩ := curve_path h hm
  intro a ha z hz
  rw [← hP]
  exact additive_vanish (separating S.group) (by rw [hP,curve_zero])
    (fun x y => by rw [hP,hP,hP,curve_add]) hv
    (S.cell_preserved hp (by rwa [he])) hz ha t

theorem generators_respect (hp : d.PositiveHeights) {u : (Module.End L M)ˣ} (hu : u ∈ S.group) :
    respects (S.T.cell d.twiceRho) (point S.group ⟨u,hu⟩) := by
  let Z := S.T.cell d.twiceRho
  let R (v : (Module.End L M)ˣ) := ∀ hv : v ∈ S.group, respects Z (point S.group ⟨v,hv⟩)
  have mul {v w : (Module.End L M)ˣ} (hv : v ∈ S.group) (hw : w ∈ S.group)
      (hr : R v) (hs : R w) : R (v*w) := by
    intro _
    have he := respects_mul (hr hv) (hs hw)
    rw [← map_mul] at he
    exact he
  have tor (t : TorusPoints L F.rank) : R (S.torus t) := by
    rintro _ a ha _ ⟨x,hx,y,hy,rfl⟩
    change (x*y*S.T.τ t).eval a = 0
    rw [mul_assoc]
    exact ha _ ⟨x,hx,_,(S.T.half (-d.twiceRho)).mul_mem hy (S.T.torus_half _ ⟨t,rfl⟩),rfl⟩
  have pos (i : Node d) (t : L) : R (flow (S.nil_rise i) t) :=
    fun _ => S.flow_respects hp (S.nil_rise i) (S.rise_mem i) (S.positive_le (Nest.letter (R := S.rise) i).mem) t
  have neg (i : Node d) (t : L) : R (flow (S.nil_fall i) t) :=
    fun _ => S.flow_respects hp (S.nil_fall i) (S.fall_mem i) (S.negative_le (Nest.letter (R := S.fall) i).mem) t
  have both : R u ∧ R u⁻¹ := by
    induction hu using Subgroup.closure_induction with
    | one => rw [inv_one,← map_one S.torus];exact ⟨tor _,tor _⟩
    | inv x _ ih => rw [inv_inv];exact ih.symm
    | mul x y hx hy ih jh =>
      rw [mul_inv_rev]
      exact ⟨mul hx hy ih.1 jh.1,mul (S.group.inv_mem hy) (S.group.inv_mem hx) jh.2 ih.2⟩
    | mem v hv =>
      rcases hv with ⟨t,rfl⟩|⟨i,t,rfl⟩|⟨i,t,rfl⟩
      · rw [← map_inv];exact ⟨tor _,tor _⟩
      · rw [← flow_neg];exact ⟨pos _ _,pos _ _⟩
      rw [← flow_neg];exact ⟨neg _ _,neg _ _⟩
  exact both.1 hu

theorem dense_cell (hp : d.PositiveHeights) (a : Coord S.group)
    (ha : ∀ x ∈ S.T.cell d.twiceRho, x.eval a = 0) : a = 0 := by
  have h1 : 1 ∈ S.T.cell d.twiceRho :=
    ⟨1,(S.T.half _).one_mem,1,(S.T.half _).one_mem,one_mul _⟩
  apply tests S.group
  intro u
  have h := S.generators_respect hp u.property a ha 1 h1
  rw [one_mul] at h
  exact h.trans (map_zero _).symm

#print axioms product_preserved
#print axioms dense_cell
end Operators
end PhaseTwo.Manuscript.Forms.Construction
