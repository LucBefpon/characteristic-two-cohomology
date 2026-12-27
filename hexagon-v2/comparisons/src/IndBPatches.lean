import IndBCell

/-!
An open-immersion criterion for the multiplication map. Translating a
generic free patch by both factors covers the whole source. Faithfully
flat descent and uniqueness then identify its image over every algebra.
-/
noncomputable section
namespace IndB.Cell
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {U : AffineGroup K C}
  {D : AffineGroup K B}

def left (g : G.Point K) : A ≃ₐ[K] A :=
  AlgEquiv.ofAlgHom (Arc.leftPull g) (Arc.leftPull g⁻¹)
    (by rw [←Arc.leftPull_mul,mul_inv_cancel,Arc.leftPull_one])
    (by rw [←Arc.leftPull_mul,inv_mul_cancel,Arc.leftPull_one])

def right (g : G.Point K) : A ≃ₐ[K] A :=
  AlgEquiv.ofAlgHom (G.rightPull g) (G.rightPull g⁻¹)
    (by rw [←G.rightPull_mul,mul_inv_cancel,G.rightPull_one])
    (by rw [←G.rightPull_mul,inv_mul_cancel,G.rightPull_one])

theorem left_eval (a : A) (g : G.Point K) (x : G.Point R) :
    x.eval (left g a) = ((base R g)⁻¹*x).eval a := by
  change (Point.extend x.eval ((base A g)⁻¹ * G.generic)).eval a = _
  rw [map_mul,map_inv,extend_base,extend_generic]

theorem right_eval (a : A) (g : G.Point K) (x : G.Point R) :
    x.eval (right g a) = (x*base R g).eval a := by
  change (Point.extend x.eval (G.generic * base A g)).eval a = _
  rw [map_mul,extend_base,extend_generic]

theorem left_K (a : A) (g x : G.Point K) : x.eval (left g a) = (g⁻¹*x).eval a :=
  G.regular_left a g x

theorem right_K (a : A) (g x : G.Point K) : x.eval (right g a) = (x*g).eval a :=
  G.regular_right a g x

private theorem slide (u x : U.Point K) (b y : D.Point K) (m : C ⊗[K] B) :
    productMap x.eval y.eval (Algebra.TensorProduct.congr (left u) (right b) m) =
      productMap (u⁻¹*x).eval (y*b).eval m := by
  induction m using TensorProduct.inductionOn with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | tmul c a =>
    change productMap x.eval y.eval (left u c ⊗ₜ[K] right b a) = _
    rw [productMap_apply_tmul,productMap_apply_tmul,left_K,right_K]

variable (i : U.Hom G) (j : D.Hom G)

def patches : Set A := {a | a ≠ 0 ∧ BasicOn (pull i j) a}

structure OpenCell : Prop where
  dense : Function.Injective (pull i j)
  unique : Unique i j
  integral : IsDomain (C ⊗[K] B)
  upper : U.separating
  lower : D.separating

namespace OpenCell
variable {i j} (h : OpenCell i j)
include h

theorem move (u : U.Point K) (b : D.Point K) {a : A} (ha : a ∈ patches i j) :
    left (i.point u) (right (j.point b) a) ∈ patches i j := by
  let e := (right (j.point b)).trans (left (i.point u))
  let m := Algebra.TensorProduct.congr (left u) (right b)
  refine ⟨(map_ne_zero_iff e e.injective).mpr ha.1,ha.2.translate e m ?_⟩
  intro t
  apply product_ext h.upper h.lower
  intro x y
  change productMap x.eval y.eval (Algebra.TensorProduct.congr (left u) (right b) _) =
    productMap x.eval y.eval (pull i j (left (i.point u) (right (j.point b) t)))
  rw [slide,eval_pull_apply,eval_pull_apply,left_K,right_K,mult,mult,map_mul,map_inv,
    map_mul,mul_assoc,mul_assoc,mul_assoc]

theorem move_right (b : D.Point K) {a : A} (ha : a ∈ patches i j) :
    right (j.point b) a ∈ patches i j := by
  have ht := h.move 1 b ha
  rw [map_one] at ht
  have e : left (1 : G.Point K) (right (j.point b) a) = right (j.point b) a :=
    DFunLike.congr_fun Arc.leftPull_one _
  exact e ▸ ht

variable [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K C]

theorem covered : Covers (pull i j) (patches i j) := by
  let := h.integral
  let : Algebra.FiniteType K (C ⊗[K] B) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K C) (Algebra.FiniteType.baseChange C)
  let := Function.Injective.isDomain (pull i j) h.dense
  obtain ⟨s,hs,hb⟩ := generic_basis (pull i j)
  obtain ⟨z,w,hn⟩ : ∃ (z : U.Point K) (w : D.Point K),
      productMap z.eval w.eval (pull i j s) ≠ 0 := by
    by_contra! he
    apply hs
    apply h.dense
    rw [map_zero]
    exact product_ext h.upper h.lower fun z w => (he z w).trans (map_zero _).symm
  apply covers_of_points
  intro p
  obtain ⟨x,y,rfl⟩ := split (U := U) (D := D) p
  let u := x*z⁻¹
  let b := y⁻¹*w
  refine ⟨_,h.move u b (show s ∈ patches i j from ⟨hs,hb⟩),?_⟩
  rw [eval_pull_apply,left_K,right_K]
  have e : (i.point u)⁻¹ * mult i j x y * j.point b = mult i j z w := by
    unfold mult u b
    rw [map_mul,map_mul,map_inv,map_inv,mul_inv_rev,inv_inv,←mul_assoc,
      ←mul_assoc,inv_mul_cancel_right,mul_assoc,mul_assoc,mul_inv_cancel_left]
  rwa [e,←eval_pull_apply]

theorem cover_charts : Covers (pull i j) (charts (pull i j)) := by
  let := h.integral
  apply top_unique
  have hc := h.covered
  unfold Covers at hc
  rw [←hc]
  apply Ideal.span_mono
  exact Set.image_mono fun x hx => ⟨hx.1,FreeOn.of_basis _ _
    ((map_ne_zero_iff _ h.dense).mpr hx.1) hx.2⟩

variable [Algebra.FiniteType K A]

/-- The image is exactly the open union, not merely dense in it. -/
theorem image (g : G.Point R) :
    (∃ (u : U.Point R) (b : D.Point R), mult i j u b = g) ↔ Covers g.eval (patches i j) := by
  let := h.integral
  constructor
  · rintro ⟨u,b,rfl⟩
    rw [←eval_pull]
    exact h.covered.comp _
  intro hg
  have hc : Covers g.eval (charts (pull i j)) := by
    apply top_unique
    unfold Covers at hg
    rw [←hg]
    apply Ideal.span_mono
    exact Set.image_mono fun x hx => ⟨hx.1,FreeOn.of_basis _ _
      ((map_ne_zero_iff _ h.dense).mpr hx.1) hx.2⟩
  let : Algebra.FiniteType K (C ⊗[K] B) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K C) (Algebra.FiniteType.baseChange C)
  obtain ⟨S,_,_,l,p,hl,hp⟩ := (lifts_iff h.dense h.cover_charts g.eval).mpr hc
  have he : Compatible l p := by
    intro W _ _ f k e
    apply mono i j h.unique
    rw [AlgHom.comp_assoc,AlgHom.comp_assoc,←hp,←AlgHom.comp_assoc,e,AlgHom.comp_assoc]
  obtain ⟨q,hq,_⟩ := hl.descend p he
  obtain ⟨u,b,rfl⟩ := split (U := U) (D := D) q
  refine ⟨u,b,Point.ext ?_⟩
  rw [←eval_pull]
  exact AlgHom.ext fun x => hl.injective
    ((DFunLike.congr_fun hq (pull i j x)).trans (DFunLike.congr_fun hp x).symm)

end OpenCell
#print axioms OpenCell.image
end IndB.Cell
