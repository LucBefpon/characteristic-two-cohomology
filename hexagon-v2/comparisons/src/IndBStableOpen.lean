import IndBPatches

/-!
Open conditions from the two-sided charts. The defining ideal is
unchanged by an arbitrary right B-point. Stability on rational points
alone would not establish descent along a nonreduced test ring.
-/
noncomputable section
namespace IndB.Cell
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  (i : U.Hom G) (j : D.Hom G)

theorem vanish_shift (hd : D.separating) (g : G.Point R) (a : A)
    (h : ∀ b : D.Point K, g.eval (right (j.point b) a) = 0) (b : D.Point R) :
    (g*j.point b).eval a = 0 := by
  let p := Point.extend (includeLeft : R →ₐ[K] R ⊗[K] B) g
  let y : D.Point (R ⊗[K] B) := ⟨includeRight⟩
  let z : R ⊗[K] B := (p*j.point y).eval a
  have ev (v : D.Point R) : productMap (AlgHom.id K R) v.eval z = (g*j.point v).eval a := by
    let f := productMap (AlgHom.id K R) v.eval
    have he : Point.extend f p = g := Point.ext (AlgHom.ext fun t =>
      product_left (AlgHom.id K R) v.eval (g.eval t))
    have hv : Point.extend f y = v := Point.ext (AlgHom.ext (product_right _ _))
    change (Point.extend f (p * j.point y)).eval a = _
    rw [map_mul,he]
    change (g * j.point (Point.extend f y)).eval a = _
    rw [hv]
  have hz : z = 0 := by
    apply hd.specialize_ext
    intro v
    rw [map_zero]
    have hs := h v
    rw [right_eval] at hs
    exact (ev (base R v)).trans hs
  rw [←ev,hz,map_zero]

def testIdeal (g : G.Point R) : Ideal R := Ideal.span (g.eval '' patches i j)

theorem testIdeal_extend (f : R →ₐ[K] S) (g : G.Point R) :
    testIdeal i j (Point.extend f g) = (testIdeal i j g).map f.toRingHom := by
  unfold testIdeal
  rw [Ideal.map_span,Set.image_image]
  rfl

namespace OpenCell
variable {i j} (h : OpenCell i j)
include h

theorem shift_le (g : G.Point R) (b : D.Point R) :
    testIdeal i j (g*j.point b) ≤ testIdeal i j g := by
  let I := testIdeal i j g
  let f := Ideal.Quotient.mkₐ K I
  apply Ideal.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (Point.extend f (g*j.point b)).eval a = 0
  rw [map_mul]
  change (Point.extend f g * j.point (Point.extend f b)).eval a = 0
  apply vanish_shift j h.lower
  intro y
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span ⟨_,h.move_right y ha,rfl⟩

theorem shift (g : G.Point R) (b : D.Point R) :
    testIdeal i j (g*j.point b) = testIdeal i j g := by
  refine le_antisymm (h.shift_le g b) ?_
  have k := h.shift_le (g*j.point b) b⁻¹
  rwa [map_inv,mul_inv_cancel_right] at k

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  [Algebra.FiniteType K C]

/-- A single finite set of translates works simultaneously for every
test algebra. The indices are rational group elements. -/
theorem finitely_many :
    ∃ T : Finset (G.Point K), ∀ {R : Type} [CommRing R] [Algebra K R] (g : G.Point R),
      (⨆ t ∈ T, testIdeal i j ((base R t)⁻¹ * g)) = ⊤ := by
  classical
  let W := {z : A | ∃ t : G.Point K, ∃ a ∈ patches i j, left t a = z}
  have hw : Covers (AlgHom.id K A) W := by
    apply covers_of_points
    intro p
    let g : G.Point K := ⟨p⟩
    have he : Covers (g⁻¹*g).eval (patches i j) :=
      (h.image _).mp ⟨1,1,by rw [mult,map_one,map_one,mul_one,inv_mul_cancel]⟩
    obtain ⟨a,ha,hn⟩ : ∃ a ∈ patches i j, (g⁻¹*g).eval a ≠ 0 := by
      by_contra! hh
      have hz : Ideal.span ((g⁻¹*g).eval '' patches i j) ≤ (⊥ : Ideal K) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨a,ha,rfl⟩
        exact (Submodule.mem_bot K).mpr (hh _ ha)
      unfold Covers at he
      exact top_ne_bot (le_bot_iff.mp (he ▸ hz))
    exact ⟨_,⟨g,a,ha,rfl⟩,fun e => hn ((left_K a g g).symm.trans e)⟩
  obtain ⟨L,hL,hc⟩ := hw.finite
  choose t a ha he using fun z : L => hL z.property
  refine ⟨Finset.univ.image t,?_⟩
  intro R _ _ g
  apply top_unique
  have hv := hc.comp g.eval
  unfold Covers at hv
  rw [←hv]
  apply Ideal.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  let k : L := ⟨z,hz⟩
  have hl : testIdeal i j ((base R (t k))⁻¹ * g) ≤
      ⨆ v ∈ Finset.univ.image t, testIdeal i j ((base R v)⁻¹ * g) :=
    le_iSup₂ (f := fun v _ => testIdeal i j ((base R v)⁻¹ * g)) (t k)
      (Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩)
  apply hl
  apply Ideal.subset_span
  refine ⟨a k,ha k,?_⟩
  rw [←left_eval,he]
  rfl

end OpenCell
#print axioms OpenCell.shift
#print axioms OpenCell.finitely_many
end IndB.Cell
