import SpringerCocycleWall

/-!
# Splitting a regular scalar two-cocycle in arbitrary characteristic

The ideal of denominators of the big-cell primitive contains every
translate of a nonzero function. The weak Nullstellensatz forces the
ideal to be the unit ideal.
-/
noncomputable section
namespace SpringerCocycle
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open SpringerPinRatios
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : A}
    {c : G.Point K → G.Point K → K} {y : G.Point K} {i : K}

theorem Good.ring (h : Good c a b y i) (sep : G.separating) {q : A}
    (hq : ∀ x, c x y = x.eval q) :
    G.rightPull y a * b = a * G.rightPull y b +
      b * G.rightPull y b * (algebraMap K A i + q) := by
  apply sub_eq_zero.mp
  apply sep
  intro x
  rw [map_zero]
  exact (at_iff hq x).mp (h x)

def denominators (a b : A) : Ideal A where
  carrier := {t | b ∣ a*t}
  zero_mem' := by change b ∣ a*0; rw [mul_zero]; exact dvd_zero _
  add_mem' := by
    intro x y hx hy
    change b ∣ a*(x+y)
    rw [mul_add]
    exact dvd_add hx hy
  smul_mem' := by
    intro x t ht
    change b ∣ a*(x*t)
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right ht _

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem remove_poles (h : Regular c) (hb : b ≠ 0)
    (ht : ∀ y, ∃ i, Good c a b y i) : b ∣ a := by
  let J := denominators a b
  have hJ (y : G.Point K) : G.rightPull y b ∈ J := by
    obtain ⟨i,hi⟩ := ht y
    obtain ⟨q,hq⟩ := h.slice y
    have e := hi.ring G.separating_of_reduced hq
    refine ⟨G.rightPull y a - G.rightPull y b * (algebraMap K A i + q),?_⟩
    linear_combination -e
  suffices one : (1 : A) ∈ J by
    change b ∣ a*1 at one
    rwa [mul_one] at one
  by_contra h1
  obtain ⟨M,hM,hJM⟩ := Ideal.exists_le_maximal J (mt (Ideal.eq_top_iff_one J).mp h1)
  obtain ⟨p,hp⟩ := Vertex.maximal_character K M
  let x : G.Point K := ⟨p⟩
  apply hb
  apply G.separating_of_reduced
  intro y
  have e := hJM (hJ (x⁻¹*y))
  rw [←hp] at e
  change x.eval (G.rightPull (x⁻¹*y) b) = 0 at e
  rwa [eval_translate,mul_inv_cancel_left,←map_zero y.eval] at e

theorem primitive (h : Normalized F.T c) (hb : b ≠ 0)
    (ht : ∀ y, ∃ i, Good c a b y i) :
    ∃ u : A, ∀ x y, c x y = x.eval u + y.eval u - (x*y).eval u := by
  obtain ⟨w,rfl⟩ := remove_poles h.toRegular hb ht
  refine ⟨algebraMap K A ((1 : G.Point K).eval w) - w,fun x y => ?_⟩
  obtain ⟨i,hi⟩ := ht y
  obtain ⟨q,hq⟩ := h.toRegular.slice y
  have e := hi.ring G.separating_of_reduced hq
  rw [map_mul] at e
  have ew : G.rightPull y w = w + (algebraMap K A i + q) := by
    apply mul_left_cancel₀ (mul_ne_zero hb (Minor.right_ne y hb))
    linear_combination e
  have ee (t : G.Point K) : (t*y).eval w = t.eval w + (i + c t y) := by
    rw [←eval_translate,ew,map_add,map_add,AlgHom.commutes,Algebra.algebraMap_self_apply,hq]
  have e₁ := ee 1
  rw [one_mul,h.one_left] at e₁
  simp only [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply]
  linear_combination e₁ - ee x

/-- The actual scalar input of RegularLift, without a prime restriction. -/
theorem splits (g : Geometry d) : RegularLift.Splits G := by
  intro c hc he
  obtain ⟨w,h⟩ := normalize F.T (show Regular c from ⟨hc,he⟩)
  obtain ⟨a,b,hb,hq⟩ := rational g h.toRegular
  have q : Chart d (correct c w) a b := ⟨hb,hq⟩
  obtain ⟨v,hv⟩ := primitive h hb (q.all g h)
  refine ⟨w+v,fun x y => ?_⟩
  simp only [map_add]
  have e := hv x y
  unfold correct at e
  linear_combination e

#print axioms remove_poles
#print axioms primitive
#print axioms splits
end SpringerCocycle
