import PhaseTwo.OrbitFieldGradedLocalProject

/-! # Grading under restriction to squares and lifting from squares -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


open GaloisProjection

def SquareGraded (e : squares K (Tangent m) ≃ₐ[K] squares K (Tangent n)) : Prop :=
  ∀ r, ∀ x ∈ piece K m r, (e (sqElt K x)).val ∈ piece K n (r+r)

variable {v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n}

theorem respect_project (hv : ∀ r, ∀ x ∈ piece K m r,
    v ((1:L) ⊗ₜ[K] x) ∈ part K L n r) (r : ℕ) (x : L ⊗[K] Tangent m) :
    v (project K L m r x) = project K L n r (v x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c a =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg
    induction a using gr_induction (adic m) with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.tmul_add,map_add,map_add,hx,hy,map_add,map_add]
    | hom i b hb =>
      have hh : term (adic m) i b hb ∈ piece K m i := mem_piece.mpr ⟨b,hb,rfl⟩
      rw [project_of_part ((one_mem L _ _).mpr hh),project_of_part (hv i _ hh)]
      split
      · rfl
      exact map_zero _

theorem onto_project (hs : Function.Surjective v)
    (hv : ∀ r, ∀ x ∈ piece K m r, v ((1:L) ⊗ₜ[K] x) ∈ part K L n r) (r : ℕ) :
    v '' (part K L m r : Set _) = (part K L n r : Set _) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact project_fixed.mp ((respect_project hv r x).symm.trans
      (congrArg v (project_fixed.mpr hx)))
  intro hy
  obtain ⟨x,hx⟩ := hs y
  exact ⟨_,project_mem r x,(respect_project hv r x).trans
    (by rw [hx,project_fixed.mpr hy])⟩

variable {e : squares K (Tangent m) ≃ₐ[K] squares K (Tangent n)}
    (he : ∀ x, squareIncl K L _ (e x) = squareMap v (squareIncl K L _ x))

include he in
theorem square_over (x : Tangent m) :
    (1:L) ⊗ₜ[K] (e (sqElt K x)).val = (v ((1:L) ⊗ₜ[K] x))^2 := by
  rw [← map_pow,Algebra.TensorProduct.tmul_pow,one_pow]
  exact congrArg Subtype.val (he (sqElt K x))

variable [CharP K 2]

include he in
theorem Comparison.squareGraded (hv : Comparison v) : SquareGraded e := by
  have := hv.reduced
  intro r x hx
  rw [← one_mem L,square_over he]
  exact part_sq_iff.mpr (hv.maps ((one_mem L _ _).mpr hx))

include he in
theorem SquareGraded.comparison (hg : SquareGraded e)
    (hp : Profile (L ⊗[K] Tangent m) (L ⊗[K] Tangent n) (part K L m 1))
    (hs : Function.Surjective v) (hk : ∀ x, v x = 0 → x^2 = 0) :
    Comparison v := by
  have := hp.domain
  refine ⟨hs,inferInstance,hk,onto_project hs ?_,?_⟩
  · intro r x hx
    rw [← part_sq_iff,← square_over he]
    exact (one_mem L _ _).mpr (hg r x hx)
  intro x hx y hy hxy
  exact sub_eq_zero.mp (hp.linear _ ((part K L m 1).sub_mem hx hy)
    ⟨2,hk _ (by rw [map_sub,hxy,sub_self])⟩)

end
end PhaseTwo.OrbitFieldGradedLocal
