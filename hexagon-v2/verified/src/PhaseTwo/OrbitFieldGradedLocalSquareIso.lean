import PhaseTwo.OrbitFieldGradedLocalSquareDomain

/-! # A comparison is an isomorphism on the relative square subalgebras -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


def sqElt (K : Type) [Field K] [Algebra K A] (x : A) : squares K A :=
  ⟨x^2,sq_mem _ _⟩

def squareMap (u : A →ₐ[K] B) : squares K A →ₐ[K] squares K B :=
  (u.comp (squares K A).val).codRestrict (squares K B) fun x => map_mem_squares u x.property

theorem squareMap_surj {u : A →ₐ[K] B} (hu : Function.Surjective u) :
    Function.Surjective (squareMap u) := by
  have h : squares K B ≤ (u.comp (squares K A).val).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := hu b
    exact ⟨sqElt K a,map_pow u a 2⟩
  intro y
  obtain ⟨x,hx⟩ := h y.property
  exact ⟨x,Subtype.ext hx⟩

theorem squareMap_sq (u : A →ₐ[K] B) (x : A) :
    squareMap u (sqElt K x) = sqElt K (u x) :=
  Subtype.ext (map_pow u x 2)

variable [CharP K 2] {v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n}

theorem Comparison.square_inj (hv : Comparison v) (hs : GeometricSquares K (Tangent m)) :
    Function.Injective (squareMap (K := L) (A := L ⊗[K] Tangent m)
      (B := L ⊗[K] Tangent n) v) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hz : v x.val = 0 := congrArg Subtype.val hx
  exact Subtype.ext (square_zero_of_nil hs x.property ⟨2,hv.kernel _ hz⟩)

def Comparison.squareIso (hv : Comparison v) (hs : GeometricSquares K (Tangent m)) :
    squares L (L ⊗[K] Tangent m) ≃ₐ[L] squares L (L ⊗[K] Tangent n) :=
  AlgEquiv.ofBijective (squareMap v) ⟨hv.square_inj hs,squareMap_surj hv.onto⟩

def SquareModel (v : L ⊗[K] A →ₐ[L] L ⊗[K] B) : Prop :=
  ∃ e : squares K A ≃ₐ[K] squares K B, ∀ x,
    squareIncl K L B (e x) = squareMap v (squareIncl K L A x)

omit [CharP K 2] in
theorem SquareModel.first (h : SquareModel v) : SquareFirst v := by
  obtain ⟨e,he⟩ := h
  intro x _
  refine ⟨(e (sqElt K x)).val,?_⟩
  have ht : v ((1:L) ⊗ₜ[K] (x^2)) = (1:L) ⊗ₜ[K] (e (sqElt K x)).val :=
    congrArg Subtype.val (he (sqElt K x)).symm
  rw [← ht,← map_pow,Algebra.TensorProduct.tmul_pow,one_pow]

theorem Comparison.square_descend (hv : Comparison v) (hs : GeometricSquares K (Tangent m))
    (h : ∀ x : Tangent m, ∃ y, (v ((1:L) ⊗ₜ[K] x))^2 = (1:L) ⊗ₜ[K] y) :
    SquareModel v := by
  apply square_extends.descend square_extends (hv.squareIso hs)
  intro a
  have ha : ∃ b : squares K (Tangent n), squareIncl K L _ b =
      squareMap v (squareIncl K L _ a) := by
    let R : Subalgebra K (L ⊗[K] Tangent n) :=
      (Algebra.TensorProduct.includeRight.comp (squares K (Tangent n)).val).range
    let g : Tangent m →ₐ[K] L ⊗[K] Tangent n :=
      (v.restrictScalars K).comp Algebra.TensorProduct.includeRight
    have hh : squares K (Tangent m) ≤ R.comap g := by
      apply Algebra.adjoin_le
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := h x
      refine ⟨⟨y,OrbitFieldChain.square_of_root hy⟩,?_⟩
      change (1:L) ⊗ₜ[K] y = v ((1:L) ⊗ₜ[K] (x^2))
      rw [← hy,← map_pow,Algebra.TensorProduct.tmul_pow,one_pow]
    obtain ⟨b,hb⟩ := (show g a.val ∈ R from hh a.property)
    exact ⟨b,Subtype.ext hb⟩
  exact ha

end
end PhaseTwo.OrbitFieldGradedLocal
