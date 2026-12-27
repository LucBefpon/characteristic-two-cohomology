import PhaseTwo.OrbitFieldGradedLocalSquareGrade

/-! # Intrinsic criteria for the fields of definition of reduced-cone comparisons -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


def PureComparison (K : Type) [Field K] [Algebra K A] [Algebra K B]
    (m : Ideal A) (n : Ideal B) : Prop :=
  ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
    IsPurelyInseparable K E ∧ (∀ c : E, ∃ a : K, c^2 = algebraMap K E a) ∧
    ∃ u : E ⊗[K] Tangent m →ₐ[E] E ⊗[K] Tangent n, Comparison u

def SquarePresentation (K : Type) [Field K] [Algebra K A] [Algebra K B]
    (m : Ideal A) (n : Ideal B) : Prop :=
  ∃ e : squares K (Tangent m) ≃ₐ[K] squares K (Tangent n), SquareGraded e

def SquareLinear (e : squares K (Tangent m) ≃ₐ[K] squares K (Tangent n)) : Prop :=
  ∀ x ∈ piece K m 1, ∃ y, (e (sqElt K x)).val = y^2

variable [CharP K 2]
    {e : squares K (Tangent m) ≃ₐ[K] squares K (Tangent n)}

theorem SquareGraded.rise (he : SquareGraded e) [CharP L 2] [IsAlgClosed L]
    (hp : Profile (L ⊗[K] Tangent m) (L ⊗[K] Tangent n) (part K L m 1)) :
    ∃ v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n, Comparison v ∧
      ∀ x, squareIncl K L _ (e x) = squareMap v (squareIncl K L _ x) := by
  have := hp.domain
  obtain ⟨v,hs,hk,hv⟩ := squareRise_on (L := L) e
  exact ⟨v,he.comparison hv hp hs hk,hv⟩

theorem square_zero_ground (hs : GeometricSquares K A)
    {x : A} (hx : x ∈ squares K A) (hn : IsNilpotent x) : x = 0 := by
  let i := Scalar.Extends.original K K A
  exact i.injective ((square_zero_of_nil hs (OrbitFieldChain.incl_squares K hx)
    (hn.map (Scalar.incl K K A))).trans (map_zero _).symm)

theorem square_of_comparison {u : Tangent m →ₐ[K] Tangent n}
    (hu : Cone.Comparison u) (hs : GeometricSquares K (Tangent m)) :
    ∃ e : squares K (Tangent m) ≃ₐ[K] squares K (Tangent n), SquareGraded e ∧ SquareLinear e := by
  have hi : Function.Injective (squareMap u) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hz : u x.val = 0 := congrArg Subtype.val hx
    exact Subtype.ext (square_zero_ground hs x.property ⟨2,hu.kernel _ hz⟩)
  let e := AlgEquiv.ofBijective (squareMap u) ⟨hi,squareMap_surj hu.surjective⟩
  refine ⟨e,?_,fun x _ => ⟨u x,map_pow u x 2⟩⟩
  intro r x hx
  change u (x^2) ∈ _
  rw [map_pow,sq]
  exact mul_piece (hu.graded hx) (hu.graded hx)

variable {q : A →ₐ[K] K}
    (hp : Profile (AlgebraicClosure K ⊗[K] Tangent (RingHom.ker q))
      (AlgebraicClosure K ⊗[K] Tangent n) (part K (AlgebraicClosure K) (RingHom.ker q) 1))
    (hs : GeometricSquares K (Tangent (RingHom.ker q)))

include hp hs in
theorem ground_criterion : Cone.Compares K (RingHom.ker q) n ↔
    ∃ e : squares K (Tangent (RingHom.ker q)) ≃ₐ[K] squares K (Tangent n),
      SquareGraded e ∧ SquareLinear e := by
  refine ⟨fun ⟨_,hu⟩ => square_of_comparison hu hs,?_⟩
  rintro ⟨e,he,hl⟩
  obtain ⟨v,hv,hw⟩ := he.rise hp
  have h : GroundFirst v := by
    have := hp.domain
    intro x hx
    obtain ⟨y,hy⟩ := hl x hx
    refine ⟨y,SquarePair.sq_injective K ?_⟩
    rw [← square_over hw,hy,Algebra.TensorProduct.tmul_pow,one_pow]
  obtain ⟨u,hu,_⟩ := hv.ground h
  exact ⟨u,hu.1⟩

include hp hs in
theorem pure_criterion [Algebra.FiniteType K A] :
    PureComparison K (RingHom.ker q) n ↔ SquarePresentation K (RingHom.ker q) n := by
  constructor
  · rintro ⟨E,hf,hi,hd,u,hu⟩
    have := hp.domain
    have hv := hu.ascend (extend_up (L := AlgebraicClosure K) u) inferInstance
    obtain ⟨e,he⟩ := (hv.relative_pure hs).mpr ⟨E,hf,hi,hd,u,hu,extend_up u⟩
    exact ⟨e,hv.squareGraded he⟩
  rintro ⟨e,he⟩
  obtain ⟨v,hv,hv'⟩ := he.rise hp
  obtain ⟨E,hf,hi,hd,u,hu,_⟩ := (hv.relative_pure hs).mp ⟨e,hv'⟩
  exact ⟨E,hf,hi,hd,u,hu⟩

end
end PhaseTwo.OrbitFieldGradedLocal
