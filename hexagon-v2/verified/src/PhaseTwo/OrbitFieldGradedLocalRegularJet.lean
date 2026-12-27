import PhaseTwo.OrbitFieldGradedLocalJet

/-! # A closed immersion into formal affine space of matching dimension is an isomorphism -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open Module MvPolynomial
variable {q : A →ₐ[K] K} {p : B →ₐ[K] K} {f : A →ₐ[K] B}
    (h : p.comp f = q)

theorem graded_preserves : Cone.Preserves (gradedArrow h) := by
  intro d x hx
  obtain ⟨y,hy,rfl⟩ := mem_piece.mp hx
  rw [gradedArrow_term]
  exact mem_piece.mpr ⟨_,_,rfl⟩

def firstArrow : piece K (RingHom.ker q) 1 →ₗ[K] piece K (RingHom.ker p) 1 :=
  (gradedArrow h).toLinearMap.restrict (fun _ ha => graded_preserves h ha)

theorem firstArrow_term (a : A) (ha : a ∈ adic (RingHom.ker q) 1) :
    (firstArrow h ⟨term _ 1 a ha,mem_piece.mpr ⟨_,_,rfl⟩⟩).val =
      term (adic (RingHom.ker p)) 1 (f a) (preserves_power h 1 ha) :=
  gradedArrow_term h ha

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem jet_of_regular (hp : Regular p) (he : Function.Bijective (firstArrow h)) :
    JetAt f p := by
  let := (point_rational q).finite_piece 1
  let := (point_rational p).finite_piece 1
  let b := finBasis K (piece K (RingHom.ker q) 1)
  let e := LinearEquiv.ofBijective (firstArrow h) he
  have hr : (gradedArrow h).comp (evaluate q b) = evaluate p (b.map e) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,evaluate_X,evaluate_X]
    rfl
  apply jet_of_graded (h := h)
  constructor
  · intro x y hxy
    obtain ⟨a,rfl⟩ := evaluate_surjective q b x
    obtain ⟨c,rfl⟩ := evaluate_surjective q b y
    apply congrArg (evaluate q b)
    apply evaluate_injective p (b.map e) hp
    rw [← hr]
    exact hxy
  intro y
  obtain ⟨a,rfl⟩ := evaluate_surjective p (b.map e) y
  exact ⟨evaluate q b a,DFunLike.congr_fun hr a⟩

end
end PhaseTwo.OrbitFieldGradedLocal
