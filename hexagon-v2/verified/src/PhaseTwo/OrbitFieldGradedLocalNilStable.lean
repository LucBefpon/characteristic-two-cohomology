import PhaseTwo.OrbitFieldGradedLocalNilTower

/-! # A single finite field of exponent at most one suffices for geometric reduction -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
variable [CharP K 2]

def GeometricSquares (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ (M : Type) [Field M] [Algebra K M], ∀ x : M ⊗[K] A, IsNilpotent x → x^2 = 0

def NilStable (K E A : Type) [Field K] [Field E] [Algebra K E] [CommRing A] [Algebra K A] :
    Prop :=
  ∀ (M : Type) [Field M] [Algebra K M] [Algebra E M] [IsScalarTower K E M],
    (nilradical (E ⊗[K] A)).map (up K E M A) = nilradical (M ⊗[K] A)

theorem stable_roots_closed [Algebra.IsAlgebraic K L]
    {P : Type} [Field P] [Algebra K P] [Algebra E P] [IsScalarTower K E P] [IsAlgClosed P]
    (h : GeometricSquares K A) (hr : SquareField.HasRoots (Set.univ : Set K) L)
    (hd : ∀ y : L, ∃ c : K, y^2 = algebraMap K L c)
    (he : (nilradical (E ⊗[K] A)).map (up K E L A) = nilradical (L ⊗[K] A)) :
    (nilradical (E ⊗[K] A)).map (up K E P A) = nilradical (P ⊗[K] A) := by
  let := Algebra.IsAlgebraic.tower_top (K := K) (A := L) E
  let j : L →ₐ[E] P := IsAlgClosed.lift
  let : Algebra L P := j.toRingHom.toAlgebra
  let : IsScalarTower E L P := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let := IsScalarTower.to₁₃₄ K E L P
  exact nil_trans he (nil_roots hr hd (h P))

theorem stable_of_roots [Algebra.IsAlgebraic K L]
    (h : GeometricSquares K A) (hr : SquareField.HasRoots (Set.univ : Set K) L)
    (hd : ∀ y : L, ∃ c : K, y^2 = algebraMap K L c)
    (he : (nilradical (E ⊗[K] A)).map (up K E L A) = nilradical (L ⊗[K] A)) :
    NilStable K E A := by
  intro M _ _ _ _
  let P := AlgebraicClosure M
  let := Algebra.compHom P (algebraMap K M)
  let := IsScalarTower.of_compHom K M P
  let := Algebra.compHom P (algebraMap E M)
  let := IsScalarTower.of_compHom E M P
  let := IsScalarTower.of_algebraMap_eq (R := K) (S := E) (A := P) (fun c => by
    rw [IsScalarTower.algebraMap_apply E M P,IsScalarTower.algebraMap_apply K M P,
      IsScalarTower.algebraMap_apply K E M])
  exact nil_down (M := P) (stable_roots_closed h hr hd he)

abbrev roots (K : Type) [Field K] [CharP K 2] :=
  SquareField.generated (Set.univ : Set K)

theorem roots_square (z : roots K) : ∃ c : K, z^2 = algebraMap K (roots K) c := by
  obtain ⟨c,hc,_⟩ := SquareField.below (roots K)
    (SquareField.contains (Set.univ : Set K)) z.property
  exact ⟨c,Subtype.ext hc⟩

theorem nil_stable [Algebra.FiniteType K A] (h : GeometricSquares K A) :
    ∃ E : IntermediateField K (roots K), FiniteDimensional K E ∧
      IsPurelyInseparable K E ∧ (∀ z : E, ∃ c : K, z^2 = algebraMap K E c) ∧
      NilStable K E A := by
  obtain ⟨E,hf,he⟩ := nil_finite K (roots K) A
  have hd (z : E) : ∃ c : K, z^2 = algebraMap K E c := by
    obtain ⟨c,hc⟩ := roots_square z.val
    exact ⟨c,Subtype.ext hc⟩
  refine ⟨E,hf,?_,hd,stable_of_roots h (SquareField.contains Set.univ) roots_square he⟩
  apply (isPurelyInseparable_iff_pow_mem K 2).mpr
  intro z
  obtain ⟨c,hc⟩ := hd z
  exact ⟨1,c,by rw [pow_one,hc]⟩

end
end PhaseTwo.OrbitFieldGradedLocal
