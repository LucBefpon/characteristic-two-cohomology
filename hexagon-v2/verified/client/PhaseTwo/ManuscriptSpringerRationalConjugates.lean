import PhaseTwo.ManuscriptSpringerSpecialization

/-!
# Testing regular functions on conjugates of separably rational upper elements
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

variable [IsAlgClosed L] [Algebra.FiniteType K A] {a : L ⊗[K] A}
   {x u : (G.extendField L).Point L}

theorem full_upper [IsDomain (L ⊗[K] A)] [Infinite D] (g : Geometry d) (hD : Split D F y)
    (hv : ∀ v ∈ subgroup D d y, (x*(y*v*y⁻¹)*x⁻¹).eval a = 0) (hu : u ∈ F.T.rising d.twiceRho) :
    (x*(y*u*y⁻¹)*x⁻¹).eval a = 0 := by
  have he (v : (G.extendField L).Point L) :
      (x*(y*v*y⁻¹)*x⁻¹).eval a = v.eval ((conjugate y⁻¹).pull ((conjugate x⁻¹).pull a)) := by
    rw [← Hom.point_eval,conjugate_at,inv_inv,← Hom.point_eval,conjugate_at,inv_inv]
  rw [he]
  exact (Hull.mem _ _).mp (upper_dense g hD hu) _ fun v hv' => (he v).symm.trans (hv v hv')

variable [Algebra.IsAlgebraic K L]

theorem full_conjugacy (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (hv : ∀ z, RationalPoint (separableClosure K L) z → (z*u*z⁻¹).eval a = 0) :
    (x*u*x⁻¹).eval a = 0 := by
  let H := G.extendField L
  let P := H.generic * base (L ⊗[K] A) u * H.generic⁻¹
  have he (z : H.Point L) : z.eval (P.eval a) = (z*u*z⁻¹).eval a := by
    change (Point.extend z.eval P).eval a = _
    rw [show P = _ from rfl,map_mul,map_mul,map_inv,extend_generic,extend_base]
    rfl
  rw [← he]
  by_contra h
  have hne : P.eval a ≠ 0 := fun hz => h (by rw [hz,map_zero])
  obtain ⟨z,hz,hr⟩ := separable_dense p hs hne
  have hs' : RationalPoint (separableClosure K L) z := fun b => by
    simpa only [pow_one] using hr 1 b
  exact hz ((he z).trans (hv z hs'))

theorem torus (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G) (g : Geometry d) :
    ∃ y, Split (separableClosure K L) F y := by
  obtain ⟨y,hy⟩ := CrossSection.separable p hs g
  refine ⟨y,fun t ht a => ?_⟩
  obtain ⟨s,c,hc,he⟩ := hy a
  rw [he]
  exact (separableClosure K L).sum_mem fun i hi =>
    (separableClosure K L).mul_mem (hc _ hi) (character_mem _ _ ht)

theorem infinite_separable (p : ℕ) [Fact p.Prime] [CharP K p] (L : Type) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] : Infinite (separableClosure K L) := by
  let S := separableClosure K L
  let := charP_of_injective_algebraMap (algebraMap K S).injective p
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  constructor
  intro hfin
  have he : Function.Surjective (algebraMap S L) := by
    intro x
    obtain ⟨n,k,hk⟩ := IsPurelyInseparable.pow_mem S p x
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective (iterateFrobenius_inj S p n) k
    refine ⟨u,iterateFrobenius_inj L p n ?_⟩
    rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← hk,← hu,iterateFrobenius_def]
  let := Finite.of_surjective _ he
  exact not_finite L

end Descent

end
end PhaseTwo.ManuscriptSpringer
