import PhaseTwo.ManuscriptSpringerParametersOpen

/-! # Separably rational points on a smooth group -/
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

namespace Rational
open OrbitRank MvPolynomial PhaseTwo.SeparablePoint PhaseTwo.Rep PhaseTwo.Multiplicity PhaseTwo.Manuscript.Forms

variable [Algebra.FiniteType K A] [IsAlgClosed L]

theorem group_dense (p : ℕ) [Fact p.Prime] [CharP K p] [IsPurelyInseparable K L] (hs : SmoothConnected G)
    {a : L ⊗[K] A} (ha : a ≠ 0) :
    ∃ x : (G.extendField L).Point L, x.eval a ≠ 0 ∧
      ∃ y : G.Point K, Point.extend (Algebra.ofId K L) y = G.restrictPoint L L x := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : Infinite K := by
    constructor
    intro hfin
    have he : Function.Surjective (algebraMap K L) := by
      intro x
      obtain ⟨n,k,hk⟩ := IsPurelyInseparable.pow_mem K p x
      obtain ⟨u,hu⟩ := Finite.surjective_of_injective (iterateFrobenius_inj K p n) k
      refine ⟨u,iterateFrobenius_inj L p n ?_⟩
      rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← hk,← hu,iterateFrobenius_def]
    let := Finite.of_surjective _ he
    exact not_finite L
  let Y := G.extendField L
  let := (hs.extend L).domain p
  let := finiteLie Y
  let z := (1 : Y.Point L)
  let : Module.Finite L (tangentSpace z.eval) :=
    Module.Finite.of_surjective (tangentTranslate z).toLinearMap (tangentTranslate z).surjective
  obtain ⟨n,v,hb⟩ := chart z.eval
  let f := parameters (K := K) L v
  have hj : JetAt f z.eval := jet_inverse (hs.extend L).smooth hb
  obtain ⟨t,ht,ho⟩ := params_open z (fun i => (1:L) ⊗ₜ[K] v i) hb
  have ht' : t ≠ 0 := fun h => one_ne_zero (ht.symm.trans (h ▸ map_zero z.eval))
  obtain ⟨r,hr,h⟩ := open_image f (Interval.jet_injective hj) (mul_ne_zero ha ht')
  obtain ⟨u,hu⟩ := base_point (K := K) hr
  obtain ⟨x,hx,hn⟩ := h _ hu
  rw [map_mul] at hn
  have hx' : JetAt f x :=
    jet_inverse (hs.extend L).smooth (ho ⟨x⟩ (right_ne_zero_of_mul hn))
  refine ⟨⟨x⟩,left_ne_zero_of_mul hn,lift_point _ (descends p hx' (u := u) ?_)⟩
  intro i
  have e := DFunLike.congr_fun hx (X i)
  rw [AlgHom.comp_apply,aeval_X] at e
  exact (congrArg x (aeval_X (R := L) (fun i => (1:L) ⊗ₜ[K] v i) i)).symm.trans e

end Rational
end
end PhaseTwo.ManuscriptSpringer
