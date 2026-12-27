import PhaseTwo.ManuscriptChowTranslate

/-!
# An involution over the threefold with nonzero pullback
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open AffineGroup
variable {k : Type} [Field k] [Algebra k A] [Algebra k F] {G : AffineGroup k A}

variable [CharP F 2] [Infinite F] {a b : F}

theorem detected [IsDomain (F ⊗[k] A)] [Algebra.FiniteType F (F ⊗[k] A)]
    (t : Test G a b) (ha : a ≠ 0) (hb : b ≠ 0) (han : PurelyInsepQuadFormAniso a b)
    (hn : Normalization F (F ⊗[k] A)) (S : Paths F (F ⊗[k] A))
    (hs : (G.extendField F).ε ∈ S.points) :
    Detected (G.extendField F) (Three a b) := by
  let := three_reduced a b
  let x := (G.restrictPoint F (Three a b)).symm t.x
  have hx : x ^ 2 = 1 := by
    unfold x
    rw [← map_pow,t.involution,map_one]
  let ι := (G.extendField F).involutionPoints.symm ⟨x,hx⟩
  have he : (right x).translated (G.extendField F).ε = values F t.x := by
    rw [right_id]
    apply Scalar.ext
    intro y
    unfold x
    rw [G.restrictPoint_symm_one,values_tmul,map_one,one_mul]
  obtain ⟨φ,hφ,hne,_⟩ := nonzero (right x) S hn ha hb han hs t.u t.v t.singular
    (fun i => by rw [he,t.transverse]) (by rw [he,t.regular])
  let e : CH3 F (Three a b) ≃ₗ[ℤ] CH₀ F (Three a b) := changeBound (codim_three ha hb)
  let ψ := e.symm.toLinearMap.comp φ
  have hψ : e.toLinearMap.comp ψ = φ := LinearMap.ext fun w => e.apply_symm_apply (φ w)
  refine ⟨ι,codim_three ha hb,S,ψ,hs,?_,?_⟩
  · intro hz
    exact hne (hψ.symm.trans (by rw [hz,LinearMap.comp_zero]))
  change (right x).Pullback S (e.toLinearMap.comp ψ)
  rw [hψ]
  exact hφ

end
end PhaseTwo.ManuscriptChow
