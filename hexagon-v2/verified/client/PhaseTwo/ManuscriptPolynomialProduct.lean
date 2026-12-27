import PhaseTwo.ManuscriptPolynomialProductBase
import PhaseTwo.ManuscriptPolynomialVertexBase
import CharTwo.ExampleCoupledKunneth
import CharTwo.SymbolSLTate
import PhaseTwo.Splitting

/-! # The cohomology of a product of a torus and copies of SL₂ -/

namespace PhaseTwo.ManuscriptPolynomial
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- Each rank-one factor contributes two polynomial variables. -/
def productTate (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (r : ℕ) :
    (n : ℕ) → (product K r n).group.T ≃ₐ[K] MvPolynomial (Fin (2*n)) K
  | 0 => (splitTorus_T_equiv (K := K) r).trans (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm
  | n+1 =>
    let k := Coupled.kunneth (SL2.group K) (product K r n).group
    let e := Algebra.TensorProduct.congr (SL2.tate K).symm (productTate K r n)
    let v : (Fin 2 ⊕ Fin (2*n)) ≃ Fin (2*(n+1)) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
        omega)
    ((k.symm.trans e).trans (MvPolynomial.tensorEquivSum K (Fin 2) (Fin (2*n)) K)).trans
      (MvPolynomial.renameEquiv K v)

theorem sufficient (red : G.Reductive) (h : IsProduct G) : PolynomialRing G := by
  obtain ⟨r,n,⟨e⟩⟩ := h
  exact ⟨2*n,⟨((PhaseTwo.splitting red).trans e.tate.symm).trans (productTate K r n)⟩⟩

end
end PhaseTwo.ManuscriptPolynomial
