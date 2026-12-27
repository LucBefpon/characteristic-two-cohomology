import CharTwo.SymbolParityCorollary
import CharTwo.SymbolAllDirections
import CharTwo.SymbolCascadeCommute
import CharTwo.SymbolRootDimension

/-! # Tangent coordinates for the characteristic zero clause of Corollary 11.1 -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

theorem finiteLie (H : AffineGroup L B) [Algebra.FiniteType L B] : Module.Finite L H.lie := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := L) (A := B)
  let f : H.lie →ₗ[L] (s → L) := LinearMap.pi fun i => H.jetCovector i.val
  apply Module.Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Dual.ext
  intro b
  have hb : b ∈ Algebra.adjoin L (s : Set B) := by rw [hs];trivial
  induction hb using Algebra.adjoin_induction with
  | mem z hz => exact congrFun h ⟨z,hz⟩
  | algebraMap c =>
    change H.jetCovector _ x = H.jetCovector _ y
    rw [H.jetCovector_scalar]
    rfl
  | add _ _ _ _ h k => rw [map_add,map_add,h,k]
  | mul _ _ _ _ h k => rw [x.property,y.property,h,k]

variable [Module.Finite L H.lie]

theorem jetSurjective (H : AffineGroup L B) [Module.Finite L H.lie] :
    Function.Surjective H.jetCovector := by
  apply LinearMap.dualMap_injective_iff.mp
  intro f g he
  obtain ⟨x,rfl⟩ := (Module.evalEquiv L H.lie).surjective f
  obtain ⟨y,rfl⟩ := (Module.evalEquiv L H.lie).surjective g
  have h : x = y := Subtype.ext (Dual.ext fun a => LinearMap.congr_fun he a)
  rw [h]

open MvPolynomial

variable {r : ℕ} (b : Module.Basis (Fin r) L H.lie)

def linear (x : B) : MvPolynomial (Fin r) L :=
  ∑ i, C ((b i).val.lin x) * X i

omit [Module.Finite L H.lie] in
theorem linear_value (x : B) (v : H.lie) :
    aeval (b.equivFun v) (linear b x) = v.val.lin x := by
  simp only [linear,map_sum,map_mul,aeval_C,aeval_X]
  have h := congrArg (H.jetCovector x) (b.sum_repr v)
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

def send : MvPolynomial (Fin r) L →ₐ[L] H.Adic :=
  aeval fun i => H.linearSymbol ((jetSurjective H (b.coord i)).choose)

theorem send_linear (x : B) : send b (linear b x) = H.linearSymbol x := by
  let e := Module.Free.chooseBasis L H.Adic
  apply e.ext_elem
  intro i
  let v := H.tangentOfSymbol (e.coord i)
  change e.coord i (send b (linear b x)) = v.val.lin x
  rw [← linear_value b x v]
  simp only [send,linear,map_sum,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have h := LinearMap.congr_fun (jetSurjective H (b.coord j)).choose_spec v
  exact congrArg ((b j).val.lin x * ·) h

end
end PhaseTwo.Manuscript.Forms
