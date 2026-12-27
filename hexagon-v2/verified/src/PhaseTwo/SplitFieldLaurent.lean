import PhaseTwo.SplitFieldFinite
import CharTwo.CentralTorus

/-! # Descent of the torus pullback on all regular functions -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice PhaseTwo.SeparablePoint
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A}
variable {D : Type} [Field D] [Algebra D L]

def Realized (D : Type) [Field D] [Algebra D L]
    (P : (G.extendField L).Flag) (a : A) : Prop :=
  ∃ p : SplitMap.Laurent D P.rank, ∀ t : TorusPoints L P.rank,
    SplitMap.eval D t p = (P.T.τ t).eval (1 ⊗ₜ[K] a)

theorem realize {P : (G.extendField L).Flag} {a : A} {E : IntermediateField K L}
    (h : DefinedOn P a E) (he : ∀ x ∈ E, ∃ d : D, algebraMap D L d = x) :
    Realized D P a := by
  classical
  obtain ⟨s,c,hc,ht⟩ := h
  have hs (i : P.P) : ∃ d : D, i ∈ s → algebraMap D L d = c i := by
    by_cases hi : i ∈ s
    · obtain ⟨d,hd⟩ := he _ (hc _ hi)
      exact ⟨d,fun _ => hd⟩
    exact ⟨0,fun e => (hi e).elim⟩
  choose d hd using hs
  refine ⟨∑ i ∈ s, AddMonoidAlgebra.single i (d i),fun t => ?_⟩
  rw [map_sum,ht]
  apply Finset.sum_congr rfl
  intro i hi
  rw [SplitMap.eval_single,Algebra.smul_def,hd i hi]
  rfl

variable [Algebra K D] [IsScalarTower K D L]

theorem realize_all {P : (G.extendField L).Flag} {S : Finset A}
    (hg : Algebra.adjoin K (S : Set A) = ⊤) (h : ∀ a ∈ S, Realized D P a) (a : A) :
    Realized D P a := by
  have ha : a ∈ Algebra.adjoin K (S : Set A) := by rw [hg]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap c =>
    refine ⟨algebraMap D _ (algebraMap K D c),fun t => ?_⟩
    rw [AlgHom.commutes,← IsScalarTower.algebraMap_apply K D L,tensor_ground,
      AlgHom.commutes,Algebra.algebraMap_self_apply]
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,fun t => by rw [map_add,hu,hv,TensorProduct.tmul_add,map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u*v,fun t => by rw [map_mul,hu,hv,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]⟩

theorem realize_tower {P : (G.extendField L).Flag} (h : ∀ a, Realized D P a)
    (b : D ⊗[K] A) : Realized D ((G.towerIso D L).moveFlag P) b := by
  induction b using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,fun t => by rw [map_add,hu,hv,TensorProduct.tmul_add,map_add]⟩
  | tmul d a =>
    obtain ⟨p,hp⟩ := h a
    refine ⟨d • p,fun t => ?_⟩
    rw [Isomorphism.move_τ,Hom.point_eval,G.towerIso_pull,Algebra.smul_def d (1 : L),
      mul_one,← Scalar.smul_one L,map_smul,map_smul,hp,Algebra.smul_def,smul_eq_mul]

end
end PhaseTwo.SplitField
