import PhaseTwo.ManuscriptEarlyLongBlock

/-! # The simultaneous correction identities for the cascade -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype J] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

variable (m : W →ₗ[K] G.lie) (B : I → Block G W)
open scoped Classical

def representative : W →ₗ[K] G.lie := m + ∑ i, (B i).part

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem representative_apply (w : W) :
    representative m B w =
      m w + ∑ i, ((B i).lower w + (B i).b w • (B i).E) := by
  rw [representative,LinearMap.add_apply,LinearMap.sum_apply]
  rfl

/-- Algebraic conditions used to solve the lifting equation simultaneously,
including the dependencies between the coroot vectors. -/
structure Blocks (hy : G.rsq y = 0) (P : Law K W J) : Prop where
  initial : ∑ i, (B i).F = y
  central : ∀ w i, G.model.ad (m w) (B i).H = 0
  error : ∀ w, G.rsq (m w) = m (P.sq w) + ∑ i, (B i).γ (G.rsq (m w)) • (B i).H
  end_zero : ∀ w, ∑ i, (B i).b w • (B i).H = 0
  end_cycle : ∀ w i, (B i).b (P.sq w) = 0
  lower_cycle : ∀ w i, (B i).lower (P.sq w) = G.model.ad (m w) ((B i).L w)
  upper_cycle : ∀ w i, (B i).upper (P.sq w) = G.model.ad (m w) ((B i).U w)
  low_square : ∀ w i, G.rsq ((B i).L w) = 0
  top_square : ∀ w i, G.rsq ((B i).U w) = 0
  mixed : ∀ w i, G.model.ad ((B i).L w) ((B i).U w) ∈ K ∙ (B i).H
  separated : ∀ w i j, i ≠ j → ∀ a b c e : K,
    G.model.ad (a • (B i).L w + b • (B i).U w) (c • (B j).L w + e • (B j).U w) = 0
  ker : ∀ w, G.model.ad y (representative m B w) = 0
  disj : ∀ w, representative m B w ∈ orbitImage y → w = 0
  gen : (G.model.ad y).ker ≤ orbitImage y ⊔ (representative m B).range

def common (w : W) : K := ∏ i, (B i).den w
def rest (i : I) (w : W) : K := ∏ j ∈ Finset.univ.erase i, (B j).den w
def coefficient (i : I) (w : W) : K := common B w * rest B i w * (B i).num m w
def row (i : I) (w : W) := (common B w)^2 • (B i).L w + coefficient m B i w • (B i).U w
def lift (w : W) := (common B w)^2 • m w + ∑ i, row m B i w
def slope (P : Law K W J) (w : W) :=
  (common B w)^2 • m (P.sq w) + G.model.ad (m w) (∑ i, row m B i w)

theorem common_zero : common B 0 = 1 := by simp only [common,Block.den_zero,Finset.prod_const_one]
theorem rest_zero (i : I) : rest B i 0 = 1 := by
  simp only [rest,Block.den_zero,Finset.prod_const_one]
theorem coefficient_zero (i : I) : coefficient m B i 0 = 0 := by
  rw [coefficient,Block.num_zero,mul_zero]
theorem row_zero (i : I) : row m B i 0 = (B i).F := by
  rw [row,common_zero,one_pow,one_smul,coefficient_zero,zero_smul,add_zero,Block.L_zero]

end
end PhaseTwo.Manuscript.Long
