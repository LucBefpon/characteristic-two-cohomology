import CharTwo.SymbolBiProjection
import CharTwo.SymbolRowRank
import CharTwo.SymbolTower
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The two-sided Peter–Weyl maps from a cumulative lower bound

Both height spaces and maps are explicit. An ordinary bound on the
dimensions of the two-sided stages suffices for surjectivity. The
character criterion concerns single left highest functions and
the stabilizer relation at the longest representative.
-/
namespace CharTwo.AffineGroup.BigCell
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {W : Weights K (G.Point K) Λ} (B : BigCell W)

/-- Character coverage expressed in terms of the left regular action. -/
def Covers (R : Rows B.weights) : Prop :=
  ∀ i, (∃ a : A, a ≠ 0 ∧ W.Highest G.regularL i.1 a) → B.Matched i →
    ∃ m j, i = R.wt m j

theorem peaks {R : Rows B.weights} (hc : B.Covers R) :
    B.decomposition.Peaks R ⊤ B.test where
  stable _ _ _ := Submodule.mem_top
  up := bi_raises B.split B.unit B.up
  test i x _ hn hx :=
    ⟨B.highest_nonzero hx hn,hc i ⟨x,hn,B.upper_left hx⟩ (B.matched hx hn)⟩

theorem empty {R : Rows B.weights} (hc : B.Covers R) : (B.stages 0).space = ⊥ := by
  have h := (B.peaks hc).layer_zero
  rw [Weights.Split.layer,top_inf_eq] at h
  exact h

theorem diagonal_split (B : BigCell W) : W.Split G.diagonal :=
  B.add.restrict_split G.diagonal_biaction B.decomposition

theorem diagonal_raises : B.diagonal_split.Raises :=
  B.diagonalUp

/-- The genuine two-sided height filtration on the coordinate algebra. -/
def tower {R : Rows B.weights} (hc : B.Covers R) : Tower G.σ.toLinearMap B.diagonal_split where
  P := B.stages
  base := B.empty hc
  exhaust := bi_exhaust B.split B.unit
  stable m g x hx := by
    rw [G.diagonal_biaction]
    exact B.decomposition.level_stable _ _ _ hx
  bound _ _ hx := B.add.restrict_bound G.diagonal_biaction B.decomposition
    (B.decomposition.bound hx)

variable (R : Rows B.weights)

/-- The dimension predicted by the ordinary Weyl characters. -/
def size (m : ℕ) : ℕ :=
  ∑ j, Module.finrank K (G.Induced W (R.wt m j).1) * Module.finrank K (G.Induced W (R.wt m j).2)

/-- The cumulative lower estimate, independent of the row maps. -/
def Lower : Prop :=
  ∀ m, ∑ k ∈ Finset.range m, B.size R k ≤ Module.finrank K (B.stages m).space

abbrev FactorsAt (m : ℕ) := ∀ j, Factor W (R.wt m j)

theorem rank_factors [∀ i, Module.Finite K (G.Induced W i)] (m : ℕ) :
    Module.finrank K (B.FactorsAt R m) = B.size R m := by
  unfold FactorsAt size
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun j _ => Module.finrank_tensorProduct

variable [∀ i, Module.Finite K (G.Induced W i)]

def rows (m : ℕ) : (B.stages (m+1)).space →ₗ[K] B.FactorsAt R m :=
  LinearMap.pi fun j => B.component _ (R.height m j)

theorem rows_apply (m : ℕ) (x : (B.stages (m+1)).space) (j : R.Index m) :
    B.rows R m x j = B.component _ (R.height m j) x := rfl

variable {R}

theorem rows_kernel (hc : B.Covers R) (m : ℕ) (x : (B.stages (m+1)).space) :
    B.rows R m x = 0 ↔ x.val ∈ (B.stages m).space := by
  have he := (B.peaks hc).rows_zero_iff (n := m) (x := x.val) ⟨Submodule.mem_top,x.property⟩
  refine ⟨fun h => (he.mp (fun j => ?_)).2,fun h => funext fun j => ?_⟩
  · exact (B.component_zero _ (R.height m j) x).mp (congrFun h j)
  · exact (B.component_zero _ (R.height m j) x).mpr (he.mpr ⟨Submodule.mem_top,h⟩ j)

/-- Simultaneous two-sided projection onto the regular tensor sections. -/
def projections (hc : B.Covers R) :
    RowMaps (fun n => (B.stages n).space) (B.FactorsAt R) where
  zero := B.empty hc
  row := B.rows R
  kernel := B.rows_kernel hc

theorem stage_upper (hc : B.Covers R) (m : ℕ) :
    Module.Finite K (B.stages m).space ∧
      Module.finrank K (B.stages m).space ≤ ∑ k ∈ Finset.range m, B.size R k := by
  have h := (B.projections hc).upper m
  simp only [B.rank_factors] at h
  exact h

theorem rows_onto (hc : B.Covers R) (hl : B.Lower R) (m : ℕ) :
    Function.Surjective (B.rows R m) := by
  apply (B.projections hc).onto m
  simp only [B.rank_factors]
  exact hl _

theorem stage_size (hc : B.Covers R) (hl : B.Lower R) (m : ℕ) :
    Module.finrank K (B.stages m).space = ∑ k ∈ Finset.range m, B.size R k :=
  Nat.le_antisymm (B.stage_upper hc m).2 (hl m)

end
end CharTwo.AffineGroup.BigCell
