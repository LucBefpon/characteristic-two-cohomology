import PhaseTwo.ManuscriptSpringerInverse
import PhaseTwo.ManuscriptSpringerRank

/-!
# Root directions and their ordered polynomial products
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

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [Infinite K] [Fintype ι]

/-- The root directions of strictly positive degree for a fixed cocharacter. -/
structure Frame (F : G.Flag) (η : F.Y) (ι : Type) [Fintype ι] where
  weight : ι → F.P
  q : ∀ i, F.Parameter (weight i)
  degree : ι → ℕ
  degree_eq : ∀ i, Lattice.pair (weight i) η = degree i
  positive : ∀ i, 0 < degree i
  b : ι → A
  dual : ∀ i j, (PhaseTwo.Manuscript.Forms.Parameter.vector (q i)).val.lin (b j) =
    if i = j then 1 else 0
  spans : ∀ n : ℕ, 0 < n → ∀ v : G.lie, Eigen η n v →
    (∑ i ∈ Finset.univ.filter (fun i => degree i = n),
      v.val.lin (b i) • PhaseTwo.Manuscript.Forms.Parameter.vector (q i)) = v

namespace Frame
variable (e : Frame F η ι)

abbrev vec (i : ι) : G.lie := PhaseTwo.Manuscript.Forms.Parameter.vector (e.q i)

def cut (n : ℕ) := Finset.univ.filter (fun i => e.degree i < n)
def layer (n : ℕ) := Finset.univ.filter (fun i => e.degree i = n)

theorem cut_next (n : ℕ) : e.cut (n+1) = e.cut n ∪ e.layer n := by
  ext i
  simp only [cut,layer,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  omega

theorem cut_disjoint (n : ℕ) : Disjoint (e.cut n) (e.layer n) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (Finset.mem_filter.mp hi).2.ne (Finset.mem_filter.mp hj).2

def initialVector (s : Finset ι) (n : ℕ) (t : ι → K) : G.lie :=
  ∑ i ∈ s.filter (fun i => e.degree i = n), t i • e.vec i

theorem read_vector (s : Finset ι) (n : ℕ) (t : ι → K) (j : ι) (hj : j ∈ s)
    (hn : e.degree j = n) : (e.initialVector s n t).val.lin (e.b j) = t j := by
  let f : G.lie →ₗ[K] K := G.jetCovector (e.b j)
  change f (e.initialVector s n t) = _
  rw [initialVector,map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_filter.mpr ⟨hj,hn⟩)]
  · rw [map_smul,smul_eq_mul,show f (e.vec j) = 1 from (e.dual j j).trans (ite_eq_left rfl),
      mul_one]
  intro i _ hi
  rw [map_smul,show f (e.vec i) = 0 from (e.dual i j).trans (ite_eq_right hi),smul_zero]

structure Word (s : Finset ι) (w : Patch G ι) : Prop where
  support : ∀ t t', (∀ i ∈ s, t i = t' i) → atPoint w t = atPoint w t'
  positive : ∀ θ : F.Y, ∀ t : ι → K, (∀ i ∈ s, t i ≠ 0 → 0 < Lattice.pair (e.weight i) θ) →
    atPoint w t ∈ F.T.rising θ
  action : ∀ z : TorusPoints K F.rank, ∀ t : ι → K,
    F.T.τ z * atPoint w t * (F.T.τ z)⁻¹ =
      atPoint w (fun i => (character (e.weight i) z : K) * t i)
  starts : ∀ n, 0 < n → (∀ i ∈ s, n ≤ e.degree i) → ∀ t, Profile η n (atPoint w t) (e.initialVector s n t)

end Frame

end
end PhaseTwo.ManuscriptSpringer
