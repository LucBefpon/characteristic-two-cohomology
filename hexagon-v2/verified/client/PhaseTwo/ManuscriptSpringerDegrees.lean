import PhaseTwo.ManuscriptSpringerChart

/-!
# Which signed-root directions can occur in a leading coefficient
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

variable [IsAlgClosed K] [Algebra.FiniteType K A] {v : G.lie}

def rotate (d : F.Data) (t : TorusPoints K F.rank) (x : d.RootCoordinates) : d.RootCoordinates :=
  (x.1,fun i => (character i.val t : K) * x.2 i)

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rotate_embedding (d : F.Data) (t : TorusPoints K F.rank) (x : d.RootCoordinates) :
    d.rootEmbedding (rotate d t x) = localAd (F.T.τ t) (d.rootEmbedding x) := by
  rw [rootEmbedding_apply,rootEmbedding_apply,map_add,
    F.T.tangent_weight_zero x.1.property,character_zero,Units.val_one,one_smul,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,d.signedVector_weight i,smul_comm,smul_smul]
    rfl

theorem simultaneous (d : F.Data) (hv : Eigen η n v) (hr : d.RootRank) (t : Kˣ) :
    rotate d (cocharacter η t) ((columnBasis hr).symm v) = (t : K)^n • (columnBasis hr).symm v := by
  apply columns_injective d
  rw [rotate_embedding,map_smul,show d.rootEmbedding ((columnBasis hr).symm v) = v from
    (columnBasis hr).apply_symm_apply v,hv t]

theorem toral_zero (hr : d.RootRank) (hv : Eigen η n v) (hn : 0 < n) :
    ((columnBasis hr).symm v).1 = 0 := by
  by_contra hh
  have h : (n : ℤ) = 0 := by
    apply Lattice.powers_separate (K := K)
    intro t
    apply Units.ext
    rw [zpow_natCast,Units.val_pow_eq_pow_val,Units.val_one]
    apply smul_left_injective K hh
    change (t : K)^n • ((columnBasis hr).symm v).1 = (1:K) • ((columnBasis hr).symm v).1
    rw [one_smul]
    exact (congrArg Prod.fst (simultaneous d hv hr t)).symm
  omega

theorem degree_at (hr : d.RootRank) (hv : Eigen η n v) (i : d.signedRoots)
    (hi : ((columnBasis hr).symm v).2 i ≠ 0) : Lattice.pair i.val η = n := by
  apply sub_eq_zero.mp
  apply Lattice.powers_separate (K := K)
  intro t
  rw [zpow_sub,mul_inv_eq_one,← character_pair]
  apply Units.ext
  rw [zpow_natCast,Units.val_pow_eq_pow_val]
  apply mul_right_cancel₀ hi
  exact congrArg (fun z : d.RootCoordinates => z.2 i) (simultaneous d hv hr t)

end
end PhaseTwo.ManuscriptSpringer
