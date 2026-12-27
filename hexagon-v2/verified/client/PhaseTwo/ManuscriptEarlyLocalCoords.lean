import PhaseTwo.ManuscriptEarlyLocalData

/-! # The three blocks in the tangent space of the stabilized slice -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Slice
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep Germ Stabilization CharTwo.Local.Pairs MvPolynomial

variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
  [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {y : G.lie}
  {hy : G.rsq y = 0} {P : Law K W J}

variable {n : ℕ} (b : Module.Basis (Fin n) K (orbitImage y))
local notation "Nι" => Fin n
local notation "o" => O K (Slots Nι J)
local notation "Rloc" => RingAt (o)
local notation "q" => Germ.eval (o)
local notation "T" => total Nι P.D
local notation "δ" => Germ.differential (o) (T)
local notation "ρ" => rename (z (I := Nι) (J := J)) (R := K)

omit [CharP K 2] in
theorem origin_rename (K J : Type) [Field K] (n : ℕ) :
    (O K (Slots (Fin n) J)).comp (rename (z (I := Fin n) (J := J))) = O K J := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply,rename_X,O_X,O_X]

def coords (P : Law K W J) (a : tangentSpace (o)) : LieSpace y W :=
  coordDir (b.prod (P.basis.prod b)) a

theorem coords_bijective (P : Law K W J) : Function.Bijective (coords b P) :=
  coordDir_bijective (b.prod (P.basis.prod b)) (o)

variable (P : Law K W J)

theorem coords_first (a : tangentSpace (o)) : (coords b P a).1 = ∑ i : Fin n, (a.val (X (u i)) : K) • b i := by
  rw [← b.sum_repr (coords b P a).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Module.Basis.prod_repr_inl b (P.basis.prod b),← Module.Basis.coord_apply,
    coords,coordDir_coord]

theorem coords_third (a : tangentSpace (o)) : (coords b P a).2.2 = ∑ i : Fin n, (a.val (X (v i)) : K) • b i := by
  rw [← b.sum_repr (coords b P a).2.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Module.Basis.prod_repr_inr P.basis b,← Module.Basis.prod_repr_inr b (P.basis.prod b),
    ← Module.Basis.coord_apply,coords,coordDir_coord]

theorem coords_second (a : tangentSpace (o)) : (coords b P a).2.1 =
    coordDir P.basis (preTangent (ρ) (origin_rename K J n) a) := by
  apply P.basis.equivFun.injective
  funext j
  change P.basis.repr _ j = P.basis.coord j _
  rw [← Module.Basis.prod_repr_inl P.basis b,← Module.Basis.prod_repr_inr b (P.basis.prod b),
    ← Module.Basis.coord_apply,coords,coordDir_coord,coordDir_coord]
  change a.val (X (z j)) = a.val ((ρ) (X j))
  rw [rename_X]

end Slice

end
end PhaseTwo.Manuscript.Local
