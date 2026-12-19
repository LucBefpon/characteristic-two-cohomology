import CharTwo.OrbitSaturation
import CharTwo.SymbolRootRows

/-!
# Transferring ranks from doubled heights to the inverse scalar twist

The two-sided height may include a central correction. It dominates
ordinary height, and it equals ordinary height on the listed weights.
All projection formulas are on the integral character lattice.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

namespace Untwist
variable [CharP K 2] [IsAlgClosed K]

theorem finrank (V : Submodule K B) [Module.Finite K (sub V)] :
    Module.finrank K (sub V) = Module.finrank K V := by
  let b := Module.finBasis K (sub V)
  let c : Module.Basis (Fin (Module.finrank K (sub V))) K V :=
    @Module.Basis.mapCoeffs _ K (sub V) _ _ _ b K _ V.module (frobeniusEquiv K 2) (fun k x => Subtype.ext (val_smul k x.val).symm)
  rw [Module.finrank_eq_card_basis c, Fintype.card_fin]

end Untwist

namespace AffineGroup.Flag.Data
open Symbol
variable {G : AffineGroup K A} {F : G.Flag} {d : F.Data} [Infinite K]

theorem Expansion.size_eq (e : d.Expansion) (n : ℕ) :
    e.size ((n:ℤ)-1) =
      ∑ m ∈ Finset.range n, ∑ i, Module.finrank K (G.Induced d.boundedWeights (e.doubled.half m i)) := by
  induction n with
  | zero => rw [size, e.upto_neg (by omega), Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [show ((n+1:ℕ):ℤ)-1 = n by omega, Finset.sum_range_succ, ← ih, e.doubled_rank]
    unfold size
    rw [e.sum_upto]
    exact congrArg (_ + ·) (Finset.sum_attach _ (fun i : d.Λ => Module.finrank K (d.nabla i.val))).symm

theorem regular_square_eig {a : A} {i : F.P} (hi : a ∈ d.weights.eig G.regularL i) :
    a^2 ∈ d.weights.eig G.regularL (i+i) := by
  rintro _ ⟨t,rfl⟩
  have he : G.regularL (F.T.τ t) a = F.T.χ i (F.T.τ t) • a := hi _ ⟨t,rfl⟩
  change Arc.leftPull (F.T.τ t) (a^2) = F.T.χ (i+i) (F.T.τ t) • a^2
  rw [map_pow, ← G.regularL_apply, he, smul_pow, Torus.χ_apply, Torus.χ_apply,
    Lattice.character_add, Units.val_mul, sq]

variable [CharP K 2] (d)

theorem regular_proj_square (a : A) (i : F.P) :
    d.regular_split.proj (i+i) (a^2) = (d.regular_split.proj i a)^2 := by
  let := G.coordinate_char
  let s := d.regular_split
  rw [← s.sum_proj a, ← frobenius_def, map_sum, map_sum, map_sum, ← frobenius_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw := s.weight_proj j a
  by_cases he : i = j
  · subst j
    exact (s.proj_same (regular_square_eig hw)).trans (congrArg (frobenius A 2) (s.proj_same hw).symm)
  · have hn : i+i ≠ j+j := by
      intro e
      apply he
      funext k
      have h := congrFun e k
      rw [Pi.add_apply,Pi.add_apply] at h
      omega
    rw [s.proj_other he hw, map_zero]
    exact s.proj_other hn (regular_square_eig hw)

theorem level_root [IsReduced A] (s : d.boundedWeights.Split G.regularL) {a : A} {m : ℤ}
    (h : a^2 ∈ s.level (2*m)) : a ∈ d.regular_split.level m := by
  intro g i hi
  change m < d.height i at hi
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← d.regular_proj_square, G.regularL_apply, ← map_pow, ← G.regularL_apply]
  have hh : 2*m < d.properHeight (i+i) := by
    apply lt_of_lt_of_le _ (d.height_le_proper _)
    rw [d.height_add]
    omega
  exact h g (i+i) hh

end AffineGroup.Flag.Data
end
end CharTwo
