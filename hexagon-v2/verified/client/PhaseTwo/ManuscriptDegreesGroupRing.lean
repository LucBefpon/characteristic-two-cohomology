import PhaseTwo.ManuscriptDegreesResidueSeries

/-! # From full formal characters to grouped dimensions -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

namespace Residue
variable {M : Type} [AddCommGroup M] (u : F.P →+ M)

section
variable {P N : Type} [AddCommGroup P] [AddCommGroup N]

def groupMap (v : P →+ N) : Group P →+* Group N := AddMonoidAlgebra.mapDomainRingHom ℤ v

theorem group_comp (v : P →+ M) (w : M →+ N) :
    groupMap (w.comp v) = (groupMap w).comp (groupMap v) :=
  AddMonoidAlgebra.mapDomainRingHom_comp w v

theorem group_sum (v : P →+ N) (x : Group P) (a : N) :
    (groupMap v x).coeff a = ∑ i ∈ x.coeff.support with v i = a, x.coeff i := by
  change Finsupp.mapDomain v x.coeff a = _
  simp only [Finsupp.mapDomain_apply,Finsupp.sum,Finsupp.single_apply,Finset.sum_filter]

theorem group_finite [Fintype P] (v : P →+ N) (x : Group P) (a : N) :
    (groupMap v x).coeff a = ∑ i : P, if v i = a then x.coeff i else 0 := by
  rw [group_sum,Finset.sum_filter]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi,ite_self]

end

theorem part_sup (q : ℕ) (a : M) :
    part red d u q a =
      ((d.cupChar red q).coeff.support.filter fun i => u i = a).sup (Rational.part red d q) := by
  apply le_antisymm
  · intro x hx
    rw [←(d.split (G.cupUntwist red.smooth).rep).sum_proj x]
    apply Submodule.sum_mem
    intro i hi
    by_cases hz : (d.split (G.cupUntwist red.smooth).rep).proj i x = 0
    · rw [hz]
      exact Submodule.zero_mem _
    have hp : (d.split (G.cupUntwist red.smooth).rep).proj i x ∈ Rational.part red d q i :=
      ⟨(d.split (G.cupUntwist red.smooth).rep).proj_mem (S := G.untwistGrading.part q) (fun g _ => untwistGrading_stable red.smooth q g) hx.1 i,
        (d.split (G.cupUntwist red.smooth).rep).weight_proj i x⟩
    have hm : i ∈ (d.cupChar red q).coeff.support := by
      rw [Finsupp.mem_support_iff,cupChar_coeff,←nat_part red d]
      let := Rational.finite_part red d q i
      intro h
      rw [Submodule.finrank_eq_zero.mp (Int.ofNat_inj.mp h),Submodule.mem_bot] at hp
      exact hz hp
    have ha : u i = a := Classical.byContradiction fun hn => hz (hx.2 i hn)
    exact (Finset.le_sup (f := Rational.part red d q) (Finset.mem_filter.mpr ⟨hm,ha⟩)) hp
  apply Finset.sup_le
  intro i hi x hx
  exact ⟨hx.1,(Finset.mem_filter.mp hi).2 ▸ mem_band_of_weight red d u hx.2⟩

theorem sup_rank (q : ℕ) (S : Finset F.P) :
    finrank K ↥(S.sup (Rational.part red d q)) = ∑ i ∈ S, finrank K (Rational.part red d q i) := by
  have : Module.Finite K (G.untwistGrading.part q) := by rw [untwistGrading_nat];exact cup_untwist_finite G q
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty,finrank_bot,Finset.sum_empty]
  | @insert i S hi ih =>
    let U := Rational.part red d q i
    let V := S.sup (Rational.part red d q)
    have hv : V ≤ LinearMap.ker ((d.split (G.cupUntwist red.smooth).rep).proj i) := by
      apply Finset.sup_le
      intro j hj x hx
      exact (d.split (G.cupUntwist red.smooth).rep).proj_other (fun he => hi (he ▸ hj)) hx.2
    have hd : U ⊓ V = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact (Submodule.mem_bot _).mpr (((d.split (G.cupUntwist red.smooth).rep).proj_same hx.1.2).symm.trans (hv hx.2))
    let := Rational.finite_part red d q i
    have : Module.Finite K V := Submodule.finiteDimensional_of_le (show V ≤ G.untwistGrading.part q from
      Finset.sup_le fun _ _ => inf_le_left)
    have he := U.finrank_sup_add_finrank_inf_eq V
    rw [hd,finrank_bot,add_zero] at he
    rw [Finset.sum_insert hi,Finset.sup_insert,←ih]
    exact he

theorem grouped [Fintype M] (q : ℕ) : groupMap u (d.cupChar red q) = row red d u ⊥ q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  change (groupMap u (d.cupChar red q)).coeff a = dimension red d u ⊥ q a
  rw [group_sum,dim_bot,part_sup,sup_rank,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Rational.nat_part,cupChar_coeff]


end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
