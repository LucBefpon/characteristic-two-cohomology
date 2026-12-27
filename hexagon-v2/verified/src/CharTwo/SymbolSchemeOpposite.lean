import CharTwo.SymbolSchemeEquations
import CharTwo.SymbolIndexFlags
import CharTwo.SymbolIndexRetraction

/-!
# Scheme intersection of opposite Borels

The sum of their defining ideals equals the defining ideal of the
torus, without passing to its radical. We decompose regular functions
into simultaneous torus weights to exclude infinitesimal intersection.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ}

namespace Torus
variable [Infinite K] (T : G.Torus r) {η i : Lattice r} {a : A}

theorem half_vanishing (hi : i ≠ 0) (ha : a ∈ T.testWeights.eig G.diagonal i)
    (hn : 0 ≤ Lattice.pair i η) : a ∈ Hull.ideal (T.half η) := by
  intro x hx
  obtain ⟨_,⟨t,rfl⟩,h⟩ := T.half_limit hx
  obtain ⟨p,hp,he⟩ := h a
  have hz : G.ε a = 0 := by
    have ee := T.vanishes_on_torus hi ha 1
    rwa [map_one,Point.one_eval,Algebra.algebraMap_self_apply] at ee
  apply poly_nonpositive p _ hn (hp.trans (T.vanishes_on_torus hi ha t))
  intro z
  have hw := T.flow_weight ha η z x
  rw [hz,sub_zero,sub_zero] at hw
  rw [he,hw,←mul_assoc,←Units.val_mul,mul_inv_cancel,zpow_zero]

theorem half_ideal_sum (η : Lattice r) :
    Hull.ideal (T.half η) ⊔ Hull.ideal (T.half (-η)) = Hull.ideal T.τ.range := by
  refine le_antisymm (sup_le (fun _ ha _ hx => ha _ (T.torus_half η hx))
    (fun _ ha _ hx => ha _ (T.torus_half (-η) hx))) ?_
  intro a ha
  rw [←T.diagonal_split.sum_proj a]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i = 0
  · subst i
    apply Ideal.mem_sup_left
    intro x hx
    obtain ⟨t,u,hu,rfl⟩ := T.torus_factor_exists hx
    rw [T.projection_eval t hu]
    exact ha _ ⟨t,rfl⟩
  rcases le_total 0 (Lattice.pair i η) with hn|hn
  · exact Ideal.mem_sup_left (T.half_vanishing hi (T.diagonal_split.weight_proj i a) hn)
  exact Ideal.mem_sup_right (T.half_vanishing hi (T.diagonal_split.weight_proj i a)
    (by rw [reverse_pair]; exact neg_nonneg.mpr hn))

theorem half_intersection_scheme (η : Lattice r) (S : Type) [CommRing S] [Algebra K S] :
    ((Hull.incl (T.half η)).point (R := S)).range ⊓
      ((Hull.incl (T.half (-η))).point (R := S)).range =
      ((Hull.incl T.τ.range).point (R := S)).range := by
  apply Subgroup.ext
  intro x
  rw [Subgroup.mem_inf,Hull.points,Hull.points,Hull.points]
  change (Hull.ideal (T.half η) ≤ RingHom.ker x.eval.toRingHom ∧
    Hull.ideal (T.half (-η)) ≤ RingHom.ker x.eval.toRingHom) ↔
      Hull.ideal T.τ.range ≤ RingHom.ker x.eval.toRingHom
  rw [←sup_le_iff,T.half_ideal_sum]

end Torus

namespace Flag.Data
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  {F : G.Flag} (d : F.Data) (h : G.Reductive)
include d h

theorem opposite_ideal :
    Hull.ideal F.plus ⊔ Hull.ideal F.minus = Hull.ideal F.T.τ.range := by
  rw [(d.halves h).1,(d.halves h).2,F.T.half_ideal_sum]

theorem opposite_scheme (S : Type) [CommRing S] [Algebra K S] :
    ((Hull.incl F.plus).point (R := S)).range ⊓ ((Hull.incl F.minus).point (R := S)).range =
      ((Hull.incl F.T.τ.range).point (R := S)).range := by
  rw [(d.halves h).1,(d.halves h).2,F.T.half_intersection_scheme]

end Flag.Data
end
end CharTwo.AffineGroup
