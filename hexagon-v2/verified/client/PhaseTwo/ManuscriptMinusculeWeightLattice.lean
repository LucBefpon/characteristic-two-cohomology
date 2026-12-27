import PhaseTwo.ManuscriptMinusculeCartan
import PhaseTwo.ManuscriptNormalWeights

/-!
# Fundamental weights from simple connectivity in the isogeny sense
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.DegreeTable CharTwo.PhaseTwo.AC

theorem weights {n : ℕ} {R : CartanSystem n} (ht : HasType d R)
    (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G) :
    Nonempty (DegreeTable.SimplyConnected ht) := by
  have hz := ManuscriptNormal.coordinates hs hc d
  have ex (i : Fin n) : ∃ a : F.P, restriction d a =
      fun j => if ht.simpleEquiv i = j then 1 else 0 := hz.2 _
  choose ω he using ex
  have hω (i j : Fin n) :
      pair (ω i) (ht.simpleCoroot j) = if i = j then 1 else 0 := by
    have h := congrFun (he i) (ht.simpleEquiv j)
    simp only [Equiv.apply_eq_iff_eq] at h
    exact h
  refine ⟨ω,hω,eq_top_iff.mpr fun x _ => ?_⟩
  let c (i : Fin n) := restriction d x (ht.simpleEquiv i)
  have h : x = ∑ i, c i • ω i := by
    apply hz.1
    funext j
    obtain ⟨k,rfl⟩ := ht.simpleEquiv.surjective j
    rw [map_sum,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,he,Equiv.apply_eq_iff_eq,smul_eq_mul,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

end
end PhaseTwo.ManuscriptMinuscule
