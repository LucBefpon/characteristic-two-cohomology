import PhaseTwo.ManuscriptMinusculeCartan
import PhaseTwo.ManuscriptMinusculeClass
import CharTwo.ExampleSpinChevalley

/-!
# Chevalley-coordinate formulas for the highest polynomial and its cohomology class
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

open CharTwo.DegreeTable
variable {n : ℕ} {R : CartanSystem n} {ht : HasType d R} (sc : SimplyConnected ht)
    {w : Fin n → ℤ}

open MvPolynomial

theorem member (hp : Pinned p) (hw : sc.weightEquiv lam = w)
    (hm : IsSelfDualMinuscule R w) (s : Finset ↥R.posRoots) :
    s ∈ minPartSet R w ↔ (roots hp.red ht).finsetCongr s ∈ partitions d lam := by
  rw [partitions,selections,minPartSet,partSet,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    Finset.mem_filter,Finset.mem_powerset,and_iff_right (Finset.subset_univ _),
    Equiv.finsetCongr_apply,Finset.card_map,Finset.sum_map,
    length sc hp.red hw hm,displacement sc hp hw]
  have he : ∑ x ∈ s, ((roots hp.red ht).toEmbedding x).val =
      ht.rootMap (∑ x ∈ s, x.val) := by rw [map_sum];rfl
  rw [he,ht.rootMap_injective.eq_iff]

def realize (hp : Pinned p) (ht : HasType d R) :
    MvPolynomial ↥R.posRoots K →ₐ[K] G.Q := aeval (fun i => c hp (roots hp.red ht i))

theorem realize_part (hp : Pinned p) (hw : sc.weightEquiv lam = w)
    (hm : IsSelfDualMinuscule R w) :
    realize hp ht (partPolyQB R K (minPartSet R w)) = sum hp lam := by
  rw [partPolyQB,map_sum,sum]
  apply Finset.sum_equiv (roots hp.red ht).finsetCongr (member sc hp hw hm)
  intro s _
  rw [map_prod,Equiv.finsetCongr_apply,Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => aeval_X _ _

/-- The actual polynomial, its normalized initial form, and the nonzero
restriction of its class to the opposite Borel first kernel. -/
def Represents (hp : Pinned p) (ht : HasType d R) (lam : F.P)
    (P : MvPolynomial ↥R.posRoots K) : Prop :=
  ∃ (h : d.Dominant lam) (z : G.polyD.cycles),
    z.val = realize hp ht P ∧ z.val = initialForm hp.red F d (cascade p) h ∧
    G.barExt (G.cupClass z) ∈ G.FirstExtq (d.degree lam).toNat ∧
    (Hull.incl F.minus).pullExt (G.barExt (G.cupClass z)) ≠ 0

theorem represents (hp : Pinned p) (hw : sc.weightEquiv lam = w)
    (hm : IsSelfDualMinuscule R w) :
    Represents hp ht lam (partPolyQB R K (minPartSet R w)) := by
  have h := minuscule sc hp.red hw hm
  have e := selfDual sc hp.red hw hm
  exact ⟨dominant h,cycle hp h e,(realize_part sc hp hw hm).symm,(formula hp h).symm,
    degree hp h e,restriction hp h e⟩

end
end PhaseTwo.ManuscriptMinuscule
