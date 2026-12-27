import PhaseTwo.ManuscriptMinusculeCoordinates

/-!
# The action on the sum over all signed triples with given weight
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

open CharTwo.Extension2C.ParabolicSubalgebra
variable {w : Module.End ℤ F.P} {g : G.Point K} {i j : ↥d.signedRoots}

def triples (d : F.Data) (lam : F.P) : Finset (Finset ↥d.signedRoots) :=
  (Finset.powersetCard 3 (Finset.univ : Finset ↥d.signedRoots)).filter fun s =>
    ∑ i ∈ s, i.val = (2 : ℤ) • lam

def tripleSum (hp : Pinned p) (lam : F.P) : G.Q :=
  ∑ s ∈ triples d lam, ∏ i ∈ s, signedC hp i

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem mem_triples (s : Finset ↥d.signedRoots) :
    s ∈ triples d lam ↔ s.card = 3 ∧ ∑ i ∈ s, i.val = (2 : ℤ) • lam := by
  rw [triples,Finset.mem_filter,Finset.mem_powersetCard,
    and_iff_right (Finset.subset_univ _)]

def perm (hw : w ∈ d.reflections) (h : Permutes p g w) :
    ↥d.signedRoots ≃ ↥d.signedRoots :=
  Equiv.ofBijective (fun i => ⟨w i.val,(h _ i.property).choose⟩)
    (Finite.injective_iff_bijective.mp fun _ _ he => Subtype.ext
      (reflections_injective d hw (congrArg Subtype.val he)))

omit [Algebra.FiniteType K A] in
theorem mem_perm (hw : w ∈ d.reflections) (h : Permutes p g w) (s : Finset ↥d.signedRoots) :
    s ∈ triples d lam ↔ (perm hw h).finsetCongr s ∈ triples d (w lam) := by
  rw [mem_triples,mem_triples,Equiv.finsetCongr_apply,Finset.card_map,Finset.sum_map]
  have he : ∑ x ∈ s, ((perm hw h).toEmbedding x).val = w (∑ x ∈ s, x.val) := by
    rw [map_sum];rfl
  rw [he,← map_smul,(reflections_injective d hw).eq_iff]

theorem translate (hp : Pinned p) (hw : w ∈ d.reflections) (hg : F.Implements g w)
    (h : Permutes p g w) (lam : F.P) :
    G.adjoint.act g (tripleSum hp lam) = tripleSum hp (w lam) := by
  apply sub_eq_zero.mp
  apply (Highest.atVector_eq_zero_iff _).mp
  intro v
  rw [map_sub,sub_eq_zero,Highest.atVector_adjoint_act,tripleSum,tripleSum,map_sum,map_sum]
  apply Finset.sum_equiv (perm hw h).finsetCongr (mem_perm hw h)
  intro s _
  rw [map_prod,Equiv.finsetCongr_apply,Finset.prod_map,map_prod]
  exact Finset.prod_congr rfl fun i _ => moved hp hw hg h rfl v

end
end PhaseTwo.ManuscriptMinuscule
