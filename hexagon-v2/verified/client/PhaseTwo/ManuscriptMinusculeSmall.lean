import PhaseTwo.ManuscriptMinusculeClassical

/-!
# The two-vertex matchings in low rank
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

open CharTwo.DegreeTable MvPolynomial

theorem one_edge {R : Type} [CommRing R] (M : Matrix (Fin (2*1)) (Fin (2*1)) R) :
    pfaffian M = M 0 1 := by
  have h : Fintype.card (PerfectMatching 1) = 1 := card_perfectMatching 1
  obtain ⟨f,hf⟩ := Fintype.card_eq_one_iff.mp h
  have hu : (Finset.univ : Finset (PerfectMatching 1)) = {f} := by
    ext g
    rw [Finset.mem_singleton,iff_of_true (Finset.mem_univ _) (hf g)]
  have he : matchingEdges f = {(0,1)} := by
    obtain ⟨⟨i,j⟩,hij⟩ := Finset.card_eq_one.mp (matchingEdges_card f)
    have ht := ((mem_matchingEdges f (i,j)).mp (hij.symm ▸ Finset.mem_singleton_self _)).1
    change i < j at ht
    have hi : i = 0 := Fin.ext (by change i.val = 0;omega)
    have hj : j = 1 := Fin.ext (by change j.val = 1;omega)
    rw [hij,hi,hj]
  rw [pfaffian,hu,Finset.sum_singleton,he,Finset.prod_singleton]

theorem singleton {n : ℕ} {R : CartanSystem n} (w : Fin n → ℤ) (i : ↥R.posRoots)
    (hc : (cascadeSupport R w).card = 1) (he : twoLamVec R w = i.val) :
    minPartSet R w = {{i}} := by
  ext s
  rw [minPartSet,partSet,Finset.mem_filter,and_iff_right (Finset.mem_univ _),hc,he,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.sum_singleton] at h'
    rw [show j = i from Subtype.ext h']
  rintro rfl
  simp

theorem b1 : minPartSet (typeB 1) (unitVec 0) = {{edgeRootB 1 0 1 (by decide)}} :=
  singleton _ _ (by decide) (by ext i;fin_cases i;rfl)

theorem b2 : minPartSet (typeB 2) (unitVec 1) = {{edgeRootB 2 0 1 (by decide)}} :=
  singleton _ _ (by decide) (by ext i;fin_cases i <;> rfl)

end
end PhaseTwo.ManuscriptMinuscule
