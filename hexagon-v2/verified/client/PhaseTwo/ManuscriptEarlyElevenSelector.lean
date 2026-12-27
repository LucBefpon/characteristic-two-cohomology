import PhaseTwo.ManuscriptEarlyElevenEigen

/-! # Selecting genuine Ext weight spaces -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension2C.ParabolicNonzeroWeights CharTwo.Extension2C.ParabolicWeylLift
open MvPolynomial

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} {ι : P.Hom G}

/-- The torus weight subspace inside actual degree-`q` Ext. -/
def ExtSpace (ι : P.Hom G) (F : G.Flag) (q : ℕ) (a : F.P) : Submodule K P.FirstExt where
  carrier := {y | y ∈ P.FirstExtq q ∧ weight ι F a y}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => by rw [map_zero,smul_zero]⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1,fun t g hg => by
    rw [map_add,hx.2 t g hg,hy.2 t g hg,smul_add]⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1,fun t g hg => by
    rw [map_smul,hx.2 t g hg,smul_comm]⟩

omit [Algebra.FiniteType K A] in
theorem select (hb : F.minus ≤ (ι.point (R := K)).range)
    (s : Finset F.P) (v : F.P → P.FirstExt) (hv : ∀ b, weight ι F b (v b))
    {y : P.FirstExt} (hy : weight ι F a y) (he : y = ∑ b ∈ s, v b) :
    y = if a ∈ s then v a else 0 := by
  let f (b : F.P) := if a = b then y else 0
  let u (b : F.P) := if b ∈ s then v b else 0
  have hsum (t : TorusPoints K F.rank) : ∑ b ∈ insert a s, (character b t : K) • f b =
      ∑ b ∈ insert a s, (character b t : K) • u b := by
    obtain ⟨g,hg⟩ := torus_le hb (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_insert_self _ _)]
    · rw [show f a = y from ite_eq_left rfl, ← hy t g hg, he,map_sum]
      rw [← Finset.sum_subset (Finset.subset_insert a s) (fun b _ hn => by
        rw [show u b = 0 from ite_eq_right hn,smul_zero])]
      exact Finset.sum_congr rfl fun b hm => by rw [hv b t g hg,show u b = v b from ite_eq_left hm]
    · intro b _ hn
      rw [show f b = 0 from ite_eq_right (Ne.symm hn),smul_zero]
  exact (show f a = y from ite_eq_left rfl).symm.trans
    (coefficient_eq (K := K) (insert a s) f u hsum a (Finset.mem_insert_self _ _))

end
end PhaseTwo.Manuscript.Parabolic
