import CharTwo.SymbolCentralFrame
import CharTwo.SymbolInducedOrder
import CharTwo.CascadeLattice

/-!
# A proper two-sided height for groups with central tori

Adding the sum of absolute central coordinates gives finite ordinary
dominant sublevel sets. On self-dual weights this addition is zero.
The modified height is subadditive, sufficient for restriction to the
diagonal. Its use is confined to the intermediate two-sided calculation.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def centralSize (i : F.P) : ℤ := ∑ k, |Lattice.pair i (d.central k)|

def properHeight (i : F.P) : ℤ := d.height i + d.centralSize i

theorem centralSize_nonneg (i : F.P) : 0 ≤ d.centralSize i :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem height_le_proper (i : F.P) : d.height i ≤ d.properHeight i :=
  le_add_of_nonneg_right (d.centralSize_nonneg i)

theorem proper_subadd (i j : F.P) :
    d.properHeight (i+j) ≤ d.properHeight i + d.properHeight j := by
  unfold properHeight centralSize
  rw [height_add,add_add_add_comm (d.height i) (∑ k, |Lattice.pair i (d.central k)|),
    ← Finset.sum_add_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun k _ => by rw [add_pair]; exact abs_add_le _ _)

variable {d}

omit [Infinite K] in
theorem Dominant.nonneg {i : F.P} (hi : d.Dominant i) : 0 ≤ d.height i := by
  rw [height_sum]
  exact Finset.sum_nonneg hi

theorem Dominant.nonneg_proper {i : F.P} (hi : d.Dominant i) : 0 ≤ d.properHeight i :=
  hi.nonneg.trans (d.height_le_proper i)

theorem Expansion.central (e : d.Expansion) (i : F.P) (k : Fin F.rank) :
    Lattice.pair (d.w₀ i) (d.central k) = Lattice.pair i (d.central k) := by
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← sub_pair,e i]
  have hsum : ∀ (s : Finset F.P), s ⊆ d.roots →
      Lattice.pair (∑ b ∈ s, Lattice.pair i (d.coroot b) • b) (d.central k) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty,zero_pair]
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha,add_pair,smul_pair,d.central_root a (hs (Finset.mem_insert_self _ _)),
        mul_zero,zero_add]
      exact ih (fun b hb => hs (Finset.mem_insert_of_mem hb))
  exact hsum _ d.recursion.subset

theorem Expansion.central_zero (e : d.Expansion) {i : F.P} (hi : i ∈ d.Γ) (k : Fin F.rank) :
    Lattice.pair i (d.central k) = 0 := by
  have he := e.central i k
  have hs : d.w₀ i = -i := (neg_neg _).symm.trans (congrArg Neg.neg ((d.mem_Γ i).mp hi).symm)
  rw [hs,neg_pair] at he
  omega

theorem Expansion.proper_self (e : d.Expansion) {i : F.P} (hi : i ∈ d.Γ) :
    d.properHeight i = d.height i := by
  unfold properHeight centralSize
  rw [Finset.sum_eq_zero (fun k _ => by rw [e.central_zero hi,abs_zero]),add_zero]

theorem Expansion.proper_star (e : d.Expansion) (hr : d.Reverses) (i : F.P) :
    d.properHeight (-d.w₀ i) = d.properHeight i := by
  have hh : d.height (-d.w₀ i) = d.height i := by
    have hn : d.height (-d.w₀ i) = - d.height (d.w₀ i) := neg_pair _ _
    rw [hn,hr,neg_neg]
  unfold properHeight centralSize
  rw [hh]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [neg_pair,e.central,abs_neg])

variable (d)

theorem finite_proper (m : ℤ) : {i : F.P | d.Dominant i ∧ d.properHeight i ≤ m}.Finite := by
  let I := {i : F.P | d.Dominant i ∧ d.properHeight i ≤ m}
  have hroot (i : I) (b : d.roots) : Lattice.pair i.val (d.coroot b.val) ≤ m := by
    have hi := (d.height_le_proper i.val).trans (show d.properHeight i.val ≤ m from i.property.2)
    rw [height_sum] at hi
    exact (Finset.single_le_sum i.property.1 b.property).trans hi
  have hcenter (i : I) (j : Fin F.rank) : |Lattice.pair i.val (d.central j)| ≤ m := by
    have he : d.centralSize i.val ≤ d.properHeight i.val := le_add_of_nonneg_left
      (Dominant.nonneg i.property.1)
    exact (Finset.single_le_sum (f := fun k => |Lattice.pair i.val (d.central k)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (he.trans i.property.2)
  let code₁ (i : I) (b : d.roots) : Fin (m.toNat+1) :=
    ⟨(Lattice.pair i.val (d.coroot b.val)).toNat,by have := hroot i b; omega⟩
  let code₂ (i : I) (j : Fin F.rank) : Fin ((2*m).toNat+1) :=
    ⟨(m+Lattice.pair i.val (d.central j)).toNat,by have := abs_le.mp (hcenter i j); omega⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun i : I => (code₁ i,code₂ i))
  intro i j h
  apply Subtype.ext
  apply d.coroots_central_ext
  · intro a ha
    have e : (Lattice.pair i.val (d.coroot a)).toNat = (Lattice.pair j.val (d.coroot a)).toNat :=
      congrArg Fin.val (congrFun (congrArg Prod.fst h) ⟨a,ha⟩)
    have hi := i.property.1 a ha
    have hj := j.property.1 a ha
    omega
  · intro k
    have e : (m+Lattice.pair i.val (d.central k)).toNat =
        (m+Lattice.pair j.val (d.central k)).toNat :=
      congrArg Fin.val (congrFun (congrArg Prod.snd h) k)
    have hi := abs_le.mp (hcenter i k)
    have hj := abs_le.mp (hcenter j k)
    omega

def boundedWeights : Weights K (G.Point K) F.P := { d.weights with ht := d.properHeight }

def boundedSum : d.boundedWeights.SumLaw where
  join i := i.1 + i.2
  χ := d.sumLaw.χ
  ht i := d.proper_subadd i.1 i.2

end
end CharTwo.AffineGroup.Flag.Data
