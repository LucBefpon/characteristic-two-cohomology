import PhaseTwo.ManuscriptOrbitTraceRoots

/-!
# Excluding the doubled end of a Cartan chain

A row containing a double edge has all entries even. Its simple root
and its opposite then have the same reduction, hence are equal. Its
unique neighbor must also be fixed by opposition, which is impossible
at defect zero.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Trace

open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open CharTwo.ExtensionA204.IntegrationDischarge
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [Algebra.FiniteType K A] [CharP K 2]

theorem even_node (hs : d.RootSupport) (hd : d.NoDouble) (e : d.Expansion)
    (hw : d.InvolutiveLongest) (hf : d.f = 0) (i : Node d)
    (h : ∀ j, (2 : ℤ) ∣ cartan d i j) : opp (hs.opposes e) hw i = i := by
  have hpair (b : F.P) (hb : b ∈ d.cascade) : (2 : ℤ) ∣ Lattice.pair i.val (d.coroot b) := by
    obtain ⟨_,v,_,hv,_⟩ := root_coords hs hd (d.recursion.subset hb)
    rw [← hv,pair_coSum]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _
  have hzero : OrbitLattice.reduce (i.val - d.w₀ i.val) = 0 := by
    rw [e]
    funext k
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
    rw [Finset.sum_apply]
    refine Finset.dvd_sum fun b hb => ?_
    rw [Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_of_dvd_left (hpair b hb) _
  apply (binary_roots hs hd e hw hf).injective
  funext k
  have hk := congrFun hzero k
  change ((i.val k - d.w₀ i.val k : ℤ) : ZMod 2) = 0 at hk
  change ((-d.w₀ i.val k : ℤ) : ZMod 2) = (i.val k : ZMod 2)
  rw [Int.cast_sub,sub_eq_zero] at hk
  rw [Int.cast_neg,hk]
  exact (show ∀ x : ZMod 2, -x = x by decide) _

theorem single_edges (hs : d.RootSupport) (hd : d.NoDouble) (e : d.Expansion)
    (w : d.Representative) (hf : d.f = 0) (hrow : RowBound d)
    (hn : DefectZeroRootType d) (i j : Node d) : off d i j ≠ 2 := by
  intro hij
  have hne : i ≠ j := by rintro rfl; rw [off_diag] at hij; omega
  have hzero (k : Node d) (hk : k ≠ j) : off d i k = 0 := by
    have h₁ := Finset.sum_erase_add Finset.univ (off d i) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f := off d i) (fun a _ => off_nonneg hs i a)
      (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
    have := hrow i
    have := off_nonneg hs i k
    omega
  let o := hs.opposes e
  let p := opp o w.involutive
  have hi : p i = i := by
    apply even_node hs hd e w.involutive hf
    intro k
    rw [off_entry]
    by_cases h : k = j
    · subst k
      rw [ite_eq_right hne,hij]
      decide
    rw [hzero k h,sub_zero]
    split <;> decide
  have hpres : cartan d (p i) (p j) = cartan d i j := o.pair w i.val j.val (node_root j)
  have hj : p j = j := by
    by_contra h
    rw [hi,off_entry,off_entry,hzero _ h,hij,ite_eq_right hne] at hpres
    split at hpres <;> omega
  have hz : cartan d i j = 0 :=
    hn.no_adjacent_fixed i.val i.property j.val j.property
      (fun h => hne (Subtype.ext h)) (congrArg Subtype.val hi) (congrArg Subtype.val hj)
  rw [off_entry,ite_eq_right hne,hij] at hz
  omega

omit [IsAlgClosed K] in
theorem single_chain (hs : ∀ i j : Node d, off d i j ≠ 2) {l : List (Node d)}
    (hc : CartanChain d 1 l ∨ CartanChain d 2 l) : CartanChain d 1 l := by
  rcases hc with h|h
  · exact h
  induction h with
  | one i => exact .one i
  | two _ h => exact (hs _ _ h).elim
  | cons h f g _ ih => exact .cons h f g ih

end PhaseTwo.ManuscriptOrbit.Trace
