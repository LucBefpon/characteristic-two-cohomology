import RealizationSystem
import CharTwo.VertexCentralCharacter
import CharTwo.SymbolCascadeLongest

/-! # A finite family of dominant generators for the whole torus -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem dominantPair [Infinite K] (hs : d.Signed) (x : F.P) :
    ∃ a, d.Dominant a ∧ d.Dominant (a+x) := by
  let z : F.P := ∑ b ∈ d.roots, b
  let n := ∑ b ∈ d.roots, |Lattice.pair x (d.coroot b)|
  have he (b : F.P) (h : b ∈ d.roots) : |Lattice.pair x (d.coroot b)| ≤
      Lattice.pair (n • z) (d.coroot b) := by
    have hl : |Lattice.pair x (d.coroot b)| ≤ n :=
      Finset.single_le_sum (f := fun c => |Lattice.pair x (d.coroot c)|) (fun _ _ => abs_nonneg _) h
    have h₁ : 1 ≤ Lattice.pair z (d.coroot b) := by
      unfold z
      rw [sum_pair]
      have := hs.strictly_dominant h
      omega
    rw [smul_pair]
    exact hl.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hl) h₁)
  refine ⟨n • z,fun b h => (abs_nonneg _).trans (he b h),fun b h => ?_⟩
  rw [add_pair,add_comm]
  exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans (he b h))

theorem fullOperators [Infinite K] (L : Type) [Field L] [CharZero L]
    (hs : d.RootSupport) (hd : d.NoDouble) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module L M) (_ : Module.Finite L M),
      Nonempty (Operators d L M) := by
  choose a h using fun i : Fin F.rank => dominantPair hs.signed (unitVector i)
  let μ (z : Fin F.rank × Bool) := if z.2 then a z.1 + unitVector z.1 else a z.1
  have hm (k) : d.Dominant (μ k) := by
    unfold μ
    split
    · exact (h _).2
    exact (h _).1
  have hu (i : Fin F.rank) : ∃ k l, μ l = μ k + unitVector i :=
    ⟨(i,false),(i,true),rfl⟩
  exact ⟨cyclic d μ L,inferInstance,inferInstance,cyclicFinite L hs hd hm,
    operator_system d L μ hs hd hm hu⟩

#print axioms fullOperators
end PhaseTwo.Manuscript.Forms.Construction
