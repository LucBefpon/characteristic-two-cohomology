import PhaseTwo.SpanFrame

/-! # The resolution of the symmetric coefficient by its long-root lines -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {B : Block d W} {D : LongData B} (M : LongFrame D)

theorem LongFrame.proj_eq (v : G.lie) :
    M.proj v = ∑ i : B.nodes, (d.weightProj i.val v + d.weightProj (-i.val) v) := by
  rw [LongFrame.proj]
  exact Finset.sum_congr rfl fun i _ => by rw [(M.axis i).pos_proj,(M.axis i).neg_proj]; rfl

theorem LongFrame.pick (ha : B.long a) (v : G.lie) :
    d.weightProj a (M.proj v) = d.weightProj a v := by
  rw [M.proj_eq,map_sum]
  have h : ∀ i j : B.nodes, i.val ≠ -j.val :=
    fun i j he => B.sign.asymmetric (B.node_iff.mp j.property).1
      (he ▸ (B.node_iff.mp i.property).1)
  rcases (d.mem_signedRoots _).mp (B.signed ha.1) with hr|hr
  · let i : B.nodes := ⟨a,B.node_iff.mpr ⟨hr,ha⟩⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_add,
      d.weightProj_same (d.weightProj_weight i.val v),
      d.weightProj_other (h i i) (d.weightProj_weight _ _),add_zero]
    intro j _ hj
    have hn : i.val ≠ j.val := fun hh => hj (Subtype.ext hh.symm)
    rw [map_add,d.weightProj_other hn (d.weightProj_weight _ _),
      d.weightProj_other (h i j) (d.weightProj_weight _ _),add_zero]
  let i : B.nodes := ⟨-a,B.node_iff.mpr ⟨hr,B.long_neg ha⟩⟩
  have he : -i.val = a := neg_neg _
  have hn (j : B.nodes) : a ≠ j.val := by rw [← he]; exact (h j i).symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_add,
    d.weightProj_other (hn i) (d.weightProj_weight _ _),zero_add,he,
    d.weightProj_same (d.weightProj_weight _ _)]
  intro j _ hj
  have h' : a ≠ -j.val := by
    rw [← he]
    exact neg_injective.ne (fun hh => hj (Subtype.ext hh.symm))
  rw [map_add,d.weightProj_other (hn j) (d.weightProj_weight _ _),
    d.weightProj_other h' (d.weightProj_weight _ _),add_zero]

theorem LongFrame.proj_mem {V : Submodule K G.lie} (h : Stable G V) {v : G.lie} (hv : v ∈ V) :
    M.proj v ∈ V := by
  rw [M.proj_eq]
  have hu (a) : d.weightProj a v ∈ V :=
    d.adSplit.proj_mem (S := V) (fun g _ _ hk => h g hk) hv _
  exact V.sum_mem fun _ _ => V.add_mem (hu _) (hu _)

theorem LongData.annihilate (D : LongData B) (hf : B.flat) (g : G.Point K) {v : G.lie}
    (hv : v ∈ involutionTangent G) (ht : v ∈ B.total)
    (hz : ∀ a, B.long a → d.weightProj a v = 0) : D.L g v = 0 := by
  rw [← d.adSplit.sum_proj v,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  have hm := d.adSplit.proj_mem (S := B.total) (fun t _ _ hu => B.total_stable t hu) ht a
  have hw := d.weightProj_weight a v
  by_cases ha : a = 0
  · subst a
    let := B.red.domain
    obtain ⟨rank,_⟩ := root_structure K G B.red F d
    exact D.torus hf (d.adSplit.proj_mem (S := involutionTangent G)
      (fun t _ _ hu => involution_stable _ t hu) hv _) (rank.central _ hw) hm g
  change D.L g (d.weightProj a v) = 0
  by_cases he : d.weightProj a v = 0
  · rw [he,map_zero]
  have hi := B.total_support hm hw he ha
  exact D.kills g ((show Active F W a from by_contra fun hn => he (hz a ⟨hi,hn⟩)).mem B.red d ha hw)

theorem LongFrame.resolve (hf : B.flat) (g i : G.Point K) :
    D.L g (D.U i) = ∑ b : B.nodes, (D.L (M.j b) (D.U i) * D.L g (D.U (M.i b)) +
      D.L (M.i b) (D.U i) * D.L g (D.U (M.j b))) := by
  have h := D.annihilate hf g ((involutionTangent G).sub_mem (D.null i)
    (M.proj_mem (involution_stable _) (D.null i)))
    (B.total.sub_mem (D.U_mem i) (M.proj_mem B.total_stable (D.U_mem i)))
    (fun a ha => by rw [map_sub,M.pick ha,sub_self])
  rw [map_sub,sub_eq_zero] at h
  simpa only [LongFrame.proj,map_sum,map_add,map_smul,smul_eq_mul] using h

end
end PhaseTwo.Span
