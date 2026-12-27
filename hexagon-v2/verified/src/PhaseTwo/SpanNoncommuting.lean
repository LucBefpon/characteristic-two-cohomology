import PhaseTwo.SpanBracket

/-! # Excluding the long root directions when short roots interact -/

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


variable {B : Block d W} {D : LineData B} {H : Subgroup (G.Point K)} {n : G.Point K}

theorem Block.touching (ha : B.long a) : ∃ b, B.short b ∧ d.metric b a ≠ 0 := by
  obtain ⟨u,hu,h⟩ := B.witness
  have hu' : B.short u := ⟨.inl hu,h⟩
  obtain ⟨c,hc,he⟩ := B.touches_long hu'
  obtain ⟨w,hw,rfl⟩ := B.long_move hc ha
  exact ⟨_,B.short_weyl hw hu',by rw [weyl_metric hw,d.metric_symm]; exact he⟩

theorem Block.adjacent (ha : B.long a) :
    ∃ b, B.short b ∧ B.short (b+a) ∧ Lattice.pair b (signedCoroot d a) = -1 := by
  obtain ⟨u,hu,h⟩ := B.touching ha
  obtain ⟨b,hb,hp⟩ : ∃ b, B.short b ∧ Lattice.pair b (signedCoroot d a) = -1 := by
    rcases B.signed_touch hu ha h with he|he
    · exact ⟨_,B.short_neg hu,by rw [neg_pair,he]⟩
    exact ⟨_,hu,he⟩
  have k := B.reflect_short (B.signed ha.1) hb
  rw [signedReflection_apply,hp,neg_smul,one_smul,sub_neg_eq_add] at k
  exact ⟨_,hb,k,hp⟩

theorem Samples.no_long (S : Samples D H n) (h : S.vanishes)
    (ha : B.long a) (hr : a ∈ d.roots) : ¬ Active F (groupTangent n) a := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  let r := (rank.rootGroups hd).root a hr
  intro hactive
  have hv := hactive.mem B.red d ((d.positive _).mp hr).1 r.plus.vector_weight
  obtain ⟨b,hb,hc,he⟩ := B.adjacent ha
  obtain ⟨i,hi,hn⟩ := D.input hb
  obtain ⟨j,hj⟩ := D.output hc
  have h' := h _ hv i j (by
    funext y
    rw [S.matrix_eq,D.off ha hi hj (S.mem_core y),zero_add,Pi.mul_apply])
  rw [matrix_root,G.model.ad_symm] at h'
  rw [signedCoroot_of_mem_roots d hr] at he
  exact hj.ne (hi.ad r.plus.vector_weight)
    (B.plus_bracket ha.1 hb hr he r hi hn) h'

variable {red : G.Reductive} (P : Packet red d x) (C : Block d (orbitSpan x.val))

include P in
theorem Packet.nonsparse (hn : ¬ C.flat) (h : ¬ C.sparse) :
    ¬ Active F (groupTangent (expPoint red x).val) C.z := by
  obtain ⟨D⟩ := line_data C
  obtain ⟨S⟩ := samples P D hn C.away le_rfl
  exact S.no_long (S.detect_vanishes (D.detect h)) C.z_long C.mixed.root

end
end PhaseTwo.Span
