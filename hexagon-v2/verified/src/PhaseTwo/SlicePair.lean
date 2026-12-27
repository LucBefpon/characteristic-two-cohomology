import PhaseTwo.IntervalSupport

/-!
# Exchanged positive roots at an open label

Write c = -w b. Unless b+c is itself a root, b and c must be
orthogonal. At angle 60 degrees the difference produces an obstruction.
This gives a short route to a dominant root in the moving Levi.
-/
namespace PhaseTwo.Slice
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {a b c : F.P} {n y : G.Point K}

variable [Infinite K]

theorem reflected_signed (hs : d.RootSupport) (ha : a ∈ d.roots) (hb : b ∈ d.roots) :
    d.rootReflection a b ∈ d.signedRoots :=
  (WeylInvolution.of_rootReflection hs.signed ha).signed_mem
    ((d.mem_signedRoots _).mpr (.inl hb))

theorem equal_lengths (hs : d.RootSupport) (hb : b ∈ d.roots) (hc : c ∈ d.roots)
    (hne : b ≠ c) (he : d.metric b b = d.metric c c) :
    -1 ≤ Lattice.pair b (d.coroot c) ∧ Lattice.pair b (d.coroot c) ≤ 1 := by
  have hl := d.metric_pos (sub_ne_zero.mpr hne)
  have hr := d.metric_pos (a := b+c) (fun h0 => hs.signed.asymmetric hb (by
    rwa [← eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h0)]))
  rw [d.metric_sub,metric_sub_right,metric_sub_right,d.metric_symm c b,he] at hl
  rw [d.index_metric_add,metric_add_right,metric_add_right,d.metric_symm c b,he] at hr
  have hm := d.metric_pair hc b
  have hpos := d.metric_pos ((d.positive _).mp hc).1
  constructor
  · by_contra! h
    have := mul_le_mul_of_nonneg_right (show Lattice.pair b (d.coroot c) ≤ -2 by omega) hpos.le
    omega
  by_contra! h
  have := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair b (d.coroot c) by omega) hpos.le
  omega

theorem exchanged_orthogonal (hs : d.RootSupport) (hw : WeylInvolution d w)
    (ho : Omega d w = ∅) (hb : b ∈ d.roots) (hc : c ∈ d.roots) (hbc : w b = -c)
    (hne : b ≠ c) (hno : b+c ∉ d.signedRoots) :
    Lattice.pair b (d.coroot c) = 0 := by
  have he := (hw.metric_eq b b).symm
  rw [hbc,d.metric_neg,metric_neg_right,neg_neg] at he
  obtain ⟨hl,hu⟩ := equal_lengths hs hb hc hne he
  have hroot := reflected_signed hs hc hb
  rw [d.reflection_apply] at hroot
  by_contra h
  rcases (show Lattice.pair b (d.coroot c) = -1 ∨ Lattice.pair b (d.coroot c) = 1 by omega)
    with hm|hm
  · rw [hm,neg_smul,one_smul,sub_neg_eq_add] at hroot
    exact hno hroot
  rw [hm,one_smul] at hroot
  have he' : d.metric (b-c) (b-c) = d.metric b b := by
    have hp := d.metric_pair hc b
    rw [hm,one_mul] at hp
    rw [d.metric_sub,metric_sub_right,metric_sub_right,d.metric_symm c b]
    omega
  have hz : b-c ∈ Omega d w := by
    apply (mem_Omega _).mpr
    have hwc : w c = -b := by
      have h' := hw.involutive b
      rw [hbc,map_neg] at h'
      exact neg_eq_iff_eq_neg.mp h'
    refine ⟨Finset.mem_filter.mpr ⟨hroot,by rw [map_sub,hbc,hwc,neg_sub_neg]⟩,b,
      (d.mem_signedRoots _).mpr (.inl hb),by rw [hbc,sub_eq_add_neg],he'.symm,?_⟩
    rwa [hbc,sub_neg_eq_add]
  rw [ho] at hz
  exact Finset.notMem_empty _ hz

end
end PhaseTwo.Slice
