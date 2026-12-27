import PhaseTwo.SlicePair

/-!
# A highest root of the moving Levi that is dominant in the ambient system

Maximize the ambient height over the positive negated roots. For a
positive test root b exchanged with -c, either b+c is itself a negated
root or the reflections in b and c commute. In the latter case their
product would raise the candidate if it had negative pairing with b.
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

structure First (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) (a : F.P) : Prop where
  root : a ∈ d.roots
  neg : w a = -a
  maximal : ∀ b ∈ d.roots, w b = -b → d.height b ≤ d.height a

omit [Infinite K] in
theorem first_of_negated (hb : b ∈ d.roots) (he : w b = -b) :
    ∃ a, First d w a := by
  let S := d.roots.filter (fun t => w t = -t)
  obtain ⟨a,ha,h⟩ := Finset.exists_max_image S d.height ⟨b,Finset.mem_filter.mpr ⟨hb,he⟩⟩
  obtain ⟨hr,hn⟩ := Finset.mem_filter.mp ha
  exact ⟨a,hr,hn,fun t ht ht' => h t (Finset.mem_filter.mpr ⟨ht,ht'⟩)⟩

theorem First.no_raise (z : First d w a) (hs : d.RootSupport)
    (hb : b ∈ d.signedRoots) (he : w b = -b) (h : d.height a < d.height b) : False :=
  h.not_ge (z.maximal b (hs.positive_iff.mpr ⟨hb,(hs.positive a z.root).trans h⟩) he)

theorem height_reflect (hs : d.RootSupport) (hb : b ∈ d.roots)
    (hp : Lattice.pair a (d.coroot b) < 0) : d.height a < d.height (d.rootReflection b a) := by
  rw [d.reflection_apply,height,height,sub_pair,smul_pair]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hp (hs.positive _ hb)))

theorem First.nonneg (z : First d w a) (hs : d.RootSupport)
    (hb : b ∈ d.roots) (he : w b = -b) : 0 ≤ Lattice.pair a (d.coroot b) := by
  by_contra! h
  apply z.no_raise hs (reflected_signed hs hb z.root) _ (height_reflect hs hb h)
  rw [d.reflection_apply,map_sub,z.neg,map_smul,he,smul_neg,neg_sub_neg,neg_sub]

theorem First.exchange (z : First d w a) (hs : d.RootSupport) (hw : WeylInvolution d w)
    (hb : b ∈ d.roots) (hc : c ∈ d.roots) (he : w b = -c)
    (hbc : Lattice.pair b (d.coroot c) = 0) : 0 ≤ Lattice.pair a (d.coroot b) := by
  by_contra! h
  have hcb : w c = -b := by
    have h' := hw.involutive b
    rw [he,map_neg] at h'
    exact neg_eq_iff_eq_neg.mp h'
  have hp : Lattice.pair a (d.coroot c) = Lattice.pair a (d.coroot b) := by
    have h' := hw.pair_coroot hs.signed (positive_signed hb) a
    rw [z.neg,he,signedCoroot_neg hs.signed (positive_signed hc),
      signedCoroot_of_mem_roots d hb,signedCoroot_of_mem_roots d hc,
      neg_pair,pair_neg,neg_neg] at h'
    exact h'
  have hq : Lattice.pair (d.rootReflection b a) (d.coroot c) = Lattice.pair a (d.coroot b) := by
    rw [d.reflection_apply,sub_pair,smul_pair,hbc,mul_zero,sub_zero,hp]
  have h₁ := height_reflect hs hb h
  have h₂ := height_reflect hs hc (hq.trans_lt h)
  have hr := hs.positive_iff.mpr ⟨reflected_signed hs hb z.root,(hs.positive _ z.root).trans h₁⟩
  apply z.no_raise hs (reflected_signed hs hc hr) _ (h₁.trans h₂)
  rw [d.reflection_apply,hq,d.reflection_apply,map_sub,map_sub,map_smul,map_smul,
    z.neg,he,hcb,smul_neg,smul_neg]
  abel

theorem First.dominant (z : First d w a) (hs : d.RootSupport) (hw : WeylInvolution d w)
    (ho : Omega d w = ∅) (hsg : ∀ t ∈ d.roots, w t = t ∨ -w t ∈ d.roots) :
    d.Dominant a := by
  intro b hb
  have hmetric := hw.metric_eq a b
  rw [z.neg,d.metric_neg] at hmetric
  have hpos := d.metric_pos ((d.positive _).mp hb).1
  have hp := d.metric_pair hb a
  rcases hsg b hb with he|hc
  · rw [he] at hmetric
    exact nonneg_of_mul_nonneg_left (by rw [hp]; omega) hpos
  let c := -w b
  have he : w b = -c := (neg_neg _).symm
  by_cases hne : b = c
  · exact z.nonneg hs hb (he.trans (congrArg Neg.neg hne.symm))
  by_cases hno : b+c ∈ d.signedRoots
  · have hc' : w c = -b := by rw [show c = _ from rfl,map_neg,hw.involutive b]
    have hr : b+c ∈ d.roots := hs.positive_iff.mpr ⟨hno,by
      rw [height,add_pair]; exact add_pos (hs.positive _ hb) (hs.positive _ hc)⟩
    have h₀ := z.nonneg hs hr (by rw [map_add,he,hc',neg_add,add_comm])
    have h₁ := mul_nonneg h₀ (d.metric_nonneg (b+c))
    rw [d.metric_pair hr,metric_add_right,show c = -w b from rfl,metric_neg_right] at h₁
    exact nonneg_of_mul_nonneg_left (by rw [hp]; omega) hpos
  exact z.exchange hs hw hb hc he (exchanged_orthogonal hs hw ho hb hc he hne hno)

theorem dominant_signs (g : d.DominantRoot a) :
    ∀ b ∈ d.roots, reflEquiv d a g.root b = b ∨ -reflEquiv d a g.root b ∈ d.roots := by
  intro b hb
  obtain he|he := (g.nonneg hb).eq_or_lt
  · exact .inl (by rw [refl_apply,← he,zero_smul,sub_zero])
  exact .inr (g.reflect_positive hb he)

end
end PhaseTwo.Slice
