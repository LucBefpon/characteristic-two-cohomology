import PhaseTwo.SpanDouble

/-! # The two Weyl orbits in a component with a missing root -/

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


variable {c z : F.P}

def Moved (d : F.Data) (a b : F.P) : Prop :=
  ∃ w ∈ d.reflections, w a = b

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Moved.trans (h : Moved d a b) (k : Moved d b c) : Moved d a c := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := k
  exact ⟨u * v,d.reflections.mul_mem hu hv,rfl⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Moved.refl (d : F.Data) (a : F.P) : Moved d a a := ⟨1,d.reflections.one_mem,rfl⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem moved_reflect (ha : a ∈ d.roots) (b : F.P) : Moved d b (d.rootReflection a b) :=
  ⟨_,d.reflection_mem a ha,rfl⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem moved_neg (ha : a ∈ d.roots) : Moved d a (-a) :=
  ⟨_,d.reflection_mem a ha,d.reflection_neg a ha⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Moved.symm (h : Moved d a b) : Moved d b a := by
  obtain ⟨w,hw,rfl⟩ := h
  induction hw using Submonoid.closure_induction generalizing a with
  | mem s hs =>
    obtain ⟨b,hb,rfl⟩ := hs
    exact ⟨_,d.reflection_mem b hb,show (d.rootReflection b * d.rootReflection b) a = a
      by rw [d.reflection_involution b hb]; rfl⟩
  | one => exact Moved.refl d a
  | mul u v _ _ hu hv => exact (hu (a := v a)).trans (hv (a := a))

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Moved.active (h : Moved d a b) (hs : Stable G W) : Active F W a ↔ Active F W b := by
  have push {i j : F.P} (hm : Moved d i j) (hi : Active F W i) : Active F W j := by
    obtain ⟨w,hw,rfl⟩ := hm
    obtain ⟨g,hg⟩ := d.reflections_normalize hw
    exact hi.move hs hg
  exact ⟨push h,push h.symm⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Moved.metric (h : Moved d a b) : d.metric a a = d.metric b b := by
  obtain ⟨w,hw,rfl⟩ := h
  exact (weyl_norm hw a).symm

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem linked_touch (hs : d.Signed) (h : d.Linked d.roots a b) :
    ∃ y ∈ d.roots, Moved d a y ∧ Lattice.pair y (d.coroot b) ≠ 0 := by
  induction h with
  | refl ha => exact ⟨a,ha,Moved.refl d a,by rw [(d.reflection a ha).1]; decide⟩
  | @step b c prev hc edge ih =>
    obtain ⟨y,hy,hw,hp⟩ := ih
    by_cases he : Lattice.pair y (d.coroot c) = 0
    · have hn : Lattice.pair (d.rootReflection b y) (d.coroot c) ≠ 0 := by
        rw [Data.reflection_apply,sub_pair,smul_pair,he,zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero hp edge)
      have hm := hw.trans (moved_reflect prev.right y)
      rcases hs _ prev.right _ hy with hr|hr
      · exact ⟨_,hr,hm,hn⟩
      have hn' := moved_neg hr
      rw [neg_neg] at hn'
      exact ⟨_,hr,hm.trans hn'.symm,by rw [neg_pair]; exact neg_ne_zero.mpr hn⟩
    exact ⟨_,hy,hw,he⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem linked_move (hs : d.Signed) (hd : d.NoDouble) (h : d.Linked d.roots a b)
    (he : d.metric a a = d.metric b b) : Moved d a b := by
  obtain ⟨y,hy,hw,hp⟩ := linked_touch hs h
  apply hw.trans
  by_cases h₀ : y = b
  · rw [h₀]; exact Moved.refl d b
  have hb := h.right
  have hn : y ≠ -b := fun e => hs.asymmetric hb (e ▸ hy)
  have k := pair_mul_pair_bounds hs hd ((d.mem_signedRoots _).mpr (.inl hy))
    ((d.mem_signedRoots _).mpr (.inl hb)) h₀ hn
  rw [signedCoroot_of_mem_roots d hy,signedCoroot_of_mem_roots d hb] at k
  have hq : Lattice.pair b (d.coroot y) = Lattice.pair y (d.coroot b) := by
    apply mul_right_cancel₀ (d.metric_pos ((d.positive _).mp hb).1).ne'
    rw [d.metric_pair hb,d.metric_symm y b,← he,hw.metric,d.metric_pair hy]
  rw [hq] at k
  have hk : Lattice.pair y (d.coroot b) = 1 ∨ Lattice.pair y (d.coroot b) = -1 := by
    by_contra! h'
    rcases (by omega : Lattice.pair y (d.coroot b) ≤ -2 ∨ 2 ≤ Lattice.pair y (d.coroot b))
      with h₂|h₂ <;> nlinarith
  have hm := (moved_reflect hb y).trans (moved_reflect hy (d.rootReflection b y))
  rw [Data.reflection_apply,Data.reflection_apply,sub_pair,smul_pair,(d.reflection _ hy).1,hq] at hm
  rcases hk with hk|hk
  · rw [hk,one_smul,show (2 : ℤ)-1*1 = 1 by decide,one_smul,sub_right_comm,sub_self,
      zero_sub] at hm
    exact hm.trans (moved_neg hb).symm
  rw [hk,neg_smul,one_smul,show (2 : ℤ)-(-1)*(-1) = 1 by decide,one_smul,sub_neg_eq_add,
    add_sub_cancel_left] at hm
  exact hm

end
end PhaseTwo.Span
