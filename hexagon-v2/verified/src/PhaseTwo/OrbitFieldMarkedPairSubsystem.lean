import PhaseTwo.OrbitFieldMarkedPairIndependent

/-! The roots reversed by the longest element form a root subsystem. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData CharTwo.Extension.FixedVector
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {S : Finset F.P} {a b c : F.P}

omit [Infinite K] in
theorem reversed (h : d.RootSupport) : d.Subsystem (posNegatedRoots d) := by
  have he {x : F.P} (hx : x ∈ posNegatedRoots d) : x ∈ d.Γ :=
    (d.mem_Γ x).mpr (by rw [(mem_posNegatedRoots.mp hx).2,neg_neg])
  have hs : spanRoots (posNegatedRoots d) ≤ d.Γ :=
    Submodule.span_le.mpr (fun _ hx => he hx)
  have hm {x : F.P} (hx : x ∈ d.Γ) (hr : x ∈ d.roots ∨ -x ∈ d.roots) :
      x ∈ posNegatedRoots d ∨ -x ∈ posNegatedRoots d := by
    have hw : d.w₀ x = -x := by
      have e := congrArg Neg.neg ((d.mem_Γ x).mp hx)
      rw [neg_neg] at e
      exact e.symm
    exact hr.imp (fun h => mem_posNegatedRoots.mpr ⟨h,hw⟩)
      (fun h => mem_posNegatedRoots.mpr ⟨h,by rw [map_neg,hw]⟩)
  refine ⟨fun _ ha => (mem_posNegatedRoots.mp ha).1,?_,?_⟩
  · intro a ha b hb
    exact hm (d.Γ.sub_mem (he hb) (d.Γ.smul_mem _ (he ha)))
      (h.signed a (mem_posNegatedRoots.mp ha).1 b (mem_posNegatedRoots.mp hb).1)
  · intro c hc hn v hv hw
    exact hm (hs hc) (h _ hn _ hv hw)

/-- Simple reflection preserves positivity away from the reflecting root
within the subsystem. The argument is the descent of RootSupport.simple_reflects. -/
theorem simple_reflects (s : d.Subsystem S) (h : d.RootSupport) (hd : d.NoDouble)
    (ha : a ∈ simpleRoots S) (hb : b ∈ S) (hne : a ≠ b) :
    d.rootReflection a b ∈ S := by
  have h₁ := (mem_simpleRoots.mp ha).1
  have hp := h.positive a (s.sub h₁)
  have aux (n : ℕ) (b : F.P) (hb : b ∈ S) (hne : a ≠ b) (hn : d.height b ≤ n) :
      d.rootReflection a b ∈ S := by
    induction n generalizing b with
    | zero => have := h.positive b (s.sub hb); omega
    | succ n ih =>
      by_contra hh
      have hm := (s.signed a h₁ b hb).resolve_left hh
      have hdif := s.simple_difference ha hb hne
        (h.signed.reflected_positive (s.sub h₁) (s.sub hb) (s.sub hm))
      have e : a ≠ b-a := by
        intro he
        exact hd a (s.sub h₁) (by rw [← sub_eq_iff_eq_add.mp he.symm]; exact s.sub hb)
      have hi : d.height (b-a) ≤ n := by
        rw [height,sub_pair]
        unfold height at *
        omega
      have hx := ih _ hdif e hi
      rw [map_sub,d.reflection_neg a (s.sub h₁),sub_neg_eq_add] at hx
      exact (mem_simpleRoots.mp ha).2 _ hm _ hx (neg_add_cancel_left _ _)
  exact aux (d.height b).toNat b hb hne (by omega)

end
end PhaseTwo.OrbitFieldMarkedPair
