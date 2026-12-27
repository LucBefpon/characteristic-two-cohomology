import PhaseTwo.OrbitFieldMarkedPairSubsystem

/-! Propagation from simple roots by positive reflection steps. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData CharTwo.Extension.FixedVector
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {S : Finset F.P} {a b c : F.P}

theorem positive_simple (s : d.Subsystem S) (hp : d.PositiveHeights) (hc : c ∈ S) :
    ∃ a ∈ simpleRoots S, 0 < Lattice.pair c (d.coroot a) := by
  by_contra! h
  have hn (x : F.P) (hx : x ∈ AddSubmonoid.closure (simpleRoots S : Set F.P)) :
      d.metric x c ≤ 0 := by
    induction hx using AddSubmonoid.closure_induction with
    | mem a ha =>
      have h₁ := s.sub (mem_simpleRoots.mp ha).1
      have hm := d.metric_pair h₁ c
      have ht := mul_nonpos_of_nonpos_of_nonneg (h a ha) (d.metric_nonneg a)
      rw [d.metric_symm a c]
      omega
    | zero => simp [metric]
    | add x y _ _ hx hy => rw [d.index_metric_add]; exact add_nonpos hx hy
  exact (d.metric_pos ((d.positive c).mp (s.sub hc)).1).not_ge
    (hn c (by rw [← hp.simple_closure s.sub]; exact AddSubmonoid.subset_closure hc))

theorem propagate (s : d.Subsystem S) (h : d.RootSupport) (hd : d.NoDouble)
    (Z : ∀ a : F.P, a ∈ S → Prop)
    (hz : ∀ a (ha : a ∈ simpleRoots S), Z a (mem_simpleRoots.mp ha).1)
    (step : ∀ a (ha : a ∈ S) b (hb : b ∈ S) (hc : d.rootReflection a b ∈ S),
      Z a ha → Z b hb → Z (d.rootReflection a b) hc) : ∀ a (ha : a ∈ S), Z a ha := by
  have aux (n : ℕ) (c : F.P) (hc : c ∈ S) (hn : d.height c ≤ n) : Z c hc := by
    induction n generalizing c with
    | zero => have := h.positive c (s.sub hc); omega
    | succ n ih =>
      by_cases hsc : c ∈ simpleRoots S
      · exact hz c hsc
      obtain ⟨a,ha,hp⟩ := positive_simple s h.positive hc
      have ha' := (mem_simpleRoots.mp ha).1
      have hb := simple_reflects s h hd ha hc (by rintro rfl; contradiction)
      have hlow : d.height (d.rootReflection a c) ≤ n := by
        have hpos := mul_pos hp (h.positive a (s.sub ha'))
        unfold height at *
        rw [reflection_apply,sub_pair,smul_pair]
        omega
      have he : d.rootReflection a (d.rootReflection a c) = c :=
        DFunLike.congr_fun (d.reflection_involution a (s.sub ha')) c
      have hh := step a ha' _ hb (he.symm ▸ hc) (hz a ha) (ih _ hb hlow)
      simpa only [he] using hh
  exact fun a ha => aux (d.height a).toNat a ha (by omega)

end
end PhaseTwo.OrbitFieldMarkedPair
