import PhaseTwo.ManuscriptLateSupport

/-! # Theorem 12.6, normalizing the integral length factors

Choose positive integral inverse squared root lengths, with a common
scale, then divide out their common powers of two. This produces a
nonzero symmetrizer in the field without choosing a root-system type.
-/

namespace PhaseTwo.ManuscriptLate.Metric
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.ManuscriptLate.SymplecticBlocks
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions PhaseTwo.Span
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P}

/-- Every positive root is detected by some simple coroot in characteristic two. -/
def Detected (d : F.Data) : Prop := ∀ a ∈ d.roots, ¬ EvenWeight d a

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Detected.test (h : Detected d) (ha : a ∈ d.roots) :
    ∃ i : Node d, (Lattice.pair a (d.coroot i.val) : K) ≠ 0 := by
  by_contra! hn
  apply h _ ha
  intro i
  have := hn i
  rw [CharP.intCast_eq_zero_iff K 2] at this
  simpa only [even_iff_two_dvd,Nat.cast_ofNat] using this

structure Scale (d : F.Data) where
  c : F.P → K
  balance : ∀ {a b : F.P}, a ∈ d.roots → b ∈ d.roots →
    c a * (Lattice.pair a (d.coroot b) : K) = c b * (Lattice.pair b (d.coroot a) : K)
  reflect : ∀ {a b : F.P}, a ∈ d.roots → c (d.rootReflection a b) = c b
  nonzero : ∃ a ∈ d.roots, c a ≠ 0

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem normalize {R : Finset F.P} (hr : R.Nonempty) (hR : R ⊆ d.roots) :
    ∃ (m : ℤ) (u : F.P → ℤ), 0 < m ∧
      (∀ a ∈ R, d.metric a a * u a = m) ∧ (∃ a ∈ R, ¬ Even (u a)) := by
  let L := fun a : F.P => d.metric a a
  suffices h : ∀ (n : ℕ) (m : ℤ) (u : F.P → ℤ), 0 < m → m ≤ n →
      (∀ a ∈ R, L a * u a = m) →
      ∃ (m : ℤ) (u : F.P → ℤ), 0 < m ∧
        (∀ a ∈ R, L a * u a = m) ∧ (∃ a ∈ R, ¬ Even (u a)) by
    let m := ∏ a ∈ R, L a
    have hm : 0 < m := Finset.prod_pos fun a ha => d.metric_pos ((d.positive _).mp (hR ha)).1
    exact h m.natAbs m (fun a => ∏ b ∈ R.erase a, L b) hm (by omega)
      fun a ha => Finset.mul_prod_erase _ _ ha
  intro n
  induction n with
  | zero => intro m u hm hn; omega
  | succ n ih =>
    intro m u hm hn hu
    by_cases ho : ∃ a ∈ R, ¬ Even (u a)
    · exact ⟨m,u,hm,hu,ho⟩
    push Not at ho
    have he (a : F.P) (ha : a ∈ R) : L a * (u a / 2) * 2 = m := by
      rw [mul_assoc,Int.ediv_mul_cancel (even_iff_two_dvd.mp (ho a ha)),hu a ha]
    obtain ⟨a,ha⟩ := hr
    have := he a ha
    exact ih (m/2) (fun b => u b/2) (by omega) (by omega) fun b hb => by
      have := he b hb
      omega

omit [Algebra.FiniteType K A] in
private theorem subscale (P : F.P → Prop) (hr : ∃ a ∈ d.roots, P a)
    (hreflect : ∀ x ∈ d.roots, ∀ y, P (d.rootReflection x y) ↔ P y)
    (hb : ∀ x ∈ d.roots, ∀ y ∈ d.roots, P x → ¬ P y → Lattice.pair x (d.coroot y) = 0) :
    ∃ s : Scale d, ∀ y, ¬ P y → s.c y = 0 := by
  classical
  let R := d.roots.filter P
  obtain ⟨m,u,hm,hu,a,ha,ho⟩ := normalize
    (show R.Nonempty from Finset.filter_nonempty_iff.mpr hr) (Finset.filter_subset _ d.roots)
  let c := fun b : F.P => if P b then m / d.metric b b else 0
  have hc {b : F.P} (h : b ∈ R) : c b = u b := by
    obtain ⟨hr',hp⟩ := Finset.mem_filter.mp h
    unfold c
    rw [ite_eq_left hp,← hu b h,Int.mul_ediv_cancel_left _ (d.metric_pos ((d.positive _).mp hr').1).ne']
  refine ⟨⟨fun b => (c b : K),?_,?_,a,(Finset.mem_filter.mp ha).1,?_⟩,?_⟩
  · intro x y hx hy
    by_cases hpx : P x
    case neg =>
      by_cases hpy : P y
      · simp only [c,ite_eq_right hpx,hb y hy x hx hpy hpx,Int.cast_zero,zero_mul,mul_zero]
      simp only [c,ite_eq_right hpx,ite_eq_right hpy,Int.cast_zero,zero_mul]
    by_cases hpy : P y
    case neg =>
      simp only [c,ite_eq_right hpy,hb x hx y hy hpx hpy,Int.cast_zero,zero_mul,mul_zero]
    have hx' : x ∈ R := Finset.mem_filter.mpr ⟨hx,hpx⟩
    have hy' : y ∈ R := Finset.mem_filter.mpr ⟨hy,hpy⟩
    have he : u x * Lattice.pair x (d.coroot y) = u y * Lattice.pair y (d.coroot x) := by
      apply mul_left_cancel₀ hm.ne'
      calc
        _ = u x * u y * (Lattice.pair x (d.coroot y) * d.metric y y) := by rw [← hu y hy']; ring
        _ = u x * u y * (Lattice.pair y (d.coroot x) * d.metric x x) := by
          rw [d.metric_pair hy,d.metric_pair hx,d.metric_symm x y]
        _ = _ := by rw [← hu x hx']; ring
    rw [hc hx',hc hy',← Int.cast_mul,← Int.cast_mul,he]
  · intro x y hx
    simp only [c,hreflect x hx,d.metric_invariant hx]
  · rw [hc ha,Ne,CharP.intCast_eq_zero_iff K 2]
    simpa only [even_iff_two_dvd,Nat.cast_ofNat] using ho
  intro y hy
  change (c y : K) = 0
  rw [show c y = 0 from ite_eq_right hy,Int.cast_zero]

omit [Algebra.FiniteType K A] in
theorem scale (hr : d.roots.Nonempty) : Nonempty (Scale d) := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨s,_⟩ := subscale (d := d) (fun _ => True) ⟨x,hx,trivial⟩
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ h => (h trivial).elim)
  exact ⟨s⟩

omit [Algebra.FiniteType K A] in
theorem active_scale (hs : d.RootSupport) (hd : d.NoDouble)
    (hr : ∃ a ∈ d.roots, ¬ Quiet d a) :
    ∃ s : Scale d, ∀ y, Quiet d y → s.c y = 0 := by
  have hp (x : F.P) (hx : x ∈ d.roots) (y : F.P) (hy : y ∈ d.roots)
      (hu : ¬ Quiet d x) (hv : ¬ ¬ Quiet d y) : Lattice.pair x (d.coroot y) = 0 := by
    obtain ⟨ha,_,_⟩ := (split_root hs hd hx).resolve_left (fun h => hu h.1)
    exact ((split_root hs hd hy).resolve_right (fun h => hv (h.1.not_quiet h.2.1))).2 _ ha
  obtain ⟨s,he⟩ := subscale (fun a => ¬ Quiet d a) hr
    (fun _ hx _ => not_congr (quiet_reflect hs hd hx)) hp
  exact ⟨s,fun y h => he y (not_not.mpr h)⟩

end
end PhaseTwo.ManuscriptLate.Metric
