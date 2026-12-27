import PhaseTwo.RepDescent

/-!
# A dominant cocharacter fixed by the involution

Add twice the sum of fundamental coweights to its transform. The simple
descent condition makes the resulting cocharacter dominant. Every root
perpendicular to it is negated by the normalizer action. These are exactly
the roots of the Levi required for the representative.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem root_induction (hp : d.PositiveHeights) (P : F.P → Prop)
    (h₀ : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ a ∈ simpleRoots d.roots, P a)
    (a : F.P) (ha : a ∈ d.roots) : P a := by
  have h : a ∈ AddSubmonoid.closure (d.roots : Set F.P) := AddSubmonoid.subset_closure ha
  rw [hp.simple_closure (Finset.Subset.refl _)] at h
  clear ha
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => exact hs x hx
  | zero => exact h₀
  | add x y _ _ h₁ h₂ => exact hadd x y h₁ h₂

def DominantCochar (d : F.Data) (μ : F.Y) : Prop :=
  ∀ a ∈ d.roots, 0 ≤ Lattice.pair a μ

def Preserves (w : F.P ≃ₗ[ℤ] F.P) (μ : F.Y) : Prop :=
  ∀ i, Lattice.pair (w i) μ = Lattice.pair i μ

def OppositeOn (d : F.Data) (μ : F.Y) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  ∀ a ∈ d.signedRoots, Lattice.pair a μ = 0 → w a = -a

def face (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : F.Y :=
  d.twiceRho + Lattice.dualMap w.toLinearMap d.twiceRho

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem face_apply (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) (i : F.P) :
    Lattice.pair i (face d w) = d.height i + d.height (w i) := by
  rw [face,pair_add,dual_pair]
  rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem face_fixed (d : F.Data) {w : F.P ≃ₗ[ℤ] F.P} (hi : w.symm = w) :
    Preserves w (face d w) := by
  intro i
  have he : w (w i) = i := by
    have h := w.symm_apply_apply i
    rwa [hi] at h
  rw [face_apply,face_apply,he,add_comm]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem face_roots (hs : d.RootSupport) {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap)
    (hd : ∀ a ∈ simpleRoots d.roots, -w a ∈ d.roots → w a = -a) :
    DominantCochar d (face d w) ∧ OppositeOn d (face d w) w := by
  let μ := face d w
  have h (a) (ha : a ∈ d.roots) : 0 ≤ Lattice.pair a μ ∧
      (Lattice.pair a μ = 0 → w a = -a) := by
    apply root_induction hs.positive
      (fun i => 0 ≤ Lattice.pair i μ ∧ (Lattice.pair i μ = 0 → w i = -i)) _ _ _ a ha
    · simp only [zero_pair,le_refl,map_zero,neg_zero,implies_true,and_self]
    · intro b c hb hc
      rw [add_pair]
      refine ⟨add_nonneg hb.1 hc.1,fun he => ?_⟩
      have hb' := hb.1
      have hc' := hc.1
      rw [map_add,hb.2 (by omega),hc.2 (by omega),neg_add]
    intro b hb
    have hr := (mem_simpleRoots.mp hb).1
    unfold μ
    rw [face_apply]
    rcases moved_root hs hr hn with h|h
    · have hp := hs.positive _ hr
      have hq := hs.positive _ h
      exact ⟨by omega,by omega⟩
    have he := hd _ hb h
    rw [he,height,height,neg_pair,add_neg_cancel]
    exact ⟨le_rfl,fun _ => rfl⟩
  refine ⟨fun a ha => (h a ha).1,fun a ha he => ?_⟩
  rcases (d.mem_signedRoots _).mp ha with hp|hp
  · exact (h _ hp).2 he
  have h' := (h _ hp).2 (by rw [neg_pair,he,neg_zero])
  rw [map_neg] at h'
  exact neg_injective h'

theorem standard_position (red : G.Reductive) (d : F.Data) (y : G.Point K) (hy : y⁻¹ = y) :
    ∃ n : G.Point K, IsConj y n ∧ ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap ∧
      ∃ μ : F.Y, DominantCochar d μ ∧ Preserves w μ ∧ OppositeOn d μ w := by
  obtain ⟨n,hc,w,hn,hd⟩ := maximal_normalizer red d y hy
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨hp,ho⟩ := face_roots rank.support hn hd
  exact ⟨n,hc,w,hn,_,hp,face_fixed d (action_involutive hn (conjugate_inv hy hc)),ho⟩

end PhaseTwo.Rep
