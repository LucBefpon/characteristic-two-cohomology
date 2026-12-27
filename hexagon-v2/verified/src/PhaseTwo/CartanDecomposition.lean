import PhaseTwo.CartanCanonical

/-! # The intrinsic direct sum and its two degrees, independently of the chart -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
namespace Canonical
variable (c : Canonical X J P)

def bidegree (a : Label X J) : ℤ × ℕ := (c.unique a).exists.choose

theorem joint (a : Label X J) : part a ≤ J (c.bidegree a).1 ⊓ P (c.bidegree a).2 :=
  (c.unique a).exists.choose_spec

theorem bidegree_eq (a : Label X J) (k : ℤ × ℕ) :
    c.bidegree a = k ↔ part a ≤ J k.1 ⊓ P k.2 :=
  ⟨fun h => h ▸ c.joint a,fun h => (c.unique a).unique (c.joint a) h⟩

include c

theorem internal : iSupIndep (part (J := J) (X := X)) ∧ (⨆ a : Label X J, part a) = ⊤ :=
  GaloisBlock.internal (fun a : Label X J => a.val) (fun a => a.property.2.1)
    c.orthogonal c.separate c.finite

theorem direct [DecidableEq (Label X J)] :
    DirectSum.IsInternal (part (X := X) (J := J)) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr c.internal

theorem reconstruct (x : R) {t : Finset (Label X J)}
    (h : ∀ a : Label X J, a.val x ≠ 0 → a ∈ t) :
    ∑ a ∈ t, a.val x = x :=
  GaloisBlock.reconstruct (fun a : Label X J => a.val)
    (fun a => a.property.2.1) c.orthogonal c.separate x h

theorem layer (m : ℤ) (q : ℕ) :
    J m ⊓ P q = ⨆ a : Label X J, ⨆ (_ : c.bidegree a = (m,q)), part a := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun a => iSup_le fun h =>
    (c.bidegree_eq a _).mp h)
  have he := c.reconstruct x (t := (c.finite x).toFinset) (fun _ ha =>
    (Set.Finite.mem_toFinset _).mpr ha)
  rw [← he]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hn : a.val x ≠ 0 := (Set.Finite.mem_toFinset _).mp ha
  have hb := (c.bidegree_eq a (m,q)).mpr
    (Classical.byContradiction fun h => hn (c.off a (m,q) h _ hx))
  exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem hb ⟨x,rfl⟩)

theorem distinguishes {a b : Label X J} : part a = part b ↔ a = b := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  by_contra hn
  apply a.property.2.2.1
  apply LinearMap.ext
  intro x
  have he := (fixed b (a.val x)).mp (h ▸ (show a.val x ∈ part a from ⟨x,rfl⟩))
  exact he.symm.trans (LinearMap.congr_fun (c.orthogonal (Ne.symm hn)) x)

end Canonical
end
end PhaseTwo.WeightBlock
