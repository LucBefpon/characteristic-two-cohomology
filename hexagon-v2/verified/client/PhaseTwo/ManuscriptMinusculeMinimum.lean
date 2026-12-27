import PhaseTwo.ManuscriptMinusculePinned
import Extension.FixedVector

/-!
# Shortest positive decompositions of a minuscule displacement
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

open CharTwo.Extension.FixedVector

def total (l : List ↥d.roots) := (l.map fun i => i.val).sum

def Minimum (d : F.Data) (μ ν : F.P) (n : ℕ) : Prop :=
  ∀ l : List ↥d.roots, total l = μ - ν → n ≤ l.length

variable {l : List ↥d.roots} {i : ↥d.roots} {n : ℕ}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem total_cons (i : ↥d.roots) (l : List ↥d.roots) : total (i::l) = i.val + total l := by
  rw [total,List.map_cons,List.sum_cons]; rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Minimum.tail (h : Minimum d μ ν (n+1)) (i : ↥d.roots) :
    Minimum d (μ-i.val) ν n := by
  intro l hl
  exact Nat.le_of_succ_le_succ (h (i::l) (by rw [total_cons,hl]; abel))

omit [Algebra.FiniteType K A]

theorem merge (hp : Pinned p) (i j : ↥d.roots)
    (h : pair j.val (d.coroot i.val) < 0) : j.val + i.val ∈ d.roots := by
  have hs := hp.spaces.support
  have hi := (hs.positive_iff.mp i.property).1
  have hj := (hs.positive_iff.mp j.property).1
  have hne : j.val ≠ i.val := by
    intro e
    rw [e,(d.reflection _ i.property).1] at h
    omega
  have hn : j.val ≠ -i.val := fun e =>
    hs.signed.asymmetric i.property (e ▸ j.property)
  have h₁ := hs.positive _ i.property
  have h₂ := hs.positive _ j.property
  refine hs.positive_iff.mpr ⟨add_mem_signedRoots_of_pair_neg p hp.spaces hp.nd hi hj hne hn
    (by rw [signedCoroot_eq_pos i.property];exact h),?_⟩
  rw [height,add_pair]
  unfold height at h₁ h₂
  omega

theorem shrink (hp : Pinned p) (i : ↥d.roots) (l : List ↥d.roots)
    (h : pair (total l) (d.coroot i.val) < 0) :
    ∃ t : List ↥d.roots, t.length = l.length ∧ total t = i.val + total l := by
  induction l with
  | nil =>
    change pair 0 (d.coroot i.val) < 0 at h
    rw [zero_pair] at h
    omega
  | cons j l ih =>
    rw [total_cons,add_pair] at h
    by_cases he : pair j.val (d.coroot i.val) < 0
    · refine ⟨⟨_,merge hp i j he⟩ :: l,rfl,?_⟩
      rw [total_cons,total_cons]
      change j.val + i.val + total l = _
      abel
    obtain ⟨t,ht,he⟩ := ih (by omega)
    exact ⟨j::t,by rw [List.length_cons,List.length_cons,ht],
      by rw [total_cons,total_cons,he]; abel⟩

theorem Minimum.head (hp : Pinned p) (hm : IsMinuscule d lam)
    (hμ : μ ∈ weylOrbit d lam) (hν : ν ∈ weylOrbit d lam)
    (h : Minimum d μ ν (l.length+1)) (hs : total (i::l) = μ-ν) :
    pair μ (d.coroot i.val) = 1 := by
  have h₁ := (bounds hp.spaces.support.signed hm hμ i.property).2
  have h₂ := (bounds hp.spaces.support.signed hm hν i.property).1
  by_contra hne
  have he := congrArg (fun v => pair v (d.coroot i.val)) hs
  rw [total_cons,add_pair,sub_pair,(d.reflection _ i.property).1] at he
  obtain ⟨t,ht,he'⟩ := shrink hp i l (by omega)
  have := h t (he'.trans ((total_cons _ _).symm.trans hs))
  omega

end
end PhaseTwo.ManuscriptMinuscule
