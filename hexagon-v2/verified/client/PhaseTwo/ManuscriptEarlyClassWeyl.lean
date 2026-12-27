import PhaseTwo.ManuscriptEarlyClassTrace

/-! # Simple reflections and the largest height in a torus expansion -/

namespace PhaseTwo.Manuscript.ClassFunctions
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def Invariant (d : F.Data) (p : F.P →₀ K) : Prop :=
  ∀ a ∈ simpleRoots d.roots, ∀ b, p (d.rootReflection a b) = p b

theorem reflection_twice {a : F.P} (ha : a ∈ simpleRoots d.roots) :
    Function.Involutive (d.rootReflection a) :=
  fun b => LinearMap.congr_fun (d.reflection_involution a (mem_simpleRoots.mp ha).1) b

theorem Represents.invariant [Infinite K] {p : F.P →₀ K} {f : A}
    (h : Represents F p f) (d : F.Data) : Invariant d p := by
  classical
  intro a ha b
  let w := d.rootReflection a
  have hi : Function.Involutive w := reflection_twice ha
  let D := insert b p.support
  let U := D ∪ D.image w
  have hu : p.support ⊆ U := (Finset.subset_insert b _).trans Finset.subset_union_left
  have hw (x) (hx : x ∈ U) : w x ∈ U := by
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    rw [hi y]
    exact Finset.mem_union_left _ hy
  obtain ⟨n,hn⟩ := d.reflection_normalizes a (mem_simpleRoots.mp ha).1
  apply coefficient_eq (K := K) U (fun x => p (w x)) p _
    b (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  intro t
  obtain ⟨s,hs,hc⟩ := hn t
  have he := h.1 n⁻¹ (F.T.τ t)
  rw [inv_inv,hs,h.2,h.2,evaluate_sum _ _ U hu,evaluate_sum _ _ U hu] at he
  rw [← he]
  refine Finset.sum_bij (fun x _ => w x) hw
    (fun _ _ _ _ h => hi.injective h) (fun x hx => ⟨w x,hw x hx,hi x⟩) ?_
  intro x _
  have hχ : character (w x) s = character x t := by
    rw [← hc]
    exact congrArg (fun i => character i t) (hi x)
  rw [hχ]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) {p : F.P →₀ K}
include red

theorem dominant_max (hp : Invariant d p) {b : F.P} (hb : b ∈ p.support)
    (h : ∀ x ∈ p.support, d.height x ≤ d.height b) : d.Dominant b := by
  apply (d.dominant_iff_simple red b).mpr
  intro a ha
  have hr : d.rootReflection a b ∈ p.support := by
    rw [Finsupp.mem_support_iff,hp a ha]
    exact Finsupp.mem_support_iff.mp hb
  have he := h _ hr
  rw [reflection_apply,height,Lattice.sub_pair,Lattice.smul_pair,← height,← height,
    d.simple_height red ha] at he
  omega

end
end PhaseTwo.Manuscript.ClassFunctions
