import PhaseTwo.ManuscriptEarlyKoszulMultisection

/-! # Free modules with internal shifts and their projections -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

structure Shifts where
  idx : Type
  [fin : Fintype idx]
  wt : idx → ℤ

attribute [instance] Shifts.fin

namespace Shifts
variable {X Y Z : Shifts} {p : ℤ} {x : X.idx → B} {f : X.idx → Y.idx → B}

def Pure (H : ℤ → B → Prop) (X : Shifts) (p : ℤ) (x : X.idx → B) : Prop :=
  ∀ i, H (p-X.wt i) (x i)

def Graded (H : ℤ → B → Prop) (X Y : Shifts) (f : X.idx → Y.idx → B) : Prop :=
  ∀ i, Pure H Y (X.wt i) (f i)

variable [Algebra K B] (L : Grading (algebraMap K B) H)

def proj (X : Shifts) (p : ℤ) (x : X.idx → B) : X.idx → B :=
  fun i => L.proj (p-X.wt i) (x i)

theorem proj_pure (X : Shifts) (p : ℤ) (x : X.idx → B) :
    Pure H X p (X.proj L p x) := fun _ => L.homogeneous _ _

theorem Pure.proj_eq (h : Pure H X p x) : X.proj L p x = x :=
  funext fun i => L.fixed (h i)

theorem proj_zero (X : Shifts) (p : ℤ) : X.proj L p 0 = 0 :=
  funext fun _ => map_zero _

theorem Graded.projects (hf : Graded H X Y f) (p : ℤ) (x : X.idx → B) :
    Y.proj L p (action f B x) = action f B (X.proj L p x) := by
  funext j
  rw [proj,action_apply,map_sum,action_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul,L.times (hf i j),show p-Y.wt j-(X.wt i-Y.wt j)=p-X.wt i by abel]
  rfl

include L in
theorem Graded.action_pure (hf : Graded H X Y f) (hx : Pure H X p x) :
    Pure H Y p (action f B x) := by
  have h := proj_pure L Y p (action f B x)
  rwa [hf.projects L,hx.proj_eq L] at h

theorem decompose (X : Shifts) (x : X.idx → B) :
    ∃ s : Finset ℤ, ∑ p ∈ s, X.proj L p x = x := by
  choose T hT using fun i => L.decompose (x i)
  let S (i : X.idx) := (T i).image (· + X.wt i)
  refine ⟨Finset.univ.biUnion S,?_⟩
  have out (i : X.idx) (p : ℤ) (hp : p ∉ S i) : L.proj (p-X.wt i) (x i) = 0 := by
    rw [← hT i,map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [L.on_pure (L.homogeneous j _)]
    exact ite_eq_right fun he => hp (Finset.mem_image.mpr ⟨j,hj,(sub_eq_iff_eq_add.mp he).symm⟩)
  funext i
  rw [Finset.sum_apply]
  simp only [proj]
  rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem S (Finset.mem_univ i))
    (fun p _ hp => out i p hp)]
  unfold S
  rw [Finset.sum_image (by intro a _ b _ he;exact add_right_cancel he)]
  simpa only [add_sub_cancel_right] using hT i

end Shifts

end
end PhaseTwo.Manuscript.Koszul
