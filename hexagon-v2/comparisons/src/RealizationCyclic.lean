import RealizationSerre

/-! # Simultaneous highest-weight generators and their cyclic span -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {J : Type} {L : Type} [Field L]
  {μ : J → F.P} {x : Words d J L} {a : F.P}

def Graded (μ : J → F.P) (a : F.P) (x : Words d J L) : Prop :=
  ∀ f : F.P → L, diag μ f x = f a • x

theorem Graded.support (hx : Graded μ a x) {k : J} {w : List (Node d)}
    (hn : x k w ≠ 0) : wt μ k w = a := by
  by_contra h
  have he := congrFun (congrFun (hx (fun b => if b = a then 1 else 0)) k) w
  change (if wt μ k w = a then (1:L) else 0) * x k w = (if a = a then (1:L) else 0) * x k w at he
  rw [ite_eq_right h,ite_eq_left rfl,zero_mul,one_mul] at he
  exact hn he.symm

theorem Graded.down (hx : Graded μ a x) (i : Node d) :
    Graded μ (a-i.val) (down μ i x) := by
  intro f
  let g (b : F.P) := f (b-i.val)
  have he := congrArg (Construction.down μ i) (hx g)
  rw [map_smul] at he
  refine Eq.trans ?_ he
  funext k w
  rw [down_diag]
  simp only [g,add_sub_cancel_right]
  rfl

theorem Graded.up (hx : Graded μ a x) (i : Node d) : Graded μ (a+i.val) (up i x) := by
  intro f
  have he := congrArg (Construction.up i) (hx (fun b => f (b+i.val)))
  rw [map_smul,up_diag] at he
  simpa only [sub_add_cancel] using he

theorem Graded.toral (hx : Graded μ a x) (y : F.Y) :
    toral μ y x = (Lattice.pair a y : L) • x := hx _

def seed (k : J) : Words d J L := fun l w => if l = k ∧ w = [] then 1 else 0

theorem seed_ne (k : J) : (seed k : Words d J L) ≠ 0 := by
  intro h
  have he := congrFun (congrFun h k) []
  change (if k = k ∧ ([] : List (Node d)) = [] then (1:L) else 0) = 0 at he
  rw [ite_eq_left ⟨rfl,rfl⟩] at he
  exact one_ne_zero he

theorem seed_up (k : J) (i : Node d) : up i (seed k : Words d J L) = 0 := by
  funext l w
  exact ite_eq_right (fun h : l = k ∧ i :: w = [] => List.cons_ne_nil _ _ h.2)

variable (μ)

theorem seed_graded (k : J) : Graded μ (μ k) (seed k : Words d J L) := by
  intro f
  funext l w
  change f (wt μ l w) * seed (d := d) k l w = f (μ k) * seed (d := d) k l w
  by_cases h : l = k ∧ w = []
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  rw [seed,ite_eq_right h,mul_zero,mul_zero]

def monomial (k : J) : List (Node d) → Words d J L
  | [] => seed k
  | i::w => down μ i (monomial k w)

theorem monomial_graded (k : J) (w : List (Node d)) :
    Graded μ (wt μ k w) (monomial (L := L) μ k w) := by
  induction w with
  | nil => exact seed_graded μ k
  | cons i w ih => exact ih.down i

def cyclic (d : F.Data) (μ : J → F.P) (L : Type) [Field L] : Submodule L (Words d J L) :=
  Submodule.span L (Set.range fun z : J × List (Node d) => monomial μ z.1 z.2)

theorem monomial_mem (k : J) (w : List (Node d)) : monomial μ k w ∈ cyclic d μ L :=
  Submodule.subset_span ⟨(k,w),rfl⟩

variable {μ}

theorem maps_cyclic {T : Module.End L (Words d J L)}
    (ht : ∀ k w, T (monomial μ k w) ∈ cyclic d μ L) (hx : x ∈ cyclic d μ L) :
    T x ∈ cyclic d μ L := by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨⟨k,w⟩,rfl⟩ := h;exact ht k w
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h h' => rw [map_add];exact Submodule.add_mem _ h h'
  | smul c _ _ h => rw [map_smul];exact Submodule.smul_mem _ c h

theorem cyclic_diag (f : F.P → L) (hx : x ∈ cyclic d μ L) : diag μ f x ∈ cyclic d μ L :=
  maps_cyclic (fun k w => by
    rw [monomial_graded μ k w f]
    exact Submodule.smul_mem _ _ (monomial_mem μ k w)) hx

theorem cyclic_down (i : Node d) (hx : x ∈ cyclic d μ L) : down μ i x ∈ cyclic d μ L :=
  maps_cyclic (fun k w => monomial_mem μ k (i::w)) hx

theorem cyclic_up (i : Node d) (hx : x ∈ cyclic d μ L) : up i x ∈ cyclic d μ L := by
  refine maps_cyclic (fun k w => ?_) hx
  induction w with
  | nil => rw [monomial,seed_up];exact Submodule.zero_mem _
  | cons j w ih =>
    rw [monomial,commute_step (up_down μ j i)]
    refine Submodule.add_mem _ ?_ (cyclic_down j ih)
    split
    · exact cyclic_diag _ (monomial_mem μ k w)
    exact Submodule.zero_mem _

#print axioms monomial_graded
#print axioms cyclic_up
end PhaseTwo.Manuscript.Forms.Construction
