import PhaseTwo.ManuscriptEarlyKoszulExpand

/-! # Contraction of vectors over a multisection module -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Slots I} {S T : RingParts K A I}
variable {J : Type} [Fintype J]

/-- A module map with values in the matrix representation. -/
structure Vector (σ : Expand S R J) (N : Parts S A) (M : Parts R A) where
  val : A → J → A
  mem {a : D I} {x : A} : x ∈ N a → ∀ j, val x j ∈ M a
  zero : ∀ j, val 0 j = 0
  add {a : D I} {x y : A} : x ∈ N a → y ∈ N a → ∀ j, val (x+y) j = val x j + val y j
  mul {a b : D I} {x y : A} : x ∈ S a → y ∈ N b →
    ∀ j, val (x*y) j = ∑ i, σ.mat x i j * val y i

namespace Vector

variable {σ : Expand S R J} {N : Parts S A} {M : Parts R A} (τ : Vector σ N M)
  {k : Arrow S X Y}

def map (x : X.idx → A) : (layers X J).idx → A := fun b => τ.val (x b.1) b.2

omit [Fintype I] in
theorem map_zero (X : Slots I) : τ.map (X := X) 0 = 0 :=
  funext fun i => τ.zero i.2

omit [Fintype I] in
theorem map_mem {x : X.idx → A} (hx : x ∈ rows N X a) :
    τ.map x ∈ rows M (layers X J) a :=
  rows_iff.mpr fun i => τ.mem (rows_iff.mp hx i.1) i.2

omit [Fintype I] in
theorem map_add {x y : X.idx → A} (hx : x ∈ rows N X a) (hy : y ∈ rows N X a) :
    τ.map (x+y) = τ.map x + τ.map y :=
  funext fun i => τ.add (rows_iff.mp hx i.1) (rows_iff.mp hy i.1) i.2

omit [Fintype I] in
theorem sum {L : Type} (s : Finset L) (x : L → A) (hx : ∀ i ∈ s, x i ∈ N a) (j : J) :
    τ.val (∑ i ∈ s, x i) j = ∑ i ∈ s, τ.val (x i) j := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,τ.zero]
  | @insert i s hi ih =>
    have h : ∀ t ∈ s, x t ∈ N a := fun t ht => hx t (Finset.mem_insert_of_mem ht)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      τ.add (hx i (Finset.mem_insert_self _ _)) (Submodule.sum_mem _ h),ih h]

omit [Fintype I] in
theorem act (k : Arrow S X Y) {x : X.idx → A} (hx : x ∈ rows N X a) :
    τ.map (k.act A x) = (σ.arrow k).act A (τ.map x) := by
  funext b
  obtain ⟨i,j⟩ := b
  change τ.val (∑ t, k.col t i • x t) j =
    ∑ t : X.idx × J, σ.mat (k.col t.1 i) t.2 j * τ.val (x t.1) t.2
  rw [τ.sum _ _ (a := a-Y.deg i) (fun t _ =>
    N.mul_at (k.entry t i) (rows_iff.mp hx t) (by abel)),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => τ.mul (k.entry t i) (rows_iff.mp hx t) _

omit [Fintype I] in
theorem cycle {x : X.idx → A} (hx : x ∈ cycles k N a) :
    τ.map x ∈ cycles (σ.arrow k) M a := by
  obtain ⟨hx,he⟩ := cycles_iff.mp hx
  apply cycles_iff.mpr
  refine ⟨τ.map_mem hx,?_⟩
  rw [← τ.act k hx,he,τ.map_zero]

end Vector

end
end PhaseTwo.Manuscript.Koszul
