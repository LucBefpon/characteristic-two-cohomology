import PhaseTwo.ManuscriptEarlyHullRows

/-! # Lifting rows through the full highest spaces in Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

/-- A single tensor with section f and multiplicity vector v. -/
def Single (V : G.Representation M) (i : Label d m) (v : M) (f : d.nabla i.val)
    (x : M) : Prop :=
  x ∈ d.W V m ∧ ∀ (j : Label d m) (g : G.Point K),
    value d V j.val g x = if j.val = i.val then f.val g • v else 0

/-- Lift the elementary tensors of height m with multiplicity vectors in S
using representatives from P. -/
def Lifts (d : F.Data) (V : G.Representation M) (m : ℤ) (S P : Submodule K M) : Prop :=
  ∀ (i : Label d m) (v : M), v ∈ S → v ∈ Highest d V i.val →
    ∀ f : d.nabla i.val, ∃ x ∈ P, Single V i v f x

def Full (d : F.Data) (V : G.Representation M) (S : Submodule K M) : Prop :=
  ∀ m, Lifts d V m S S

theorem value_mem (hs : Weights.Stable V.onPoints S) (hx : x ∈ S)
    (a : F.P) (g : G.Point K) : value d V a g x ∈ S :=
  (d.split V).proj_mem (fun t _ => hs t) (hs g⁻¹ _ hx) a

theorem single_zero (V : G.Representation M) (i : Label d m) (f : d.nabla i.val) :
    Single V i 0 f 0 := by
  refine ⟨Submodule.zero_mem _,fun j g => ?_⟩
  rw [map_zero,smul_zero,ite_self]

theorem single_add {i : Label d m} {v w : M} {f : d.nabla i.val}
    (h : Single V i v f x) (k : Single V i w f y) : Single V i (v+w) f (x+y) := by
  refine ⟨Submodule.add_mem _ h.1 k.1,fun j g => ?_⟩
  rw [map_add,h.2,k.2]
  split <;> simp only [smul_add,add_zero]

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

def image (d : F.Data) (V : G.Representation M) (m : ℤ) (P : Submodule K M) :
    Submodule K (Row d V m) :=
  (P.comap (d.W V m).subtype).map (rows red d V m)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem read_pure (i : Label d m) (v : Highest d V i.val) (f : d.nabla i.val)
    (j : Label d m) (g : G.Point K) :
    read (V := V) j g (DirectSum.lof K _ (Factor d V) i (f ⊗ₜ[K] v)) =
      if j.val = i.val then f.val g • v.val else 0 := by
  rw [read_apply]
  change eval d j.val (Highest d V j.val) g (DFinsupp.single (β := Factor d V) i (f ⊗ₜ[K] v) j) = _
  by_cases h : j = i
  · subst j
    rw [DFinsupp.single_eq_same,eval_tmul,ite_eq_left rfl]
  rw [DFinsupp.single_eq_of_ne h,map_zero,ite_eq_right (fun he => h (Subtype.ext he))]

theorem single_rows {i : Label d m} {f : d.nabla i.val} {v : Highest d V i.val}
    {x : d.W V m} (h : Single V i v.val f x.val) :
    rows red d V m x = DirectSum.lof K _ (Factor d V) i (f ⊗ₜ[K] v) := by
  apply read_ext red
  intro j g
  rw [read_rows,read_pure]
  exact h.2 j g

theorem one_label (hl : Lifts d V m S P) (i : Label d m) (z : Factor d V i)
    (hz : ∀ g, eval d i.val _ g z ∈ S) :
    DirectSum.lof K _ (Factor d V) i z ∈ image red d V m P := by
  let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
  let U := Highest d V i.val
  let j : ↥(U ⊓ S) →ₗ[K] U := Submodule.inclusion inf_le_left
  obtain ⟨t,ht⟩ := tensor_exists d i.val (U ⊓ S) _
    (fun g => ⟨eval_mem z g,hz g⟩) (eval_section d i.val _ z)
  have he : z = TensorProduct.map LinearMap.id j t := by
    apply eval_ext d i.val
    intro g
    rw [eval_map]
    exact (ht g).symm
  rw [he]
  clear he ht
  induction t using TensorProduct.inductionOn with
  | add p q hp hq =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ hp hq
  | tmul f v =>
    rw [TensorProduct.map_tmul,LinearMap.id_apply]
    obtain ⟨x,hx,h⟩ := hl i v.val v.property.2 v.property.1 f
    exact ⟨⟨x,h.1⟩,hx,single_rows red (v := j v) (x := ⟨x,h.1⟩) h⟩

theorem lift_row (hl : Lifts d V m S P) (z : Row d V m)
    (hz : ∀ i g, read i g z ∈ S) :
    ∃ x : d.W V m, x.val ∈ P ∧ rows red d V m x = z := by
  classical
  change z ∈ image red d V m P
  rw [← DirectSum.sum_support_of z]
  exact Submodule.sum_mem _ fun i _ => one_label red hl i (z i) (hz i)

theorem onto_of_full (h : Full d V ⊤) (m : ℤ) : Function.Surjective (inclusion red d V m) := by
  intro z
  obtain ⟨x,_,hx⟩ := lift_row red (h m) z (fun _ _ => Submodule.mem_top)
  exact ⟨(Prev d V m).mkQ x,hx⟩

end
end PhaseTwo.Manuscript.Hull
