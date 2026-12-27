import PhaseTwo.ManuscriptEarlyHullStep
import PhaseTwo.HeightKernelStage

/-! # Finite parts of stable spaces and elementary row lifts -/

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

/-- Finite-dimensional stable subspaces inside the prescribed space S. -/
def Small (V : G.Representation M) (S P : Submodule K M) : Prop :=
  P ≤ S ∧ Module.Finite K P ∧ Weights.Stable V.onPoints P

omit [IsAlgClosed K] in
theorem small_bot (V : G.Representation M) (S : Submodule K M) : Small V S ⊥ := by
  refine ⟨bot_le,inferInstance,fun g x hx => ?_⟩
  rw [(Submodule.mem_bot K).mp hx,map_zero]
  exact Submodule.zero_mem _

omit [IsAlgClosed K] in
theorem small_sup (h : Small V S P) (h' : Small V S Q) : Small V S (P ⊔ Q) :=
  ⟨sup_le h.1 h'.1,Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp h.2.1).sup (Module.Finite.iff_fg.mp h'.2.1)),
    stable_join h.2.2 h'.2.2⟩

omit [IsAlgClosed K] in
theorem small_orbit (hs : Weights.Stable V.onPoints S) (hx : x ∈ S) :
    ∃ P, Small V S P ∧ x ∈ P := by
  obtain ⟨P,hfin,hp,hx'⟩ := finite_orbit V x
  exact ⟨P ⊓ S,⟨inf_le_right,finite_of_le (show P ⊓ S ≤ P from inf_le_left),
    fun g z hz => ⟨hp g z hz.1,hs g z hz.2⟩⟩,hx',hx⟩

omit [IsAlgClosed K] in
theorem gather {ι : Type} (I : Finset ι) (C : ι → Submodule K M → Prop)
    (up : ∀ i P Q, P ≤ Q → C i P → C i Q)
    (h : ∀ i ∈ I, ∃ P, Small V S P ∧ C i P) :
    ∃ P, Small V S P ∧ ∀ i ∈ I, C i P := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨⊥,small_bot _ _,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i I _ ih =>
    obtain ⟨P,hp,h₁⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨Q,hq,h₂⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨P ⊔ Q,small_sup hp hq,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact up _ _ _ le_sup_left h₁
    exact up _ _ _ le_sup_right (h₂ j hj)

/-- The sections admitting the specified multiplicity vector at one label. -/
def section_lifts (V : G.Representation M) (i : Label d m) (v : M) (Q : Submodule K M) :
    Submodule K (d.nabla i.val) where
  carrier := {f | ∃ x ∈ Q, Single V i v f x}
  zero_mem' := by
    refine ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,fun j g => ?_⟩
    change value d V j.val g 0 = if j.val = i.val then (0 : K) • v else 0
    rw [map_zero,zero_smul,ite_self]
  add_mem' := by
    rintro f t ⟨x,hx,h⟩ ⟨y,hy,k⟩
    refine ⟨x+y,Q.add_mem hx hy,Submodule.add_mem _ h.1 k.1,fun j g => ?_⟩
    rw [map_add,h.2,k.2]
    split
    · exact (add_smul (f.val g) (t.val g) v).symm
    exact zero_add _
  smul_mem' := by
    rintro c f ⟨x,hx,h⟩
    refine ⟨c • x,Q.smul_mem _ hx,Submodule.smul_mem _ _ h.1,fun j g => ?_⟩
    rw [map_smul,h.2]
    split
    · exact (mul_smul c (f.val g) v).symm
    exact smul_zero _

/-- The multiplicity vectors that can be lifted with a fixed section. -/
def vector_lifts (V : G.Representation M) (i : Label d m) (f : d.nabla i.val)
    (Q : Submodule K M) : Submodule K M where
  carrier := {v | ∃ x ∈ Q, Single V i v f x}
  zero_mem' := ⟨0,Submodule.zero_mem _,single_zero _ _ _⟩
  add_mem' := by
    rintro v w ⟨x,hx,h⟩ ⟨y,hy,k⟩
    exact ⟨x+y,Q.add_mem hx hy,single_add h k⟩
  smul_mem' := by
    rintro c v ⟨x,hx,h⟩
    refine ⟨c • x,Q.smul_mem _ hx,Submodule.smul_mem _ _ h.1,fun j g => ?_⟩
    rw [map_smul,h.2]
    split
    · exact smul_comm _ _ _
    exact smul_zero _

end
end PhaseTwo.Manuscript.Hull
