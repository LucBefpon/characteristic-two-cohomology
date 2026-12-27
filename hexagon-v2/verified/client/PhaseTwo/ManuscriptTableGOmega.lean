import PhaseTwo.ManuscriptTableGReflections

/-!
# The obstruction roots of the G₂ involutions

For the long reflection every pair summing to a root has difference
θ or −θ. For the short reflection the two long roots θ and −3α−β
give the obstruction β. Here α and β are the short and long simple
roots, respectively.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem theta_length :
    d.metric (rt ht 3 2) (rt ht 3 2) =
      d.metric (ht.simple 1) (ht.simple 1) := by
  have he : d.rootReflection (ht.simple 1) (rt ht 3 1) = rt ht 3 2 := by
    rw [refl₁,rt_eq]
    decide
  have hf : d.rootReflection (ht.simple 0) (ht.simple 1) = rt ht 3 1 := by
    rw [long,refl₀,rt_eq]
    decide
  rw [← he,d.metric_invariant (ht.simple_mem_roots 1),← hf,
    d.metric_invariant (ht.simple_mem_roots 0)]

theorem long_omega (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ i, w i = d.rootReflection (rt ht 3 2) i) :
    Omega d w = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro ξ hξ
  obtain ⟨hf,γ,hγ,rfl,_,hd⟩ := (mem_Omega d).mp hξ
  obtain ⟨i,j,rfl⟩ := coordinates ht sc γ
  have hs := (Finset.mem_filter.mp hf).1
  rw [hw,long_action ht red,plus,signed ht red] at hs
  rw [signed ht red] at hγ
  have hn : -2 ≤ j ∧ j ≤ 2 := by
    clear hs
    unfold Positive at hγ
    omega
  have he : 2*i-3*j = 1 ∨ 2*i-3*j = -1 := by
    clear hγ
    unfold Positive at hs
    omega
  have hj : j = 1 ∨ j = -1 := by omega
  apply hd
  rw [hw,long_action ht red,minus,signed ht red]
  rw [show i - (i - 3*j) = 3*j by omega]
  rcases hj with rfl|rfl <;> unfold Positive <;> decide

theorem short_mem (red : G.Reductive)
    (hw : ∀ i, w i = d.rootReflection (rt ht 2 1) i) :
    ht.simple 1 ∈ Omega d w := by
  have hs : ht.simple 1 ∈ d.signedRoots :=
    (d.mem_signedRoots _).mpr (.inl (ht.simple_mem_roots _))
  have hf : w (ht.simple 1) = ht.simple 1 := by
    rw [hw,long,short_action ht red,rt_eq]
    decide
  refine (mem_Omega d).mpr ⟨Finset.mem_filter.mpr ⟨hs,hf⟩,rt ht 3 2,?_,?_,
    theta_length ht,?_⟩
  · rw [signed ht red]
    unfold Positive
    decide
  · rw [hw,short_action ht red,plus,long,rt_eq]
    decide
  rw [hw,short_action ht red,minus,signed ht red]
  unfold Positive
  decide

theorem short_omega (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ i, w i = d.rootReflection (rt ht 2 1) i) :
    Omega d w = {ht.simple 1,-ht.simple 1} := by
  classical
  have hm := short_mem ht red hw
  apply Finset.Subset.antisymm _ (Finset.insert_subset hm
    (Finset.singleton_subset_iff.mpr ((mem_Omega_neg_iff d).mp hm)))
  intro ξ hξ
  obtain ⟨hf,γ,_,rfl,_,_⟩ := (mem_Omega d).mp hξ
  obtain ⟨i,j,rfl⟩ := coordinates ht sc γ
  have hs := (Finset.mem_filter.mp hf).1
  rw [hw,short_action ht red,plus,signed ht red] at hs
  rw [hw,short_action ht red,plus,Finset.mem_insert,Finset.mem_singleton,long,neg,rt_eq,rt_eq]
  unfold Positive at hs
  omega

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem longest_omega (hw : ∀ i, w i = -i) : Omega d w = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro ξ hξ
  obtain ⟨hf,γ,_,he,_,_⟩ := (mem_Omega d).mp hξ
  rw [hw,add_neg_cancel] at he
  exact d.signedRoot_ne ⟨ξ,(Finset.mem_filter.mp hf).1⟩ he

end PhaseTwo.ManuscriptTable.GTwo
