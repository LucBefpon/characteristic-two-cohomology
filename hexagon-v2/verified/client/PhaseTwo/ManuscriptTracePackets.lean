import PhaseTwo.ManuscriptTraceRadical
import PhaseTwo.ManuscriptCentralCyclic

/-!
# Smoothness of the centralizers when the orbit defect is zero

Stable weight sets give actual functions by triangularity of traces.
Their second derivatives realize the finite sum of trace forms.
-/
namespace PhaseTwo.ManuscriptTrace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

open CharTwo.PhaseTwo.AC CharTwo.Symbol CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.ManuscriptCentral
variable {F : G.Flag} {d : F.Data} {f : A}

open _root_.PhaseTwo.ManuscriptOrbit.Trace (value)

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem realize (red : G.Reductive) (d : F.Data) (T : Finset (Finset F.P))
    (hs : ∀ U ∈ T, ∀ a ∈ simpleRoots d.roots, ∀ b ∈ U, d.rootReflection a b ∈ U) :
    ∃ f : A, ClassFunction G f ∧ ∀ x y,
      torus F f x y = ∑ U ∈ T, ∑ b ∈ U, value b x * value b y := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,class_zero G,fun x y => by rw [torus_apply,map_zero,map_zero,Finset.sum_empty]⟩
  | @insert U T hn ih =>
    obtain ⟨f,hf,ht⟩ := ih (fun V hv => hs V (Finset.mem_insert_of_mem hv))
    obtain ⟨g,hg,hu⟩ := Manuscript.ClassFunctions.lift red d U (hs U (Finset.mem_insert_self _ _))
    refine ⟨g+f,class_add hg hf,fun x y => ?_⟩
    rw [torus_add,ht,torus_sum (G.separating_of_smooth red.smooth) hu,Finset.sum_insert hn]

theorem exists_parameters (red : G.Reductive) (hf : d.f = 0) : Nonempty (Parameters G) := by
  have hs := ((independent_iff_cartan red).mp (ManuscriptSquares.independent red hf) F d).2
  obtain ⟨T,hT,he⟩ := ManuscriptOrbit.Trace.packets red d hf
  obtain ⟨f,hi,ht⟩ := realize red d T hT
  refine complete red hs (f := f) ⟨hi,?_,?_⟩
  · intro x y
    rw [ht,ht]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  intro x hx
  exact he x (fun y => (ht x y).symm.trans ((kernel_iff _).mp hx y))

theorem sufficient (red : G.Reductive) (hf : d.f = 0) : AllSmooth G := by
  obtain ⟨P⟩ := exists_parameters red hf
  intro B _ _ H π _ R S _ _ _ _ p
  exact smooth_centralizer π red.smooth P p

end
end PhaseTwo.ManuscriptTrace
