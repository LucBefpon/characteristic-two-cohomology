import PhaseTwo.ManuscriptTraceTorus

/-!
# Completing the form in central directions

Choose a class function of minimum toral radical dimension among those
with symmetric restriction and radical missing the simple coroot span.
A nonzero radical vector is detected by a character annihilating all
simple coroots. Its tensor square strictly decreases the radical.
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

structure Tested (d : F.Data) (f : A) : Prop where
  inv : ClassFunction G f
  symm : ∀ x y, torus F f x y = torus F f y x
  detect : ∀ x, x ∈ (torus F f).ker → x ∈ simpleSpan d → x = 0

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem kernel_iff (x : Fin F.rank → K) :
    x ∈ (torus F f).ker ↔ ∀ y, torus F f x y = 0 :=
  ⟨fun h y => LinearMap.congr_fun (LinearMap.mem_ker.mp h) y,
    fun h => LinearMap.mem_ker.mpr (LinearMap.ext h)⟩

theorem improve (red : G.Reductive) (w : OddWeights d) (hf : Tested d f)
    (x : Fin F.rank → K) (hx : x ∈ (torus F f).ker) (hne : x ≠ 0) :
    ∃ g, Tested d g ∧ (torus F g).ker < (torus F f).ker := by
  obtain ⟨b,hb,hx'⟩ := outside w x (fun hc => hne (hf.detect x hx hc))
  obtain ⟨a,ha,ht⟩ := Manuscript.ClassFunctions.lift red d {b} (singleton hb)
  have hu (y z : Fin F.rank → K) :
      torus F (f+a) y z = torus F f y z + value b y * value b z := by
    rw [torus_add,torus_sum (G.separating_of_smooth red.smooth) ht,Finset.sum_singleton]
  have hs : (torus F (f+a)).ker ≤ (torus F f).ker := by
    intro y hy
    have he := (kernel_iff _).mp hy x
    rw [hu,hf.symm,(kernel_iff _).mp hx,zero_add] at he
    have hy' := (mul_eq_zero.mp he).resolve_right hx'
    apply (kernel_iff _).mpr
    intro z
    simpa only [hu,hy',zero_mul,add_zero] using (kernel_iff _).mp hy z
  refine ⟨f+a,⟨class_add hf.inv ha,fun y z => ?_,fun y hy => hf.detect y (hs hy)⟩,hs,?_⟩
  · rw [hu,hu,hf.symm,mul_comm]
  intro h
  have he := (kernel_iff _).mp (h hx) x
  rw [hu,(kernel_iff _).mp hx,zero_add] at he
  exact mul_ne_zero hx' hx' he

theorem complete (red : G.Reductive) (hs : SimpleSaturated d)
    (hf : Tested d f) : Nonempty (Parameters G) := by
  obtain ⟨w⟩ := oddWeights_iff_saturated.mpr hs
  let Q : ℕ → Prop := fun n =>
    ∃ g, Tested d g ∧ Module.finrank K (torus F g).ker = n
  have hex : ∃ n, Q n := ⟨_,f,hf,rfl⟩
  obtain ⟨g,hg,he⟩ := Nat.find_spec hex
  apply parameters red hs hg.inv
  intro x hx
  by_contra hn
  obtain ⟨h,hh,hlt⟩ := improve red w hg x ((kernel_iff _).mpr hx) hn
  exact (Nat.find_min hex (he ▸ Submodule.finrank_lt_finrank_of_lt hlt)) ⟨h,hh,rfl⟩

end
end PhaseTwo.ManuscriptTrace
