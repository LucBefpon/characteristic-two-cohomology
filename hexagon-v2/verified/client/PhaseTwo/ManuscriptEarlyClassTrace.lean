import CharTwo.SymbolRationalCoefficients
import CharTwo.SymbolAdjunctionBorel
import CharTwo.SymbolIndexRoots

/-! # Class functions and their torus expansions for Corollary 10.5 -/

namespace PhaseTwo.Manuscript.ClassFunctions
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def evaluate (F : G.Flag) (t : TorusPoints K F.rank) : (F.P →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (fun a => (character a t : K))

theorem evaluate_sum (t : TorusPoints K F.rank) (p : F.P →₀ K)
    (U : Finset F.P) (h : p.support ⊆ U) :
    evaluate F t p = ∑ a ∈ U, (character a t : K) • p a := by
  rw [evaluate,Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ h _]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intros; exact zero_smul _ _

def Represents (F : G.Flag) (p : F.P →₀ K) (f : A) : Prop :=
  (∀ g h : G.Point K, (g*h*g⁻¹).eval f = h.eval f) ∧
    ∀ t, (F.T.τ t).eval f = evaluate F t p

variable [Fintype ι] (V : G.Representation M) (e : Module.Basis ι K M)

def trace (V : G.Representation M) (e : Module.Basis ι K M) : A :=
  ∑ i, V.coeff (e.coord i) (e i)

theorem trace_eval (g : G.Point K) :
    g.eval (trace V e) = ∑ i, e.coord i (V.onPoints g (e i)) := by
  rw [trace,map_sum]
  exact Finset.sum_congr rfl fun _ _ => V.regular_coeff _ _ _

theorem trace_swap (g h : G.Point K) : (g*h).eval (trace V e) = (h*g).eval (trace V e) := by
  have he (x y : G.Point K) :
      (x*y).eval (trace V e) = ∑ i, ∑ j, e.coord j (V.onPoints y (e i)) *
        e.coord i (V.onPoints x (e j)) := by
    rw [trace_eval,map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp]
    conv_lhs => rw [← e.sum_repr (V.onPoints y (e i)),map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul]; rfl
  rw [he,he h g,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem trace_class (g h : G.Point K) : (g*h*g⁻¹).eval (trace V e) = h.eval (trace V e) := by
  rw [trace_swap,inv_mul_cancel_left]

variable [IsAlgClosed K] (d : F.Data)

def coeffs : F.P →₀ K := by
  classical
  let S := Finset.univ.biUnion fun i => (d.split V).support (e i)
  refine Finsupp.onFinset S (fun a => ∑ i, e.coord i ((d.split V).proj a (e i))) ?_
  intro a ha
  by_contra h
  apply ha
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : a ∉ (d.split V).support (e i) := fun hm =>
    h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩)
  rw [show (d.split V).proj a (e i) = 0 from (d.split V).zero_outside hi,map_zero]

theorem coeffs_apply (a : F.P) :
    coeffs V e d a = ∑ i, e.coord i ((d.split V).proj a (e i)) := rfl

theorem represents_trace : Represents F (coeffs V e d) (trace V e) := by
  classical
  refine ⟨trace_class V e,fun t => ?_⟩
  let S := (coeffs V e d).support ∪ Finset.univ.biUnion fun i => (d.split V).support (e i)
  rw [evaluate_sum t _ S Finset.subset_union_left,trace_eval]
  simp only [coeffs_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (F.T.sum_character d.height (d.split V) (e i) (e.coord i) S (fun a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)) t).symm

end
end PhaseTwo.Manuscript.ClassFunctions
