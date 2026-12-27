import PhaseTwo.ManuscriptEmbeddingChartProducts
import CharTwo.VertexCharacters

/-!
# Translating a regular expression on a neighborhood of the identity
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] {v : G.Point K → V} {w : G.Point K → W}
open Module

theorem left_shift (h : Lift.Regular v) (s : G.Point K) :
    Lift.Regular (fun g => v (s⁻¹*g)) := by
  obtain ⟨S,hS⟩ := h.expand
  refine Lift.Regular.of_sum S Prod.fst (fun i => G.regularL s i.2) (fun g => ?_)
  rw [hS]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun k : K => k • i.1) (G.regular_left i.2 s g).symm

def regularIdeal (v : G.Point K → V) : Ideal A where
  carrier := {a | Lift.Regular (fun g => g.eval a • v g)}
  add_mem' := by
    intro a b ha hb
    change Lift.Regular (fun g => g.eval (a+b) • v g)
    simp_rw [map_add,add_smul]
    exact add_fun ha hb
  zero_mem' := by
    change Lift.Regular (fun g => g.eval 0 • v g)
    simp only [map_zero,zero_smul]
    exact const_fun _
  smul_mem' := by
    intro a b hb
    change Lift.Regular (fun g => g.eval (a*b) • v g)
    simp_rw [map_mul,mul_smul]
    exact Lift.Regular.smul hb a

theorem regular_patch [Algebra.FiniteType K A] [IsAlgClosed K]
    (h : G.Point K →* Module.End K V) (x : V) (a : A) (ha : (1 : G.Point K).eval a ≠ 0)
    (hv : Lift.Regular (fun g => g.eval a • h g x)) :
    Lift.Regular (fun g => h g x) := by
  let I := regularIdeal (fun g => h g x)
  have he (s : G.Point K) : G.regularL s a ∈ I := by
    have ht : (fun g : G.Point K => g.eval (G.regularL s a) • h g x) =
        fun g => h s ((s⁻¹*g).eval a • h (s⁻¹*g) x) := by
      funext g
      rw [map_smul,←mul_apply_eq_comp,←map_mul,mul_inv_cancel_left]
      exact congrArg (fun k : K => k • h g x) (G.regular_left a s g)
    change Lift.Regular (fun g => g.eval (G.regularL s a) • h g x)
    rw [ht]
    exact (left_shift hv s).map _
  have ht : I = ⊤ := by
    by_contra hn
    obtain ⟨m,hm,hM⟩ := Ideal.exists_le_maximal I hn
    obtain ⟨y,hy⟩ := Vertex.maximal_character K m
    let s : G.Point K := ⟨y⟩
    have hz := hM (he s)
    rw [←hy,RingHom.mem_ker] at hz
    apply ha
    have hh : s.eval (G.regularL s a) = (s⁻¹*s).eval a := G.regular_left a s s
    rw [inv_mul_cancel] at hh
    exact hh.symm.trans hz
  have hn : Lift.Regular (fun g => g.eval 1 • h g x) := I.eq_top_iff_one.mp ht
  simpa only [map_one,one_smul] using hn

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
