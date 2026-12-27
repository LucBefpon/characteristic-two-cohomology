import PhaseTwo.ManuscriptSteinbergData
import PhaseTwo.ManuscriptEarlyClassReduction

/-! # Multiplying a Laurent character by the trace of a weight module -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

namespace Highest
variable (V : Highest F)

def shifted (p : F.P →₀ K) : F.P →₀ K :=
  ∑ j, Finsupp.mapDomain (· + V.wt j) p

theorem shifted_apply (p : F.P →₀ K) (b : F.P) :
    V.shifted p b = ∑ j, p (b - V.wt j) := by
  unfold shifted
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := Finsupp.mapDomain_apply_of_injective (f := fun a : F.P => a + V.wt j)
    (fun _ _ h => add_right_cancel h) p (b - V.wt j)
  rwa [sub_add_cancel] at he

theorem shifted_eval (p : F.P →₀ K) (t : TorusPoints K F.rank) :
    evaluate F t (V.shifted p) = evaluate F t p * (F.T.τ t).eval V.tr := by
  rw [shifted,map_sum,V.tr_eval,Matrix.trace,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,V.torus,ite_eq_left rfl,Finsupp.mapDomain,Finsupp.sum,map_sum]
  conv_rhs => lhs; rw [evaluate,Finsupp.linearCombination_apply,Finsupp.sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [evaluate,Finsupp.linearCombination_single,character_add,Units.val_mul,
    smul_eq_mul,smul_eq_mul,mul_assoc]

theorem shifted_rep {p : F.P →₀ K} {f : A} (h : Represents F p f) :
    Represents F (V.shifted p) (f * V.tr) := by
  constructor
  · intro g u
    rw [map_mul,map_mul,h.1,show (g*u*g⁻¹).eval V.tr = u.eval V.tr from
      trace_class V.ρ V.b g u]
  intro t
  rw [map_mul,h.2,V.shifted_eval]

end Highest

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
