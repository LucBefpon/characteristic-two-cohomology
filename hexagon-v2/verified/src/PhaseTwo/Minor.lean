import PhaseTwo.MinorTranslate
import PhaseTwo.MinorPID

/-!
# The principal-minor obstruction to contraction

All right translates of a fundamental minor with multiplier n belong
to the same n-th power class. On every polynomial family, after any
field extension, this class is constant along the parameter.
-/
namespace PhaseTwo.Minor
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a b lam : F.P} {f : A}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem homotopy_law (red : G.Reductive) : Law G := by
  intro F d a f n hn hd hf hm L _ _ z h₀ h₁
  refine endpoint_power z.eval.toRingHom (translate_span hf) hn (p := z.eval f) h₀ h₁ ?_
  intro g
  obtain ⟨q,hq⟩ := translate_power red hn hd hf hm g
  refine ⟨z.eval q,?_⟩
  change z.eval _ * z.eval f ^ _ = _
  rw [← map_pow,← map_mul,hq,map_pow]

end
end PhaseTwo.Minor
