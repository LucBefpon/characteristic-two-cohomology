import PhaseTwo.ManuscriptEmbeddingChartPower

/-!
# The corrected action respects multiplication in the group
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

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

variable {a : G.Point K → E}
open Module

def System (X : G.AlgebraAction R) (M : Submodule K E) (a : G.Point K → E) : Prop :=
  ∀ g, Transports M (translate X E g) (a g)

theorem positive (h1 : (1 : E) ∈ M) [Module.Finite K M] : 0 < finrank K M := by
  let : Nontrivial M := ⟨⟨⟨1,h1⟩,0,fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  exact finrank_pos

theorem System.compose (h : System X M a) (g t : G.Point K) :
    Transports M (translate X E (g*t)) (a g * translate X E g (a t)) := by
  refine ⟨mul_ne_zero (h g).1 ((map_ne_zero_iff _ (translate X E g).injective).mpr (h t).1),?_⟩
  intro x hx
  rw [translate_mul,mul_assoc,←map_mul]
  exact (h g).2 _ ((h t).2 _ hx)

variable [Module.Finite K M]

omit [Module.Finite K M] in
theorem System.factor_mul (h : System X M a) (g t : G.Point K) :
    (h.compose g t).factor = (h g).factor * translate X E g (h t).factor := by
  have he : (h.compose g t).operator = (h g).operator * (h t).operator := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [Transports.operator_apply,mul_apply_eq_comp,Transports.operator_apply,
      Transports.operator_apply,translate_mul,map_mul,mul_assoc]
  rw [Transports.factor,he,map_mul,mul_inv,Transports.factor,Transports.factor,mul_pow,
    map_smul,map_pow,smul_mul_assoc,mul_smul_comm,smul_smul]

variable [IsAlgClosed K]

theorem System.law (h : System X M a) (h1 : (1:E) ∈ M) (g t : G.Point K) :
    (h (g*t)).factor = (h g).factor * translate X E g (h t).factor :=
  ((h.compose g t).intrinsic (h (g*t)) h1).trans (h.factor_mul g t)

theorem System.unit (h : System X M a) (h1 : (1:E) ∈ M) : (h 1).factor = 1 := by
  have he := h.law h1 1 1
  rw [one_mul,translate_one] at he
  exact mul_left_cancel₀ (h 1).correct.1 (he.symm.trans (mul_one _).symm)

def System.action (h : System X M a) (h1 : (1:E) ∈ M) :
    G.Point K →* Module.End K (↥(M ^ finrank K M)) where
  toFun g := (h g).correct.operator
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [Transports.operator_apply,h.unit h1,translate_one,one_mul]
    rfl
  map_mul' g t := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [Transports.operator_apply,mul_apply_eq_comp,Transports.operator_apply,
      Transports.operator_apply,translate_mul,map_mul,h.law h1,mul_assoc]

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
