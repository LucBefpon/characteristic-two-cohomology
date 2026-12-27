import PhaseTwo.ManuscriptEmbeddingChartTransport

/-!
# The determinant correction on the degree-d system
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

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

variable {f : E →ₐ[K] E} {a c : E}

open Module

theorem Transports.pow (h : Transports M f a) (d : ℕ) : Transports (M^d) f (a^d) := by
  refine ⟨pow_ne_zero d h.1,?_⟩
  induction d with
  | zero =>
    rw [pow_zero,pow_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := Submodule.mem_one.mp hx
    rw [one_mul,AlgHom.commutes]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  | succ d ih =>
    rw [pow_succ,pow_succ]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      rw [map_mul,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (ih u hu) (h.2 v hv)
    · intro u v hu hv
      rw [map_add,mul_add]
      exact Submodule.add_mem _ hu hv

variable [Module.Finite K M]

def Transports.factor (h : Transports M f a) : E :=
  (LinearMap.det h.operator)⁻¹ • a^(finrank K M)

theorem Transports.correct (h : Transports M f a) :
    Transports (M ^ finrank K M) f h.factor := by
  have hd := h.pow (finrank K M)
  refine ⟨smul_ne_zero (inv_ne_zero h.det) hd.1,fun x hx => ?_⟩
  rw [factor,smul_mul_assoc]
  exact Submodule.smul_mem _ _ (hd.2 x hx)

theorem Transports.intrinsic [IsAlgClosed K] (h : Transports M f a)
    (h' : Transports M f c) (h1 : (1:E) ∈ M) : h'.factor = h.factor := by
  obtain ⟨k,hk⟩ := h.unique h1 h'.2
  have hn : k ≠ 0 := fun he => h'.1 (hk.trans (by rw [he,zero_smul]))
  have ho : h'.operator = k • h.operator := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change c * f x = k • (a * f x)
    rw [hk,smul_mul_assoc]
  rw [factor,factor,ho,LinearMap.det_smul,hk,smul_pow,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hn),mul_one]

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
