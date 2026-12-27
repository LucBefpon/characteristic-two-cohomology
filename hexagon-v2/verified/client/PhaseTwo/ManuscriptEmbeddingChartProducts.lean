import PhaseTwo.ManuscriptEmbeddingChartLift

/-!
# Regularity on products of sections and on the determinant correction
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

theorem powers_regular {u : G.Point K → E}
    (h : ∀ x ∈ M, Lift.Regular (fun g => u g * translate X E g x)) (n : ℕ)
    (x : E) (hx : x ∈ M^n) : Lift.Regular (fun g => (u g)^n * translate X E g x) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    obtain ⟨k,rfl⟩ := Submodule.mem_one.mp hx
    simp only [pow_zero,one_mul,AlgHom.commutes]
    exact const_fun _
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      simp only [pow_succ,map_mul]
      have he : ∀ g, u g ^ n * u g * (translate X E g y * translate X E g z) =
          (u g ^ n * translate X E g y) * (u g * translate X E g z) :=
        fun g => mul_mul_mul_comm ..
      simp_rw [he]
      exact bilinear (LinearMap.mul K E) (ih y hy) (h z hz)
    · intro y z hy hz
      simp only [map_add,mul_add]
      exact add_fun hy hz

theorem submodule_regular {v : G.Point K → M}
    (h : Lift.Regular (fun g => (v g : E))) : Lift.Regular v := by
  obtain ⟨p,hp⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  have he : v = fun g => p (v g : E) := by
    funext g
    exact (LinearMap.congr_fun hp (v g)).symm
  exact he.symm ▸ (h.map p)

variable [Module.Finite K M] [IsAlgClosed K] {z : G.Point K → Module.End K M}

theorem System.local_orbit (h : System X M a) (h1 : (1:E) ∈ M) (hz : Lift.Regular z)
    (hs : ∀ g, ∃ k : K, z g = k • (h g).operator) (x : ↥(M ^ finrank K M)) :
    Lift.Regular (fun g => LinearMap.det (z g) • h.action h1 g x) := by
  let v := fun g => (z g (unitIndex M h1) : E)
  have hv (g) (k : K) (hk : z g = k • (h g).operator) : v g = k • a g := by
    change (z g (unitIndex M h1) : E) = _
    rw [hk,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Transports.operator_apply]
    simp [unitIndex]
  have hr (y : E) (hy : y ∈ M) : Lift.Regular (fun g => v g * translate X E g y) := by
    have he : (fun g => v g * translate X E g y) =
        fun g => (z g ⟨y,hy⟩ : E) := by
      funext g
      obtain ⟨k,hk⟩ := hs g
      rw [hv g k hk,hk,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Transports.operator_apply,
        smul_mul_assoc]
    rw [he]
    exact (hz.map (applyAt _)).map M.subtype
  apply submodule_regular
  have he : (fun g => ((LinearMap.det (z g) • h.action h1 g x : ↥(M ^ finrank K M)) : E)) =
      fun g => (v g)^(finrank K M) * translate X E g x := by
    funext g
    obtain ⟨k,hk⟩ := hs g
    change LinearMap.det (z g) • ((h g).factor * translate X E g x) = _
    rw [hv g k hk,hk,LinearMap.det_smul,Transports.factor,smul_pow,smul_mul_assoc,smul_smul,
      mul_assoc,mul_inv_cancel₀ (h g).det,mul_one,smul_mul_assoc]
  rw [he]
  exact powers_regular hr _ _ x.property

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
