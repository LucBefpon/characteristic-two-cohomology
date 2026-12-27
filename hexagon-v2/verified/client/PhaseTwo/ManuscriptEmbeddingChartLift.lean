import PhaseTwo.ManuscriptEmbeddingChartEquations

/-!
# A regular scalar multiple of the transport operators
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

theorem System.solves (h : System X M a) (b : E) (h1 : (1:E) ∈ M) (g : G.Point K) :
    equations X b (unitIndex M h1) g (h g).operator = 0 := by
  apply LinearMap.ext
  intro x
  rw [equations_apply,Transports.operator_apply,Transports.operator_apply,map_mul]
  simp only [unitIndex,map_one,mul_one,LinearMap.zero_apply]
  ring

theorem equations_id (X : G.AlgebraAction R) (b : E) (h1 : (1:E) ∈ M) :
    equations X b (unitIndex M h1) 1 1 = 0 := by
  apply LinearMap.ext
  intro x
  rw [equations_apply,translate_one,translate_one]
  change b * x - 1 * (b * (x : E)) = 0
  rw [one_mul,sub_self]

variable [Module.Finite K M] [IsAlgClosed K]

theorem scalar_at_one (X : G.AlgebraAction R) (hb : b ≠ 0) (h1 : (1:E) ∈ M)
    (D : Module.End K M) (hD : equations X b (unitIndex M h1) 1 D = 0) :
    ∃ k : K, D = k • (1 : Module.End K M) := by
  let o := unitIndex M h1
  have he (x : M) : (D x : E) = (D o : E)*x := by
    have ht := LinearMap.congr_fun hD x
    rw [equations_apply,translate_one,translate_one,LinearMap.zero_apply,sub_eq_zero,
      mul_left_comm] at ht
    exact mul_left_cancel₀ hb ht
  have hu : Transports M (AlgHom.id K E) 1 :=
    ⟨one_ne_zero,fun x hx => by rw [AlgHom.id_apply,one_mul];exact hx⟩
  obtain ⟨k,hk⟩ := hu.unique (c := (D o : E)) h1
    (fun x hx => by rw [AlgHom.id_apply,←show _ = _ from he ⟨x,hx⟩];exact (D ⟨x,hx⟩).property)
  refine ⟨k,LinearMap.ext fun x => Subtype.ext ?_⟩
  change (D x : E) = k • (x : E)
  rw [he,hk,smul_mul_assoc,one_mul]

theorem System.lift (h : System X M a) (hl : Envelope X L) (hp : Pair T L M N b) :
    ∃ z : G.Point K → Module.End K M, Lift.Regular z ∧ z 1 = 1 ∧
      ∀ g, ∃ k : K, z g = k • (h g).operator := by
  let o := unitIndex M hp.one
  have hn : o ≠ 0 := fun he => one_ne_zero (congrArg Subtype.val he)
  have hn' : (1 : Module.End K M) ≠ 0 := fun he => hn (LinearMap.congr_fun he o)
  exact regular_section (equations_regular hl hp o) 1 hn' (equations_id X b hp.one)
    (scalar_at_one X hp.nz hp.one) (fun g => (h g).operator)
    (fun g he => hn ((h g).inj ((LinearMap.congr_fun he o).trans (map_zero _).symm)))
    (h.solves b hp.one)

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
