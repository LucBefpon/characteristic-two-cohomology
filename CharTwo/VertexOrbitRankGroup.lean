import CharTwo.VertexOrbitRankTorus

/-!
# The involution row

Every positive root occurs with coefficient one in the projection of
its own column of 1-Ad(n), and all the transported columns have negative
weight. Together with the torus these directions determine the rank.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
namespace Flag.Data
variable [CharP K 2] [Algebra.FiniteType K A]

variable {I : Type} [Fintype I] {w : I → F.P} {u : I → G.lie} (d)

theorem orbit_proj_same (hw : Function.Injective w) (hu : ∀ i, F.T.Weight (w i) (u i))
    (c : I → K) (i : I) :
    d.weightProj (w i) (Fintype.linearCombination K u c) = c i • u i := by
  classical
  rw [Fintype.linearCombination_apply,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul,d.weightProj_same (hu i)]
  intro j _ hji
  rw [map_smul,d.weightProj_other (hw.ne hji.symm) (hu j),smul_zero]

theorem orbit_proj_other {b : F.P} (hw : ∀ i, b ≠ w i) (hu : ∀ i, F.T.Weight (w i) (u i))
    (c : I → K) :
    d.weightProj b (Fintype.linearCombination K u c) = 0 := by
  rw [Fintype.linearCombination_apply,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,d.weightProj_other (hw i) (hu i),smul_zero]

variable {d}

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem orbit_positive (d : F.Data) (i : d.roots) :
    ∃ v ∈ subgroupLie F.plus, v ≠ 0 ∧ F.T.Weight i.val v := (d.positive _ |>.mp i.property).2

def orbitPositive (d : F.Data) (i : d.roots) := (d.orbit_positive i).choose

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem orbitPositive_spec (d : F.Data) (i : d.roots) :
    d.orbitPositive i ∈ subgroupLie F.plus ∧ d.orbitPositive i ≠ 0 ∧
      F.T.Weight i.val (d.orbitPositive i) := (d.orbit_positive i).choose_spec

variable {n : G.Point K}

theorem longest_orthogonal (r : d.RootRank) (e : d.Expansion)
    (h : F.Implements n d.w₀.toLinearMap) (w : d.roots → K) (x : Fin F.rank → K)
    (he : (LinearMap.id + localAd n : G.lie →ₗ[K] G.lie) (Fintype.linearCombination K d.orbitPositive w) =
      F.T.orbitAxes x) : w = 0 := by
  funext i
  have hp (j : d.roots) := (d.orbitPositive_spec j).2.2
  have hh := congrArg (d.weightProj i.val) he
  rw [LinearMap.add_apply,LinearMap.id_apply,map_add,
    d.orbit_proj_same Subtype.val_injective hp,d.weightProj_other
      ((d.positive _).mp i.property).1 (F.T.tangent_weight_zero (F.T.orbitAxes_mem x))] at hh
  have ho : d.weightProj i.val (localAd n (Fintype.linearCombination K d.orbitPositive w)) = 0 := by
    rw [Fintype.linearCombination_apply,map_sum,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi : i.val ≠ d.w₀ j.val := fun eq => r.support.signed.asymmetric i.property
      (eq.symm ▸ r.support.opposes e _ j.property)
    rw [map_smul,map_smul,d.weightProj_other hi (h.adjoint (hp j)),smul_zero]
  rw [ho,add_zero] at hh
  exact (smul_eq_zero.mp hh).resolve_right (d.orbitPositive_spec i).2.1

theorem longest_rank (r : d.RootRank) (e : d.Expansion)
    (h : F.Implements n d.w₀.toLinearMap) (hn : n^2 = 1) :
    OrbitRank.Full (LinearMap.id + localAd n : G.lie →ₗ[K] G.lie) (subgroupLie F.plus)
      (d.N + Module.finrank K ((LinearMap.id + localAd n : G.lie →ₗ[K] G.lie).comp F.T.orbitAxes).range) := by
  let := G.finite_lie
  let P := Fintype.linearCombination K d.orbitPositive
  have sq (v : G.lie) : (LinearMap.id + localAd n : G.lie →ₗ[K] G.lie) ((LinearMap.id + localAd n : G.lie →ₗ[K] G.lie) v) = 0 := by
    simp only [LinearMap.add_apply,LinearMap.id_apply,map_add,←localAd_mul,←pow_two,hn,
      localAd_one]
    rw [add_comm (localAd n v),twice K]
  have dim : Module.finrank K (d.roots → K) = d.N := by
    rw [Module.finrank_pi,Fintype.card_coe]
    rfl
  rw [←dim]
  apply OrbitRank.frame _ _ _ P sq _ F.T.orbitAxes_injective _ (longest_orthogonal r e h)
  · intro w
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (d.orbitPositive_spec i).1
  · exact fun x => ⟨_,F.orbitAxes_positive x,rfl⟩
  · rw [dim,Module.finrank_pi,Fintype.card_fin,r.dimension]
  · intro x
    rw [F.T.orbitAxes_range,LinearMap.add_apply,LinearMap.id_apply]
    exact Submodule.add_mem _ (F.T.orbitAxes_mem x) (torus_adjoint r h (F.T.orbitAxes_mem x))

end Flag.Data
end
end CharTwo.AffineGroup
