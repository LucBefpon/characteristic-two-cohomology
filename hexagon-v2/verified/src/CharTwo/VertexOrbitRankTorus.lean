import CharTwo.VertexOrbitRankLinear
import CharTwo.VertexOrbitRankDifferential
import CharTwo.VertexOrbit

/-!
# Integral coordinates on the torus and the longest representative

Taking the differential of characters on the chosen cocharacter basis
computes the toral part of 1-Ad(n) with the actual cocharacter lattice.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Torus
variable {r : ℕ} (T : G.Torus r)

def orbitAxes : (Fin r → K) →ₗ[K] G.lie :=
  Fintype.linearCombination K fun i => T.cocharacterTangent (Pi.basisFun ℤ (Fin r) i)

theorem orbitAxes_injective : Function.Injective T.orbitAxes := by
  intro x y h
  funext i
  have q := T.cocharacter_frame (Pi.basisFun ℤ (Fin r))
  exact (q.coordinate x i).symm.trans ((congrArg
    (T.dChar (dualChar (Pi.basisFun ℤ (Fin r)) i)) h).trans (q.coordinate y i))

theorem orbitAxes_mem (x : Fin r → K) : T.orbitAxes x ∈ subgroupLie T.τ.range :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ((T.cocharacter_frame (Pi.basisFun ℤ (Fin r))).toral i)

theorem orbitAxes_char (x : Fin r → K) (a : Lattice r) :
    T.dChar a (T.orbitAxes x) = ∑ i, (a i : K) * x i := by
  rw [orbitAxes,Fintype.linearCombination_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,(T.cocharacter_frame (Pi.basisFun ℤ (Fin r))).pairing,Pi.basisFun_apply,
    local_pair_single,smul_eq_mul,mul_comm]

theorem orbitAxes_integral {v : G.lie} (hv : v ∈ subgroupLie T.τ.range) {y : Lattice r}
    (he : ∀ a, T.dChar a v = (Lattice.pair a y : K)) :
    T.orbitAxes (fun i => (y i : K)) = v :=
  (T.cocharacter_frame (Pi.basisFun ℤ (Fin r))).integral_sum hv he

theorem orbitAxes_range : T.orbitAxes.range = subgroupLie T.τ.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact T.orbitAxes_mem x
  intro v hv
  exact ⟨_,(T.cocharacter_frame (Pi.basisFun ℤ (Fin r))).sum hv⟩

end Torus

theorem Flag.orbitAxes_positive (F : G.Flag) (x : Fin F.rank → K) :
    F.T.orbitAxes x ∈ subgroupLie F.plus :=
  lie_mono (show F.T.τ.range ≤ F.plus by rw [←F.opposite]; exact inf_le_left)
    (F.T.orbitAxes_mem x)

namespace Flag.Data
variable [CharP K 2] [Algebra.FiniteType K A]
    {n : G.Point K} {v : G.lie}

theorem torus_adjoint (r : d.RootRank) (h : F.Implements n d.w₀.toLinearMap)
    (hv : v ∈ subgroupLie F.T.τ.range) :
    localAd n v ∈ subgroupLie F.T.τ.range := by
  apply r.central
  have he := h.adjoint (F.T.tangent_weight_zero hv)
  rwa [map_zero] at he

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem longest_char (h : F.Implements n d.w₀.toLinearMap) (hn : n^2 = 1)
    (hv : v ∈ subgroupLie F.T.τ.range) (a : F.P) :
    F.T.dChar a (localAd n v) = F.T.dChar (d.w₀ a) v := by
  apply Eq.symm
  apply F.T.dChar_eq hv (d.w₀ a) (z := (conjugate n⁻¹).pull (F.T.charLift a))
  intro t
  obtain ⟨u,hu,he⟩ := h t
  have hi : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rw [←pow_two,hn])
  rw [hi] at hu
  rw [localAd_pull,hi,hu,F.T.charLift_eval]
  exact congrArg Units.val (he a).symm

theorem longest_expansion (r : d.RootRank) (e : d.Expansion)
    (h : F.Implements n d.w₀.toLinearMap) (hn : n^2 = 1)
    (hv : v ∈ subgroupLie F.T.τ.range) :
    v + localAd n v =
      ∑ i : d.cascade, F.T.dChar i.val v • F.T.cocharacterTangent (d.coroot i.val) := by
  have hu : v + localAd n v ∈ subgroupLie F.T.τ.range :=
    Submodule.add_mem _ hv (torus_adjoint r h hv)
  have hv' (i : d.cascade) : F.T.cocharacterTangent (d.coroot i.val) ∈ subgroupLie F.T.τ.range :=
    (F.T.cocharacter_velocity (d.coroot i.val)).choose_spec.toral
  apply sub_eq_zero.mp
  apply F.T.dChar_detect (Submodule.sub_mem _ hu (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hv' i)))
  intro a
  rw [map_sub,sub_eq_zero,map_add,longest_char h hn hv,map_sum]
  have he := congrArg (F.T.differentialAt v hv) (e a)
  rw [map_sub,map_sum,←Finset.sum_attach] at he
  have hn' (x : K) : -x = x := neg_eq_of_add_eq_zero_left (twice K x)
  rw [sub_eq_add_neg,hn'] at he
  refine he.trans (Finset.sum_congr rfl (fun i _ => ?_))
  rw [map_zsmul,zsmul_eq_mul,map_smul,smul_eq_mul,mul_comm]
  have hp : F.T.dChar a (F.T.cocharacterTangent (d.coroot i.val)) =
      (Lattice.pair a (d.coroot i.val) : K) :=
    (F.T.cocharacter_velocity (d.coroot i.val)).choose_spec.pairing a
  rw [hp]
  rfl

end Flag.Data
end
end CharTwo.AffineGroup
