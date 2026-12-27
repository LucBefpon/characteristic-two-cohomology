import PhaseTwo.ManuscriptLateSpinTorus

/-! # Corollaries 12.4 and 12.5, toral coordinates and the single trace relation -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

theorem toral_lift (v : Fin n → K) (t : K) :
    ∃ x : torusLie F, M.t x = t ∧
      ∀ j, F.T.dChar (M.c.u j) x = v j + (∑ i, v i) * δ M.L j := by
  obtain ⟨x,hx,hx'⟩ := M.toral_extra
  choose y hy hy' using M.toral_delta
  refine ⟨t • x + ∑ i, v i • y i,?_,fun j => ?_⟩
  · simp only [Submodule.coe_add,Submodule.coe_smul,Submodule.coe_sum,map_add,map_smul,
      map_sum,hx,hy,mul_zero,Finset.sum_const_zero,smul_eq_mul,mul_one,add_zero]
  simp only [Submodule.coe_add,Submodule.coe_smul,Submodule.coe_sum,map_add,map_smul,
    map_sum,hx',hy',mul_zero,zero_add,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul]
  simp [δ,mul_ite]

def diag : torusLie F →ₗ[K] (Fin n → K) := LinearMap.pi fun i =>
  (if i = M.L then M.t else F.T.dChar (M.c.u i)).comp (torusLie F).subtype

theorem diag_onto : Function.Surjective M.diag := by
  intro v
  obtain ⟨x,hx,hv⟩ := M.toral_lift v (v M.L)
  refine ⟨x,?_⟩
  funext j
  change (if j = M.L then M.t else F.T.dChar (M.c.u j)) x = v j
  by_cases h : j = M.L
  · rw [ite_eq_left h,h,hx]
  rw [ite_eq_right h,hv,δ,ite_eq_right h,mul_zero,add_zero]

theorem diag_injective : Function.Injective M.diag := by
  have hd : Module.finrank K (torusLie F) = Module.finrank K (Fin n → K) := by
    rw [torusLie,F.T.lie_rank,Module.finrank_pi,Fintype.card_fin]
    have he := (LinearEquiv.ofBijective _ M.c.coords).finrank_eq
    change Module.finrank ℤ (Fin F.rank → ℤ) = Module.finrank ℤ (Node d → ℤ) at he
    rwa [Module.finrank_pi,Module.finrank_pi,← Fintype.card_congr M.c.s,Fintype.card_fin,
      Fintype.card_fin] at he
  let := G.finite_lie
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr M.diag_onto

theorem toral_detect (hx : F.T.Weight 0 x) (hp : ∀ a b, M.P x a b = 0) (ht : M.t x = 0) :
    x = 0 := by
  have hm := M.rank.central _ hx
  suffices (⟨x,hm⟩ : torusLie F) = 0 from congrArg Subtype.val this
  apply M.diag_injective
  rw [map_zero]
  funext j
  change (if j = M.L then M.t else F.T.dChar (M.c.u j)) x = 0
  split
  · exact ht
  exact (M.P_u hm (f j)).symm.trans (hp _ _)

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
