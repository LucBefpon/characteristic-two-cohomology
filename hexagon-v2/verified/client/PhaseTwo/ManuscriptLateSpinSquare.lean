import PhaseTwo.ManuscriptLateSpinBracket

/-! # Corollaries 12.4 and 12.5, the spin character of the restricted square -/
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

theorem on_weights (d : F.Data) (p : G.lie → Prop)
    (hadd : ∀ x y, p x → p y → p (x+y))
    (hw : ∀ α x, F.T.Weight α x → p x) (x : G.lie) : p x := by
  rw [← d.adSplit.sum_proj x]
  refine Finset.sum_induction _ _ hadd (hw 0 0 ?_) (fun i _ => hw _ _ (d.weightProj_weight i x))
  intro t
  rw [map_zero,smul_zero]

theorem bracket_left (hy : F.T.Weight β y) (x : G.lie) :
    M.t (G.model.ad x y) = M.B x y := by
  refine on_weights d (fun z => M.t (G.model.ad z y) = M.B z y) ?_
    (fun _ _ hx => M.weight_pair hx hy) x
  intro u v hu hv
  rw [G.model.ad_symm,map_add,map_add,G.model.ad_symm y u,G.model.ad_symm y v,M.B_add,hu,hv]

theorem t_bracket (x y : G.lie) : M.t (G.model.ad x y) = M.B x y := by
  refine on_weights d (fun z => M.t (G.model.ad x z) = M.B x z) ?_
    (fun _ _ hy => M.bracket_left hy x) y
  intro u v hu hv
  rw [map_add,map_add,M.B_symm x,M.B_add,M.B_symm u,M.B_symm v,hu,hv]

include M in
theorem root_square (hx : F.T.Weight α x) (ha : α ≠ 0) : G.rsq x = 0 := by
  by_cases hz : x = 0
  · rw [hz,G.local_rsq_zero]
  have hs := (d.signed_roots M.red α).mpr ⟨ha,_,hz,hx⟩
  rcases (d.mem_signedRoots _).mp hs with h|h
  · obtain ⟨c,rfl⟩ := M.lines.plus α h x hx
    rw [← G.model_rsq,G.model.squareMap_smul,G.model_rsq,Parameter.vector_square,smul_zero]
  obtain ⟨c,rfl⟩ := M.lines.minus (-α) h x (by rwa [neg_neg])
  rw [← G.model_rsq,G.model.squareMap_smul,G.model_rsq,Parameter.vector_square,smul_zero]

theorem t_square (x : G.lie) : M.t (G.rsq x) = M.t x ^ 2 + M.Q x := by
  refine on_weights d (fun z => M.t (G.rsq z) = M.t z ^ 2 + M.Q z) ?_ ?_ x
  · intro u v hu hv
    rw [← G.model_rsq,G.model.squareMap_add,G.model_rsq,G.model_rsq,map_add,map_add,hu,hv,
      M.t_bracket,M.Q_add,map_add,CharTwo.add_sq]
    abel
  intro α u hu
  rw [M.Q_weight hu,add_zero]
  by_cases h : α = 0
  · subst α
    have ht := M.rank.central _ hu
    rw [M.t_toral ht,M.t_toral (F.T.tangent_sq ht),F.T.dChar_sq ht]
  rw [M.root_square hu h,map_zero,M.t_zero hu h,zero_pow (by decide : 2 ≠ 0)]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
