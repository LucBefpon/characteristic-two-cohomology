import PhaseTwo.ManuscriptLateSpinOrthogonal

/-! # Corollaries 12.4 and 12.5, projection of the Lie bracket to the spin character -/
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

theorem t_zero (hx : F.T.Weight α x) (ha : α ≠ 0) : M.t x = 0 := by
  rw [t,LinearMap.comp_apply,d.weightProj_other ha.symm hx,map_zero]

theorem t_toral (hx : x ∈ subgroupLie F.T.τ.range) : M.t x = F.T.dChar M.c.character x := by
  rw [t,LinearMap.comp_apply,d.weightProj_same (F.T.tangent_weight_zero hx)]

omit [IsAlgClosed K] in
theorem sign_cast (a : Slot n) : (Diagram.sign a : K) = 1 := by
  rw [Diagram.sign]
  split <;> simp [CharTwo.neg_eq]

theorem root_pair (ha : α ∈ d.roots) (r : d.Root α) :
    M.t (G.model.ad r.plus.vector r.minus.vector) = M.B r.plus.vector r.minus.vector := by
  rw [G.model.ad_symm,r.coroot_bracket ha,M.t_toral r.coroot_mem,r.coroot_pair]
  rcases M.c.shape M.rank.support M.nd ha with ⟨a,b,hab,rfl⟩ | ⟨_,a,rfl⟩
  · rw [M.c.long_character hab ha,M.B_long r.plus.vector_weight hab,M.long_product hab ha r]
    split
    · exact sign_cast _
    exact Int.cast_zero
  rw [M.c.short_character ha,sign_cast,M.B_short r.plus.vector_weight,M.short_product ha r]

theorem positive_pair (ha : α ∈ d.roots) (hx : F.T.Weight α x) (hy : F.T.Weight (-α) y) :
    M.t (G.model.ad x y) = M.B x y := by
  obtain ⟨u,rfl⟩ := M.lines.plus α ha _ hx
  obtain ⟨v,rfl⟩ := M.lines.minus α ha _ hy
  let r := M.p.root α ha
  rw [G.model.ad_symm,map_smul,map_smul,G.model.ad_symm,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,M.B_smul,M.B_symm,M.B_smul,M.B_symm,M.root_pair ha r]

theorem weight_pair (hx : F.T.Weight α x) (hy : F.T.Weight β y) :
    M.t (G.model.ad x y) = M.B x y := by
  by_cases he : α+β = 0
  case neg =>
    rw [M.t_zero (hx.ad hy) he,M.B_orth hx hy he]
  obtain rfl : β = -α := eq_neg_of_add_eq_zero_right he
  by_cases ha : α = 0
  · subst α
    rw [neg_zero] at hy
    have ht := M.rank.central _ hx
    rw [F.T.tangent_ad ht hy,F.T.dChar_zero ht,zero_smul,map_zero,M.B_toral hx]
  by_cases hz : x = 0
  · subst x
    rw [G.model.ad_symm,map_zero,map_zero]
    simp [B,evenPair,polar,P,v]
  have hs := (d.signed_roots M.red α).mpr ⟨ha,_,hz,hx⟩
  rcases (d.mem_signedRoots _).mp hs with h|h
  · exact M.positive_pair h hx hy
  rw [G.model.ad_symm,M.B_symm]
  exact M.positive_pair h hy (by rwa [neg_neg])

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
