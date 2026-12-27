import PhaseTwo.ManuscriptLateSpinComul

/-! # Corollaries 12.4 and 12.5, torus weights of the infinitesimal matrix entries -/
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

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem scale (u : TorusPoints K F.rank) (y : Space n K) (a : Slot n) :
    M.V.op (F.T.τ u) y a = (character (M.c.weight a) u : K) * y a := by
  conv_lhs => rw [← sum_vec y,map_sum,Finset.sum_apply]
  simp only [map_smul,M.weights.scale]
  simp [vec,Pi.single_apply,mul_ite,mul_comm]

theorem mat_conjugate (a b : Slot n) (u : TorusPoints K F.rank) :
    (AffineGroup.conjugate (F.T.τ u)⁻¹).pull (M.V.mat b a) =
      (character (M.c.weight a - M.c.weight b) u : K) • M.V.mat b a := by
  apply M.sep
  intro g
  rw [localAd_pull,map_smul,M.V.matrix,M.V.matrix,M.V.mul,M.V.mul,← map_inv,
    M.weights.scale,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,M.scale,
    sub_eq_add_neg,character_add,character_neg,character_inv,Units.val_mul]
  ring

theorem w_conjugate (a : Slot n) (u : TorusPoints K F.rank) :
    (AffineGroup.conjugate (F.T.τ u)⁻¹).pull (M.w a) =
      (character (-M.c.weight a) u : K) • M.w a := by
  apply M.sep
  intro g
  apply (frobenius K 2).injective
  rw [frobenius_def,frobenius_def,localAd_pull,map_smul,smul_eq_mul,mul_pow,← map_pow,
    ← map_pow,M.sq,M.V.defect_eval,M.V.defect_eval,mul_assoc,M.V.mul,M.V.defect_apply]
  simp only [M.weights.torus,mul_zero,Finset.sum_const_zero,add_zero,M.V.mul,← map_inv,
    M.weights.scale,map_smul,quad_smul,character_neg,character_inv]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem jet_weight {f : A} (hx : F.T.Weight α x) (hn : x.val.lin f ≠ 0)
    (he : ∀ u, (AffineGroup.conjugate (F.T.τ u)⁻¹).pull f = (character β u : K) • f) :
    α = β := by
  by_contra h
  obtain ⟨u,hu⟩ := Lattice.separate (K := K) h
  have hh := congrArg (G.jetCovector f) (hx u)
  rw [map_smul,G.jetCovector_apply,G.jetCovector_apply,localAd,Hom.tangent_apply,he,map_smul] at hh
  exact hu (Units.ext (smul_left_injective K hn hh.symm))

theorem P_weight (hx : F.T.Weight α x) (hn : M.P x a b ≠ 0) :
    α = M.c.weight a + M.c.weight b := by
  have h := jet_weight hx hn (M.mat_conjugate a (mate b))
  rwa [M.c.weight_mate,sub_neg_eq_add] at h

theorem v_weight (hx : F.T.Weight α x) (hn : M.v x a ≠ 0) : α = M.c.weight a := by
  have h := jet_weight hx hn (M.w_conjugate (mate a))
  rwa [M.c.weight_mate,neg_neg] at h

theorem P_diag (x : G.lie) (a : Slot n) : M.P x a a = 0 := by
  apply no_jet M.red (M.weights.nonzero (mate a)) (M.weights.noRoot (mate a))
  intro u
  rw [M.mat_conjugate,M.c.weight_mate,neg_neg,sub_neg_eq_add]

theorem v_even (he : alt = true) (x : G.lie) (a : Slot n) : M.v x a = 0 := by
  change x ∈ LinearMap.ker (G.jetCovector (M.w (mate a)))
  apply d.weightProj_induction
  intro b
  let y := d.weightProj b x
  have hy : F.T.Weight b y := d.weightProj_weight _ _
  change M.v y a = 0
  by_contra hn
  obtain rfl := M.v_weight hy hn
  have hr := (d.signed_roots M.red _).mpr
    ⟨M.c.weight_ne a,y,fun hz => hn (by rw [hz];rfl),hy⟩
  have hl {u : Slot n} (h : M.c.weight u ∈ d.roots) : False := by
    rcases M.c.shape M.rank.support M.nd h with ⟨s,t,hst,hu⟩|⟨h₀,_⟩
    · exact M.c.long_short hst hu.symm
    simp [he] at h₀
  rcases (d.mem_signedRoots _).mp hr with h|h
  · exact hl h
  exact hl (u := mate a) (by rwa [M.c.weight_mate])

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
