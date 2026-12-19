import CharTwo.SymbolTorusLine

/-!
# The tangent test for all regular functions on the torus

Each Laurent character admits a representative with the right first
term, and tangent functionals depend only on restrictions. In
particular no smooth lifting axiom for the torus is needed.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice Symbol.RationalPath
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
  {v : G.lie} (hv : v ∈ subgroupLie T.τ.range)
include hv

theorem line_character (a : Lattice r) :
    ∃ b ∈ T.lineAlgebra v, ∀ t, (T.τ t).eval b = (character a t : K) := by
  have ex (i : Fin r) : ∃ b ∈ T.lineAlgebra v,
      ∀ t, (T.τ t).eval b = ((t i) ^ (a i) : Kˣ) := by
    rcases le_total 0 (a i) with h|h
    · refine ⟨T.coordinate i ^ (a i).natAbs,(T.lineAlgebra v).pow_mem (T.line_coordinate v i) _,
        fun t => ?_⟩
      rw [map_pow,T.coordinate_eval,← Units.val_pow_eq_pow_val,← zpow_natCast,Int.natAbs_of_nonneg h]
    · obtain ⟨b,hb,he⟩ := T.line_inverse hv i
      refine ⟨b ^ (a i).natAbs,(T.lineAlgebra v).pow_mem hb _,fun t => ?_⟩
      rw [map_pow,he,← Units.val_pow_eq_pow_val,← zpow_natCast,Int.natCast_natAbs,
        abs_of_nonpos h,zpow_neg,inv_zpow,inv_inv]
  choose b hb he using ex
  refine ⟨∏ i, b i,(T.lineAlgebra v).prod_mem (fun i _ => hb i),fun t => ?_⟩
  simp only [character,map_prod,he,Units.coe_prod]

theorem line_velocity : HasVelocity (fun t => T.τ (T.line v t)) v := by
  intro z
  obtain ⟨S,c,h⟩ := T.regular z
  choose b hb he using T.line_character hv
  let y := ∑ i ∈ S, c i • b i
  have hy : y ∈ T.lineAlgebra v :=
    (T.lineAlgebra v).sum_mem (fun i _ => (T.lineAlgebra v).smul_mem (hb i) _)
  have hz (t : TorusPoints K r) : (T.τ t).eval z = (T.τ t).eval y := by
    simp only [h,y,map_sum,map_smul,he,smul_eq_mul]
  have h₀ : G.ε z = G.ε y := by
    have hh := hz 1
    rwa [map_one,Point.one_eval,Point.one_eval,Algebra.algebraMap_self_apply,
      Algebra.algebraMap_self_apply] at hh
  simp only [hz,h₀,T.tangent_restrict hv hz]
  exact hy

end
end CharTwo.AffineGroup.Torus
